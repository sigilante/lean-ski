import Ski.TableStrength
open Term HnfS

/-!
# A program that is carried through a read (UNIV-P4-FEEDBACK §148)

Notes: `notes/UNIV-P4-FEEDBACK.md` §148.  The constructions are a reviewer's; numbers are those of `PushPop` (`Nu`, `Ln`), the base `ba e C` is that of `SameCopy`.

* **The reader** `rq Q = S (S g) (S (T3 Q))` (`rq_rule`): for all terms `Q`, `h`, `rq Q h` starts `h` on the visitor `vq Q h`, which carries `Q`, in 17 steps.
* **The letter** `m2 y` (`m2_push`, `m2_write`, `m2_read`, `e2_free`).  It has 32 leaves besides `y`, and a program puts it on any term in 16 steps.  Its rest `e2 y x` gives `y` **any** visitor, literally, in 3 steps; the rests of `lam` and `mu` were used for three kinds of visitors.
* **Pop with a state** (`Un`, `pop`).  On a stack of `k + 1` such letters, with any program `C` in its base, `rq Q` comes to `Q N' n`, where `N'` is a stack of `k` letters and `n = S S (J C G)` is a visitor of the base, so that it holds `C`.
  `Q` is any term.  The steps are exact: `66 + w + w' + 12 k`, with `w` the steps of the stack to its base and `w'` those of the stack under its top letter (`pop_ms`: `106 + 92 k` from the literal stack).  The letter runs the rest once more on the way.
* **A chain of reads** (`chain`, `reads`).  For any programs `Q₁, …, Qₙ` each `Qᵢ` is called on the stack that the read before it has left.  This (`chain`) is not one run: each read is started anew, from outside, with the next reader.  In one run the nested program `rs n X`, which is `rq (rq (⋯ X))`, takes `n` letters off and calls `X` on what is left.
* **The empty stack** (`pop_empty`, `short`).  There the program `C` of the base is called, on `S S (J C v)`; `Q` stands only in its third argument, applied to another term.  So `C` is not told which program was carried.
* **A threshold** (`enough`): the closed start `Th n k`, the program `rs n K` on a given stack of `k` letters with `I` in the base, brings `K` to the head iff `n ≤ k`.  `K` and `I` are inert marks.  As a set this is not new (`Race.marker_iff`).
* **One decision by a symbol and a state** (`sg_write`, `sg_read`, `state0`, `state1`, `decide0`, `decide1`, `left_nn`, `left_ly`, `left_bt`).  The letter `sg c y` has a code.
  With the code `ds X0 X1` the reader `rq L0` calls `X0` and `rq B1` calls `X1`, so the letter chooses the pair and the reader the member of it.  Both get `es … ` under one or two rests (`TruePop.rest_rule`), and that term hands readers `S S b`, layers and the bottoms `bt2` on to `y`.

**A count modulo 2 by two programs that call each other's reader is not given.**  `Q0` would have to contain a reader that carries `Q1`, and `Q1` one that carries `Q0`; a finite term cannot do that, so the states would have to come from the program in the base.  `Q` does get `n`, which holds that program.
But no program is given here that uses it to go on in the other state, and on the empty stack `C` does not see the state.  What nested readers do for a fixed number of letters is the threshold above.

**What this is not.**  The letter `m2` carries no symbol.  The decision by symbol and state is not shown to chain.  On the rest that is left, a reader `vq Q h` calls the code `c` of the old letter once more, on itself and `y` applied to it (`old_code`, for every `c`); what comes then depends on `c`.
With the code `ds X0 X1`, `Q` is called after 27 steps on a term in which `y` does not occur (simulated, not proved here).  Codes such as `S S` do hand the reader on to `y` (`passes`), but they decide nothing.  So this is no pushdown machine with states.
There is no second store, and nothing is said about universality.
-/

namespace StateRead
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop
open HeadTypes (Hits)

/-! ## The reader and the letter -/

/-- The visitor that carries the program `Q`. -/
def vq (Q h : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ Q) ⬝ h)
/-- Starts its argument on that visitor. -/
def rq (Q : Term) : Term := S ⬝ (S ⬝ g) ⬝ (S ⬝ (T3 ⬝ Q))
theorem rq_rule (Q h : Term) (r : List Term) : ∃ r', Hd 17 (on (rq Q ⬝ h) r) (on (h ⬝ vq Q h) r') := by
  have h : ∃ l, Hd 17 (rq Q ⬝ h) (on (h ⬝ vq Q h) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The code of the letter. -/
def f2 (y : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ y))))
/-- The letter. -/
def m2 (y : Term) : Term := S ⬝ (S ⬝ F1) ⬝ J (f2 y)
/-- Its rest. -/
def e2 (y x : Term) : Term := S ⬝ (S ⬝ S ⬝ S ⬝ y) ⬝ x
theorem m2_size (y : Term) : TransferLoop.sz (m2 y) = 32 + TransferLoop.sz y := by simp only [m2, f2, J, T3, F1, U, TransferLoop.sz]; omega
/-- Puts the letter on its argument and goes on with `M`. -/
def pm2 (M : Term) : Term := U (S ⬝ S ⬝ S) (U S (U T3 (U S (U S (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ F1)) M)))))))
/-- **PUSH** on any term; the letter is literal. -/
theorem m2_push (M y : Term) (r : List Term) : ∃ r', Hd 16 (on (pm2 M ⬝ y) r) (on (M ⬝ m2 y) r') := by
  have h : ∃ l, Hd 16 (pm2 M ⬝ y) (on (M ⬝ m2 y) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem m2_write (y A : Term) (r : List Term) : ∃ q r', Hd 40 (on (m2 y ⬝ A) r) (on (y ⬝ ly (f2 y) A q) r') := by
  have h : ∃ q l, Hd 40 (m2 y ⬝ A) (on (y ⬝ ly (f2 y) A q) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun q h => h.elim fun _ h => ⟨q, _, over h r⟩
/-- The read: the letter runs `y` once more, on `Q` applied to the rest. -/
theorem m2_read (Q h y u : Term) (r : List Term) : ∃ x r', Hd 23 (on (vq Q h ⬝ nn u ⬝ (f2 y ⬝ nn u ⬝ (vq Q h ⬝ nn u))) r) (on (y ⬝ (Q ⬝ e2 y x)) r') := by
  have h : ∃ x l, Hd 23 (vq Q h ⬝ nn u ⬝ (f2 y ⬝ nn u ⬝ (vq Q h ⬝ nn u))) (on (y ⬝ (Q ⬝ e2 y x)) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun x h => h.elim fun _ h => ⟨x, _, over h r⟩
/-- **The rest gives `y` any visitor**, literally. -/
theorem e2_free (y x V : Term) (r : List Term) : ∃ r', Hd 3 (on (e2 y x ⬝ V) r) (on (y ⬝ V) r') := by
  have h : ∃ l, Hd 3 (e2 y x ⬝ V) (on (y ⬝ V) l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## Stacks of this letter -/

/-- `Un b k w N`: `N` is a stack of `k` letters on `b`, under any rests, that comes to `b` in `w` steps on every visitor. -/
inductive Un (b : Term) : Nat → Nat → Term → Prop
  | base : Un b 0 0 b
  | push {k w y} : Un b k w y → Un b (k + 1) (w + 40) (m2 y)
  | rest {k w y} (x : Term) : Un b k w y → Un b k (w + 3) (e2 y x)
theorem Un.nu {b N : Term} {k w : Nat} (h : Un b k w N) : Nu b w (6 * k) N := by
  induction h with
  | base => exact .zero b
  | push _ ih =>
    intro A r
    obtain ⟨q, r₁, h1⟩ := m2_write _ A r
    obtain ⟨G, r', hG, h2⟩ := ih _ r₁
    exact ⟨G, r', hG.trans (fall_ly _ A q), (h1.trans h2).cast (Nat.add_comm _ _)⟩
  | rest x _ ih =>
    intro A r
    obtain ⟨r₁, h1⟩ := e2_free _ x A r
    obtain ⟨G, r', hG, h2⟩ := ih A r₁
    exact ⟨G, r', hG, (h1.trans h2).cast (Nat.add_comm _ _)⟩
/-- The literal stack. -/
def ms (b : Term) : Nat → Term
  | 0 => b
  | k + 1 => m2 (ms b k)
theorem un_ms (b : Term) : ∀ k, Un b k (40 * k) (ms b k)
  | 0 => .base
  | k + 1 => .push (un_ms b k)

/-- The visitor on a stack with a letter. -/
theorem Un.top {e C N : Term} {j w : Nat} (h : Un (ba e C) j w N) : ∀ {k}, j = k + 1 → ∃ N' w', Un (ba e C) k w' N' ∧ w' ≤ w ∧
    ∀ (Q H : Term) (r : List Term), ∃ x G r', Hd (49 + w + w' + 12 * k) (on (N ⬝ vq Q H) r) (on (Q ⬝ e2 N' x ⬝ nn (J C ⬝ G)) r') := by
  induction h with
  | base => exact fun h => nomatch h
  | @push j w y hy _ =>
    intro k hk
    cases hk
    refine ⟨y, w, hy, Nat.le_add_right _ _, fun Q H r => ?_⟩
    obtain ⟨q, r₁, h1⟩ := m2_write y (vq Q H) r
    obtain ⟨G, r₂, hG, h2⟩ := hy.nu (ly (f2 y) (vq Q H) q) r₁
    obtain ⟨r₃, h3⟩ := base_rule e C G r₂
    obtain ⟨s, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
    obtain ⟨a, b, h5⟩ := ly_rule (f2 y) (vq Q H) q (J C ⬝ G)
    obtain ⟨x, r₅, h6⟩ := m2_read Q H y (J C ⬝ G) (a :: b :: s :: r₄)
    obtain ⟨G', r₆, hG', h7⟩ := hy.nu (Q ⬝ e2 y x) r₅
    obtain ⟨r₇, h8⟩ := base_rule e C G' r₆
    obtain ⟨s', r₈, h9⟩ := hG' (J C ⬝ G') _ r₇
    exact ⟨x, G', s' :: r₈, (((((((h1.trans h2).trans h3).trans h4).trans (h5.apps (s :: r₄))).trans h6).trans h7).trans h8 |>.trans h9).cast (by omega)⟩
  | @rest j w y x _ ih =>
    intro k hk
    obtain ⟨N', w', h1, h2, h3⟩ := ih hk
    refine ⟨N', w', h1, by omega, fun Q H r => ?_⟩
    obtain ⟨r₁, h4⟩ := e2_free _ x (vq Q H) r
    obtain ⟨x', G, r', h5⟩ := h3 Q H r₁
    exact ⟨x', G, r', (h4.trans h5).cast (by omega)⟩

/-- **POP WITH A STATE**: `rq Q` takes one letter off and calls `Q`, any term, on a stack with one letter less; the second argument holds the program of the base. -/
theorem pop {e C N : Term} {k w : Nat} (h : Un (ba e C) (k + 1) w N) : ∃ w', w' ≤ w ∧ ∀ (Q : Term) (r : List Term), ∃ N' G r',
    Un (ba e C) k (w' + 3) N' ∧ Hd (66 + w + w' + 12 * k) (on (rq Q ⬝ N) r) (on (Q ⬝ N' ⬝ nn (J C ⬝ G)) r') := by
  obtain ⟨y, w', h1, h2, h3⟩ := h.top rfl
  refine ⟨w', h2, fun Q r => ?_⟩
  obtain ⟨r₁, h4⟩ := rq_rule Q N r
  obtain ⟨x, G, r', h5⟩ := h3 Q N r₁
  exact ⟨_, G, r', h1.rest x, (h4.trans h5).cast (by omega)⟩
/-- From the literal stack. -/
theorem pop_ms (e C Q : Term) (k : Nat) (r : List Term) : ∃ x G r',
    Hd (106 + 92 * k) (on (rq Q ⬝ ms (ba e C) (k + 1)) r) (on (Q ⬝ e2 (ms (ba e C) k) x ⬝ nn (J C ⬝ G)) r') := by
  obtain ⟨r₁, h1⟩ := rq_rule Q (ms (ba e C) (k + 1)) r
  have hy := un_ms (ba e C) k
  obtain ⟨q, r₂, h2⟩ := m2_write (ms (ba e C) k) (vq Q (ms (ba e C) (k + 1))) r₁
  obtain ⟨G, r₃, hG, h3⟩ := hy.nu (ly (f2 (ms (ba e C) k)) (vq Q (ms (ba e C) (k + 1))) q) r₂
  obtain ⟨r₄, h4⟩ := base_rule e C G r₃
  obtain ⟨s, r₅, h5⟩ := hG (J C ⬝ G) _ r₄
  obtain ⟨a, b, h6⟩ := ly_rule (f2 (ms (ba e C) k)) (vq Q (ms (ba e C) (k + 1))) q (J C ⬝ G)
  obtain ⟨x, r₆, h7⟩ := m2_read Q (ms (ba e C) (k + 1)) (ms (ba e C) k) (J C ⬝ G) (a :: b :: s :: r₅)
  obtain ⟨G', r₇, hG', h8⟩ := hy.nu (Q ⬝ e2 (ms (ba e C) k) x) r₆
  obtain ⟨r₈, h9⟩ := base_rule e C G' r₇
  obtain ⟨s', r₉, h10⟩ := hG' (J C ⬝ G') _ r₈
  exact ⟨x, G', s' :: r₉, ((((((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.apps (s :: r₅))).trans h7).trans h8).trans h9 |>.trans h10).cast (by omega)⟩

/-- The stacks that a list of programs meets, each read in a run of its own: `Each b Qs N` says that the first reader takes a letter off `N` and calls its program on a stack on which the rest of the list does the same. -/
def Each (b : Term) : List Term → Term → Prop
  | [], _ => True
  | Q :: Qs, N => ∀ r, ∃ m N' a r', (∃ w, Un b Qs.length w N') ∧ Each b Qs N' ∧ Hd m (on (rq Q ⬝ N) r) (on (Q ⬝ N' ⬝ a) r')
/-- **A list of programs, as long as the stack**: each is called in its turn, by a reader that is started anew from outside, on a stack of as many letters as there are programs left.  For one run see `reads`. -/
theorem chain {e C : Term} : ∀ (Qs : List Term) {w : Nat} {N : Term}, Un (ba e C) Qs.length w N → Each (ba e C) Qs N
  | [], _, _, _ => trivial
  | Q :: Qs, _, _, h => fun r =>
    let ⟨_, _, h1⟩ := pop h
    let ⟨N', G, r', h2, h3⟩ := h1 Q r
    ⟨_, N', nn (J C ⬝ G), r', ⟨_, h2⟩, chain Qs h2, h3⟩

/-- `n` readers around `X`. -/
def rs : Nat → Term → Term
  | 0, X => X
  | n + 1, X => rq (rs n X)
/-- **`n` letters are taken off** and `X` is called on the stack that is left. -/
theorem reads {e C : Term} (X : Term) : ∀ (n : Nat) {k w : Nat} {N : Term}, Un (ba e C) (n + k) w N → ∀ r, ∃ m w' N' r', Un (ba e C) k w' N' ∧
    n ≤ m ∧ Hd m (on (rs n X ⬝ N) r) (on (X ⬝ N') r')
  | 0, k, w, N, h, r => ⟨0, w, N, r, by simpa using h, Nat.le_refl _, .refl _⟩
  | n + 1, k, w, N, h, r => by
    obtain ⟨w₁, _, h1⟩ := pop (k := n + k) (by rwa [show n + k + 1 = n + 1 + k by omega])
    obtain ⟨N₁, G, r₁, h2, h3⟩ := h1 (rs n X) r
    obtain ⟨m, w', N', r', h4, h5, h6⟩ := reads X n h2 (nn (J C ⬝ G) :: r₁)
    exact ⟨_, w', N', r', h4, by omega, h3.trans h6⟩

/-- **The empty stack**: the program of the base is called; `Q` stands only in its third argument. -/
theorem empty_read (Q H C u Z : Term) : ∃ l, Hd 6 (vq Q H ⬝ nn u ⬝ (C ⬝ nn u ⬝ Z)) (on (C ⬝ nn u ⬝ Z ⬝ (Q ⬝ (C ⬝ nn u ⬝ Z))) l) := ⟨[_, _, _], .of_runH rfl⟩
theorem pop_empty {e C N : Term} {w : Nat} (h : Un (ba e C) 0 w N) (Q : Term) (r : List Term) : ∃ Z r',
    Hd (33 + w) (on (rq Q ⬝ N) r) (on (C ⬝ nn (J C ⬝ vq Q N) ⬝ Z ⬝ (Q ⬝ (C ⬝ nn (J C ⬝ vq Q N) ⬝ Z))) r') := by
  have bare : ∀ {k w N}, Un (ba e C) k w N → k = 0 → ∀ V r, ∃ r', Hd w (on (N ⬝ V) r) (on (ba e C ⬝ V) r') := by
    intro k w N h
    induction h with
    | base => exact fun _ _ r => ⟨r, .refl _⟩
    | push => exact fun h => nomatch h
    | rest x _ ih =>
      intro hk V r
      obtain ⟨r₁, h1⟩ := e2_free _ x V r
      obtain ⟨r', h2⟩ := ih hk V r₁
      exact ⟨r', (h1.trans h2).cast (Nat.add_comm _ _)⟩
  obtain ⟨r₁, h1⟩ := rq_rule Q N r
  obtain ⟨r₂, h2⟩ := bare h rfl (vq Q N) r₁
  obtain ⟨r₃, h3⟩ := base_rule e C (vq Q N) r₂
  obtain ⟨l, h4⟩ := empty_read Q N C (J C ⬝ vq Q N) (vq Q N ⬝ nn (J C ⬝ vq Q N))
  exact ⟨_, _, (((h1.trans h2).trans h3).trans (over h4 r₃)).cast (by omega)⟩
/-- **Too few letters**: the program of the base is called. -/
theorem short {e C : Term} (X : Term) : ∀ (n k : Nat) {w : Nat} {N : Term}, Un (ba e C) k w N → k < n → ∀ r, ∃ m a r', Hd m (on (rs n X ⬝ N) r) (on (C ⬝ a) r')
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _, _, h, _, r => let ⟨Z, r', h1⟩ := pop_empty h (rs n X) r; ⟨_, _, Z :: _ :: r', h1⟩
  | n + 1, k + 1, _, _, h, hl, r => by
    obtain ⟨_, _, h1⟩ := pop h
    obtain ⟨N₁, G, r₁, h2, h3⟩ := h1 (rs n X) r
    obtain ⟨m, a, r', h4⟩ := short X n k h2 (Nat.lt_of_succ_lt_succ hl) (nn (J C ⬝ G) :: r₁)
    exact ⟨_, a, r', h3.trans h4⟩

/-- `n` readers around the mark `K`, on a given stack of `k` letters with the mark `I` in its base. -/
def Th (n k : Nat) : Term := rs n K ⬝ ms (ba S I) k
/-- **The threshold**: `K` comes to the head iff there are at least `n` letters. -/
theorem enough (n k : Nat) : Hits (Th n k) ↔ n ≤ k := by
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨m, a, r', h1⟩ := short K n k (un_ms (ba S I) k) h []
    exact ⟨fun hh => absurd hh (OldestFirst.not_hits h1 (by rw [ReturnBase.hdS_eq]; rfl) (by rw [ReturnBase.hdK_eq]; rfl)), fun h' => absurd h' (Nat.not_le.2 h)⟩
  · obtain ⟨j, rfl⟩ := Nat.le.dest h
    obtain ⟨m, w', N', r', _, _, h1⟩ := reads K n (un_ms (ba S I) (n + j)) []
    exact ⟨fun _ => h, fun _ => ⟨_, _, h1, ReturnBase.hdK_eq r' _⟩⟩

/-! ## One decision by a symbol and a state -/

/-- The code of a letter with the symbol `c`. -/
def fs (c y : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ (J c ⬝ y))))
/-- The letter. -/
def sg (c y : Term) : Term := S ⬝ (S ⬝ F1) ⬝ J (fs c y)
/-- Its rest. -/
def es (c y x : Term) : Term := S ⬝ (J c ⬝ y) ⬝ x
theorem sg_write (c y A : Term) (r : List Term) : ∃ q r', Hd 45 (on (sg c y ⬝ A) r) (on (y ⬝ ly (fs c y) A q) r') := by
  have h : ∃ q l, Hd 45 (sg c y ⬝ A) (on (y ⬝ ly (fs c y) A q) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun q h => h.elim fun _ h => ⟨q, _, over h r⟩
theorem sg_read (Q h c y u : Term) (r : List Term) : ∃ x r', Hd 24 (on (vq Q h ⬝ nn u ⬝ (fs c y ⬝ nn u ⬝ (vq Q h ⬝ nn u))) r) (on (Q ⬝ es c y x) r') := by
  have h : ∃ x l, Hd 24 (vq Q h ⬝ nn u ⬝ (fs c y ⬝ nn u ⬝ (vq Q h ⬝ nn u))) (on (Q ⬝ es c y x) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun x h => h.elim fun _ h => ⟨x, _, over h r⟩
/-- The program of the state `0`; `StackTable.B1` is that of the state `1`. -/
def L0 : Term := U S (S ⬝ (S ⬝ U S (U T3 (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S))))
/-- The code that looks at the state. -/
def ds (X0 X1 : Term) : Term := S ⬝ (T3 ⬝ StackTable.act X1) ⬝ (S ⬝ (T3 ⬝ X0))
theorem state0 (X0 X1 y x : Term) (r : List Term) : ∃ a x' r', Hd 63 (on (L0 ⬝ es (ds X0 X1) y x) r) (on (X0 ⬝ (S ⬝ (S ⬝ es (ds X0 X1) y x ⬝ a) ⬝ x')) r') := by
  have h : ∃ a x' l, Hd 63 (L0 ⬝ es (ds X0 X1) y x) (on (X0 ⬝ (S ⬝ (S ⬝ es (ds X0 X1) y x ⬝ a) ⬝ x')) l) := ⟨_, _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun a h => h.elim fun x' h => h.elim fun _ h => ⟨a, x', _, over h r⟩
set_option maxRecDepth 2000 in
theorem state1 (X0 X1 y x : Term) (r : List Term) : ∃ x' r', Hd 109 (on (StackTable.B1 ⬝ es (ds X0 X1) y x) r) (on (X1 ⬝ (S ⬝ es (ds X0 X1) y x ⬝ x')) r') := by
  have h : ∃ x' l, Hd 109 (StackTable.B1 ⬝ es (ds X0 X1) y x) (on (X1 ⬝ (S ⬝ es (ds X0 X1) y x ⬝ x')) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun x' h => h.elim fun _ h => ⟨x', _, over h r⟩
/-- A reader on the letter, over any number for layers: the program it carries gets the rest. -/
theorem sg_top {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (Q c : Term) (r : List Term) : ∃ x r',
    Hd (102 + w + f) (on (rq Q ⬝ sg c y) r) (on (Q ⬝ es c y x) r') := by
  obtain ⟨r₁, h1⟩ := rq_rule Q (sg c y) r
  obtain ⟨q, r₂, h2⟩ := sg_write c y (vq Q (sg c y)) r₁
  obtain ⟨G, r₃, hG, h3⟩ := h _ (vq Q (sg c y)) q r₂
  obtain ⟨r₄, h4⟩ := base_rule e C G r₃
  obtain ⟨s, r₅, h5⟩ := hG (J C ⬝ G) _ r₄
  obtain ⟨a, b, h6⟩ := ly_rule (fs c y) (vq Q (sg c y)) q (J C ⬝ G)
  obtain ⟨x, r', h7⟩ := sg_read Q (sg c y) c y (J C ⬝ G) (a :: b :: s :: r₅)
  exact ⟨x, r', ((((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.apps (s :: r₅))).trans h7).cast (by omega)⟩
/-- **In the state `0`** the first program of the symbol is called. -/
theorem decide0 {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (X0 X1 : Term) (r : List Term) : ∃ x a x' r',
    Hd (165 + w + f) (on (rq L0 ⬝ sg (ds X0 X1) y) r) (on (X0 ⬝ (S ⬝ (S ⬝ es (ds X0 X1) y x ⬝ a) ⬝ x')) r') :=
  let ⟨x, r₁, h1⟩ := sg_top h L0 (ds X0 X1) r
  let ⟨a, x', r', h2⟩ := state0 X0 X1 y x r₁
  ⟨x, a, x', r', (h1.trans h2).cast (by omega)⟩
/-- **In the state `1`** the second. -/
theorem decide1 {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (X0 X1 : Term) (r : List Term) : ∃ x x' r',
    Hd (211 + w + f) (on (rq StackTable.B1 ⬝ sg (ds X0 X1) y) r) (on (X1 ⬝ (S ⬝ es (ds X0 X1) y x ⬝ x')) r') :=
  let ⟨x, r₁, h1⟩ := sg_top h StackTable.B1 (ds X0 X1) r
  let ⟨x', r', h2⟩ := state1 X0 X1 y x r₁
  ⟨x, x', r', (h1.trans h2).cast (by omega)⟩
/-- What is left hands on readers (in the state `0` there is one more rest around it, which costs one step: `TruePop.rest_rule`), -/
theorem left_nn (c y x x' b : Term) (r : List Term) : ∃ r', Hd 7 (on (S ⬝ es c y x ⬝ x' ⬝ nn b) r) (on (y ⬝ nn b) r') := by
  have h : ∃ l, Hd 7 (S ⬝ es c y x ⬝ x' ⬝ nn b) (on (y ⬝ nn b) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- layers, -/
theorem left_ly (c y x x' k A q : Term) (r : List Term) : ∃ r', Hd 9 (on (S ⬝ es c y x ⬝ x' ⬝ ly k A q) r) (on (y ⬝ ly k A q) r') := by
  have h : ∃ l, Hd 9 (S ⬝ es c y x ⬝ x' ⬝ ly k A q) (on (y ⬝ ly k A q) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- and the bottom of a launch. -/
theorem left_bt (c y x x' z : Term) (r : List Term) : ∃ r', Hd 13 (on (S ⬝ es c y x ⬝ x' ⬝ bt2 z) r) (on (y ⬝ bt2 z) r') := by
  have h : ∃ l, Hd 13 (S ⬝ es c y x ⬝ x' ⬝ bt2 z) (on (y ⬝ bt2 z) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The old code is called again**, for every code `c`, when a reader that carries a program comes to what is left.  Whether `y` gets the reader then depends on `c`. -/
theorem old_code (c y x x' Q h : Term) (r : List Term) : ∃ r', Hd 11 (on (S ⬝ es c y x ⬝ x' ⬝ vq Q h) r) (on (c ⬝ vq Q h ⬝ (y ⬝ vq Q h)) r') := by
  have h : ∃ l, Hd 11 (S ⬝ es c y x ⬝ x' ⬝ vq Q h) (on (c ⬝ vq Q h ⬝ (y ⬝ vq Q h)) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The code `S S` hands that reader on to `y`**, literally.  It decides nothing. -/
theorem passes (y x x' Q h : Term) (r : List Term) : ∃ r', Hd 13 (on (S ⬝ es (S ⬝ S) y x ⬝ x' ⬝ vq Q h) r) (on (y ⬝ vq Q h) r') := by
  have h : ∃ l, Hd 13 (S ⬝ es (S ⬝ S) y x ⬝ x' ⬝ vq Q h) (on (y ⬝ vq Q h) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pures : PureS L0 ∧ TransferLoop.sz L0 = 20 ∧ TransferLoop.sz StackTable.B1 = 26 := ⟨by repeat constructor, rfl, rfl⟩

end StateRead
