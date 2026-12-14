import Ski.PushPop
import Ski.OldestFirst
import Ski.OneUnknown
open Term HnfS

/-!
# The oldest symbol sends a program of its own to the whole number (UNIV-P4-FEEDBACK §140)

Notes: `notes/UNIV-P4-FEEDBACK.md` §137, §139, §140; `notes/checks/univ/fb174_return.py`.

**Setting.**  As in `SameCopy` and `PushPop`: `ba e C` is the base with the program `C`, `nn u = S S u` the kind of visitor it sends, `xc c N` the symbol `c` on `N`, `rs e y u` the rest that holds `y`, `hold N n` the holder of `N`.  A **walker** is a term `vr f = S (S S f)`.  All letters are arbitrary terms unless said otherwise.

* **The bottom** (`star_rule`).  `bu e y` differs from the bottom `bt e y` of `SameCopy` in one place: `Bp = U (S S) g` stands for `g`.  On the visitor `S S u`, `u = J C G`, of the base it comes to `C x (G x) ⋯` in `29` steps, with the walker `x = vr (rs e y u)`.  So the packet is itself a walker that holds `y`, and the second argument is already its
  walk through what was written.  The program `Rn = S (J S S)` just runs that argument, in `4` steps (`Rn_rule`).
* **A layer on a walker** (`layer`).  Let `N` be a number on any base `ba e C`, with `w` and `f` steps.  The layer that the symbol `c` has written over `N` comes on a walker `x` to `c x (hold N x) ⋯`, in `31 + w + f` steps.  So a symbol over such a number never lets a walker pass.
* **The oldest symbol is called** (`read`).  Let `y` be a number on `xc d (ba e Rn)`, so that `d` is the symbol next to the base; what stands outside it may hold symbols, dummies and rests (`PushPop.Ln.sym`, `Ln.dummy`, `Nu.rest`).  Then `y` on the bottom that holds `z` comes to `d x (hold (ba e Rn) x) ⋯` in `102 + w + f` steps.  For a plain list of `k` symbols:
  step `74 + 28 k` (`read_syms`).  `read_rest`: the same, `27` steps later, if the oldest symbol stands on the rest of the base: the shape that `PushPop.push_rule` produces.  No run here makes such a word on this base: `Rn` only runs its second argument.
* **The return** (`back`, `read_back`).  The program `ret σ = U S (S (U (J σ) (J S (S S))))`, `15` leaves besides `σ`, as oldest symbol runs the number in its walker once more; a message then falls through the old word to the old bottom, and this calls **`σ x' ⋯` on a walker `x' = vr (rs e z u')` with the number `z` literally in it**.  The word `y` that is read and the number `z` in the bottom may be different; `y` chooses `σ`, and `σ` gets `z`.
  For a list of `k` symbols that starts on its own bottom: step `157 + 62 k`, for every `σ` and all younger symbols (`back_syms`); there `z` is `y`.  The second argument of `σ` and the term `u'` are not described.
* **A decision** (`old_stops`).  In `Old b ws` the oldest symbol is `b`, the younger ones are `ws`; each is `ret K` (marked) or `ret lp`, with an endless `lp`.  The start is closed, over S and `K` (`old_SK`).  It stops iff the **oldest** symbol is the marked one, whatever the younger ones are.  As a stopping set this reads one given bit.  In `OldestFirst.line_stops` the run stops iff there is **some** mark; there the
  unmarked letters pass, here none passes.
* **Why the letters are symbols `xc`** (`no_jl`).  The letters `jl c N` of `OldestFirst` cannot be put on an unknown `N` by a program: by the order law no part `jl c N` with `N` not in `c` ever occurs in the run of a program on `N`, while `N` has not come to the head.  `PushPop.push_rule` puts `xc c` on any `N`.  The nesting law gives more: `Nesting.letter_U`.
* **A walk carries no state** (`walk_j`, `walk_ly`, `behind_j`, `behind_ly`).  A layer visited by `q` gives `q (A q) (k q (A q)) ⋯`: the rest `A` is bound to the same `q`.  If `q` is no tower, nothing that stands behind `q` ever matters for whether `K` comes to the head.

**What this is not.**  The oldest symbol is the one next to the base, and the program of the base gets the whole number earlier (`star_rule`); so to choose the oldest symbol does no more than to choose that program.  What is shown is that a symbol gets control, at an exact step for every list of younger symbols, and that the number comes back literally.
There is one decision for each start: `σ` gets a walker, and no program is given that puts a symbol on the number in a walker, or that starts another round from it.  Nothing is taken out of the number.  `σ` stands in the symbol, not in a table in the base.
The words in the decision are given.  Nothing is said about tag systems or universality.
-/

namespace ReadReturn
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter OwnRacer SelfStop CodedLetter SameCopy PushPop
open OldestFirst (vr jl)
open HeadTypes (Hits)
open SlotToll (Tower)

/-! ## The bottom -/

/-- It starts a term on `J x`, which holds it. -/
def Bp : Term := U (S ⬝ S) g
theorem Bp_rule (x : Term) (r : List Term) : ∃ r', Hd 11 (on (Bp ⬝ x) r) (on (x ⬝ J x) r') := by
  have h : ∃ l, Hd 11 (Bp ⬝ x) (on (x ⬝ J x) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The bottom that holds `y`. -/
def bu (e y : Term) : Term := S ⬝ (S ⬝ Bp) ⬝ (S ⬝ (S ⬝ (J e ⬝ y)))
/-- **The bottom calls the program on a walker that holds `y`**; the second argument is the walk. -/
theorem star_rule (e y C G w : Term) (r : List Term) : ∃ r',
    Hd 29 (on (bu e y ⬝ nn (J C ⬝ G) ⬝ w) r) (on (C ⬝ vr (rs e y (J C ⬝ G)) ⬝ (G ⬝ vr (rs e y (J C ⬝ G)))) r') := by
  have h : ∃ l, Hd 29 (bu e y ⬝ nn (J C ⬝ G)) (on (C ⬝ vr (rs e y (J C ⬝ G)) ⬝ (G ⬝ vr (rs e y (J C ⬝ G)))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h (w :: r)⟩
/-- The program that runs its second argument. -/
def Rn : Term := S ⬝ (J S ⬝ S)
theorem Rn_rule (x R : Term) (r : List Term) : ∃ r', Hd 4 (on (Rn ⬝ x ⬝ R) r) (on R r') := by
  have h : ∃ l, Hd 4 (Rn ⬝ x ⬝ R) (on R l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## A walker on a layer -/

theorem layer_in (c N A f : Term) (r : List Term) : ∃ r', Hd 15 (on (sl c N A ⬝ vr f) r) (on (N ⬝ (vr f ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ vr f))) r') := by
  have h : ∃ l, Hd 15 (sl c N A ⬝ vr f) (on (N ⬝ (vr f ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ vr f))) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem layer_out (c N f u w : Term) (r : List Term) : ∃ r', Hd 6 (on (vr f ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ vr f) ⬝ nn u ⬝ w) r) (on (c ⬝ vr f ⬝ hold N (vr f)) r') := by
  have h : ∃ l, Hd 6 (vr f ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ N)) ⬝ vr f) ⬝ nn u) (on (c ⬝ vr f ⬝ hold N (vr f)) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h (w :: r)⟩
/-- **A symbol over a number `N` on a base `ba e C` does not let a walker pass**: its program is called, with the walker and a holder of `N`.  It runs `N` once. -/
theorem layer {e C N : Term} {w f : Nat} (h : Nu (ba e C) w f N) (c A v : Term) (r : List Term) : ∃ r',
    Hd (31 + w + f) (on (sl c N A ⬝ vr v) r) (on (c ⬝ vr v ⬝ hold N (vr v)) r') := by
  obtain ⟨r₁, h1⟩ := layer_in c N A v r
  obtain ⟨G, r₂, hG, h2⟩ := h _ r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨q, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨r', h5⟩ := layer_out c N v (J C ⬝ G) q r₄
  exact ⟨r', ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)⟩

/-! ## The oldest symbol is called -/

/-- A number on a number is a number. -/
theorem trans {b b' y : Term} {w f w' f' : Nat} (h : Nu b' w f y) (h' : Nu b w' f' b') : Nu b (w + w') (f + f') y := fun A r =>
  let ⟨A', r₁, hA, h1⟩ := h A r
  let ⟨B, r', hB, h2⟩ := h' A' r₁
  ⟨B, r', Nat.add_comm f' f ▸ hB.trans hA, h1.trans h2⟩
theorem one (b d : Term) : Nu b 22 6 (xc d b) := (Nu.zero b).ln.sym d
/-- A symbol on the rest of `b`, as a program puts it on. -/
theorem one_rest (e b d u : Term) : Nu b 33 8 (xc d (rs e b u)) := ((Nu.zero b).rest e u).sym d

/-- **The oldest symbol is called**, with a walker that holds `z` and a holder of the bare base.  `G` is what the number has written; it falls to the bottom. -/
theorem read {e e' d y : Term} {w f : Nat} (h : Nu (xc d (ba e Rn)) w f y) (z : Term) (r : List Term) : ∃ G r', Falls (f + 6) G (bu e' z) ∧
    Hd (102 + w + f) (on (y ⬝ bu e' z) r) (on (d ⬝ vr (rs e' z (J Rn ⬝ G)) ⬝ hold (ba e Rn) (vr (rs e' z (J Rn ⬝ G)))) r') := by
  obtain ⟨A, r₁, hA, h1⟩ := h (bu e' z) r
  obtain ⟨r₂, h2⟩ := sym_rule d (ba e Rn) A r₁
  obtain ⟨r₃, h3⟩ := base_rule e Rn (sl d (ba e Rn) A) r₂
  have hG : Falls (f + 6) (sl d (ba e Rn) A) (bu e' z) := Nat.add_comm 6 f ▸ (fall_ly _ A _).trans hA
  obtain ⟨q, r₄, h4⟩ := hG (J Rn ⬝ sl d (ba e Rn) A) _ r₃
  obtain ⟨r₅, h5⟩ := star_rule e' z Rn (sl d (ba e Rn) A) q r₄
  obtain ⟨r₆, h6⟩ := Rn_rule _ _ r₅
  obtain ⟨r', h7⟩ := layer (Nu.zero (ba e Rn)) d A (rs e' z (J Rn ⬝ sl d (ba e Rn) A)) r₆
  exact ⟨_, r', hG, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩

/-- The rest hands what a walker makes of a layer on to its number, under a wrapper. -/
theorem rest_walk (e y u v p : Term) (r : List Term) : ∃ r', Hd 10 (on (rs e y u ⬝ (vr v ⬝ p)) r) (on (y ⬝ (nn u ⬝ (vr v ⬝ p))) r') := by
  have h : ∃ l, Hd 10 (rs e y u ⬝ (vr v ⬝ p)) (on (y ⬝ (nn u ⬝ (vr v ⬝ p))) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- A walker on the wrapped layer of a symbol that stands on the rest of a base. -/
theorem layer_rest (e C c e₀ u₀ A v : Term) (r : List Term) : ∃ r',
    Hd 45 (on (nn u₀ ⬝ sl c (rs e₀ (ba e C) u₀) A ⬝ vr v) r) (on (c ⬝ vr v ⬝ hold (rs e₀ (ba e C) u₀) (vr v)) r') := by
  have h0 : ∀ L x : Term, Hd 2 (nn u₀ ⬝ L ⬝ x) (L ⬝ x ⬝ (u₀ ⬝ L ⬝ x)) := fun _ _ => .of_runH rfl
  obtain ⟨r₁, h1⟩ := layer_in c (rs e₀ (ba e C) u₀) A v ((u₀ ⬝ sl c (rs e₀ (ba e C) u₀) A ⬝ vr v) :: r)
  obtain ⟨r₂, h2⟩ := rest_walk e₀ (ba e C) u₀ v (S ⬝ c ⬝ J (S ⬝ (S ⬝ rs e₀ (ba e C) u₀)) ⬝ vr v) r₁
  obtain ⟨r₃, h3⟩ := base_rule e C (nn u₀ ⬝ (vr v ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ rs e₀ (ba e C) u₀)) ⬝ vr v))) r₂
  obtain ⟨q, r₄, h4⟩ := fall_wrap u₀ (vr v ⬝ (S ⬝ c ⬝ J (S ⬝ (S ⬝ rs e₀ (ba e C) u₀)) ⬝ vr v)) _ _ r₃
  obtain ⟨r', h5⟩ := layer_out c (rs e₀ (ba e C) u₀) v _ q r₄
  exact ⟨r', (((((h0 _ _).apps r).trans h1).trans h2).trans h3).trans h4 |>.trans h5⟩
/-- **The same if the oldest symbol stands on the rest of the base**, the shape that `PushPop.push_rule` produces.  No run here makes such a word on a base with `Rn`. -/
theorem read_rest {e e₀ e' u₀ d y : Term} {w f : Nat} (h : Nu (xc d (rs e₀ (ba e Rn) u₀)) w f y) (z : Term) (r : List Term) : ∃ G r', Falls (f + 8) G (bu e' z) ∧
    Hd (129 + w + f) (on (y ⬝ bu e' z) r) (on (d ⬝ vr (rs e' z (J Rn ⬝ G)) ⬝ hold (rs e₀ (ba e Rn) u₀) (vr (rs e' z (J Rn ⬝ G)))) r') := by
  obtain ⟨A, r₁, hA, h1⟩ := h (bu e' z) r
  obtain ⟨r₂, h2⟩ := sym_rule d (rs e₀ (ba e Rn) u₀) A r₁
  obtain ⟨r₃, h3⟩ := rest_ly e₀ (ba e Rn) u₀ _ A _ r₂
  obtain ⟨r₄, h4⟩ := base_rule e Rn (nn u₀ ⬝ sl d (rs e₀ (ba e Rn) u₀) A) r₃
  have hG : Falls (f + 8) (nn u₀ ⬝ sl d (rs e₀ (ba e Rn) u₀) A) (bu e' z) := Nat.add_comm 8 f ▸ ((fall_wrap u₀ _).trans (fall_ly _ A _)).trans hA
  obtain ⟨q, r₅, h5⟩ := hG (J Rn ⬝ (nn u₀ ⬝ sl d (rs e₀ (ba e Rn) u₀) A)) _ r₄
  obtain ⟨r₆, h6⟩ := star_rule e' z Rn (nn u₀ ⬝ sl d (rs e₀ (ba e Rn) u₀) A) q r₅
  obtain ⟨r₇, h7⟩ := Rn_rule _ _ r₆
  obtain ⟨r', h8⟩ := layer_rest e Rn d e₀ u₀ A (rs e' z (J Rn ⬝ (nn u₀ ⬝ sl d (rs e₀ (ba e Rn) u₀) A))) r₇
  exact ⟨_, r', hG, (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).cast (by omega)⟩

theorem syms_old (b d : Term) : ∀ cs, Nu (xc d b) (22 * cs.length) (6 * cs.length) (syms b (cs ++ [d]))
  | [] => .zero _
  | c :: cs => (syms_old b d cs).ln.sym c
/-- For `k` symbols, the youngest first in the list: step `74 + 28 k`. -/
theorem read_syms (e e' d : Term) (cs : List Term) (z : Term) (r : List Term) : ∃ v r',
    Hd (74 + 28 * (cs.length + 1)) (on (syms (ba e Rn) (cs ++ [d]) ⬝ bu e' z) r) (on (d ⬝ vr (rs e' z v) ⬝ hold (ba e Rn) (vr (rs e' z v))) r') :=
  let ⟨_, r', _, h⟩ := read (e' := e') (syms_old (ba e Rn) d cs) z r
  ⟨_, r', h.cast (by omega)⟩

/-! ## The return -/

/-- The symbol that sends `σ` to the number. -/
def ret (σ : Term) : Term := U S (S ⬝ U (J σ) (J S ⬝ (S ⬝ S)))
theorem ret_size (σ : Term) : TransferLoop.sz (ret σ) = 15 + TransferLoop.sz σ := by
  simp only [ret, U, J, TransferLoop.sz]; omega
/-- What the message holds beside `σ`. -/
def ms (x : Term) : Term := x ⬝ (S ⬝ x)
set_option maxRecDepth 20000 in
theorem ret_rule (σ e z u E : Term) (r : List Term) : ∃ r',
    Hd 33 (on (ret σ ⬝ vr (rs e z u) ⬝ E) r) (on (z ⬝ (nn u ⬝ nn (J σ ⬝ ms (vr (rs e z u))))) r') := by
  have h : ∃ l, Hd 33 (ret σ ⬝ vr (rs e z u) ⬝ E) (on (z ⬝ (nn u ⬝ nn (J σ ⬝ ms (vr (rs e z u))))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The message gets to the old word `G`, with an entry below. -/
theorem turn (C G v u : Term) (w : Term) (r : List Term) : ∃ q r', Hd 11 (on (nn (J C ⬝ G) ⬝ nn v ⬝ nn u ⬝ w) r) (on (G ⬝ nn v ⬝ q) r') := by
  have h : ∃ q l, Hd 11 (nn (J C ⬝ G) ⬝ nn v ⬝ nn u) (on (G ⬝ nn v ⬝ q) l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
  obtain ⟨q, _, h⟩ := h
  exact ⟨q, _, over h (w :: r)⟩
/-- **The return**: `z` is any number on any base, `G` any term that falls to the bottom that holds `z`.  The program `σ` is called on a walker that holds `z`. -/
theorem back {e e' C C' z G : Term} {w f p : Nat} (hz : Nu (ba e C) w f z) (hG : Falls p G (bu e' z)) (σ E : Term) (r : List Term) : ∃ u s r',
    Hd (83 + w + f + p) (on (ret σ ⬝ vr (rs e' z (J C' ⬝ G)) ⬝ E) r) (on (σ ⬝ vr (rs e' z u) ⬝ s) r') := by
  obtain ⟨r₁, h1⟩ := ret_rule σ e' z (J C' ⬝ G) E r
  obtain ⟨B, r₂, hB, h2⟩ := hz _ r₁
  obtain ⟨r₃, h3⟩ := base_rule e C B r₂
  obtain ⟨q, r₄, h4⟩ := hB (J C ⬝ B) _ r₃
  obtain ⟨q', r₅, h5⟩ := turn C' G (J σ ⬝ ms (vr (rs e' z (J C' ⬝ G)))) (J C ⬝ B) q r₄
  obtain ⟨q'', r₆, h6⟩ := hG _ q' r₅
  obtain ⟨r', h7⟩ := star_rule e' z σ (ms (vr (rs e' z (J C' ⬝ G)))) q'' r₆
  exact ⟨_, _, r', ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩
/-- **Read and return**: the oldest symbol `ret σ` of `y` decides that `σ` gets the number `z` in the bottom.  `y` and `z` are two numbers here; they are the same in `back_syms`. -/
theorem read_back {e e₁ e' C σ y z : Term} {w f w₁ f₁ : Nat} (h : Nu (xc (ret σ) (ba e Rn)) w f y) (hz : Nu (ba e₁ C) w₁ f₁ z) (r : List Term) : ∃ u s r',
    Hd (191 + w + 2 * f + w₁ + f₁) (on (y ⬝ bu e' z) r) (on (σ ⬝ vr (rs e' z u) ⬝ s) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := read (e' := e') h z r
  obtain ⟨u, s, r', h2⟩ := back (C' := Rn) hz hG σ (hold (ba e Rn) (vr (rs e' z (J Rn ⬝ G)))) r₁
  exact ⟨u, s, r', (h1.trans h2).cast (by omega)⟩
/-- The same for an oldest symbol on the rest of the base. -/
theorem read_back_rest {e e₀ e₁ e' u₀ C σ y z : Term} {w f w₁ f₁ : Nat} (h : Nu (xc (ret σ) (rs e₀ (ba e Rn) u₀)) w f y) (hz : Nu (ba e₁ C) w₁ f₁ z) (r : List Term) : ∃ u s r',
    Hd (220 + w + 2 * f + w₁ + f₁) (on (y ⬝ bu e' z) r) (on (σ ⬝ vr (rs e' z u) ⬝ s) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := read_rest (e' := e') h z r
  obtain ⟨u, s, r', h2⟩ := back (C' := Rn) hz hG σ (hold (rs e₀ (ba e Rn) u₀) (vr (rs e' z (J Rn ⬝ G)))) r₁
  exact ⟨u, s, r', (h1.trans h2).cast (by omega)⟩
/-- A list of symbols on its own bottom, the youngest first: **`σ` is called at step `157 + 62 k`**, `k` the number of symbols, and gets the whole number. -/
theorem back_syms (e e' σ : Term) (cs : List Term) (r : List Term) : ∃ u s r',
    Hd (157 + 62 * (cs.length + 1)) (on (syms (ba e Rn) (cs ++ [ret σ]) ⬝ bu e' (syms (ba e Rn) (cs ++ [ret σ]))) r)
      (on (σ ⬝ vr (rs e' (syms (ba e Rn) (cs ++ [ret σ])) u) ⬝ s) r') := by
  have h := syms_old (ba e Rn) (ret σ) cs
  obtain ⟨u, s, r', h1⟩ := read_back (e' := e') h (trans h (one (ba e Rn) (ret σ))) r
  exact ⟨u, s, r', h1.cast (by omega)⟩

/-! ## A decision -/

/-- The marked symbol sends `K`, the other one a program that never stops. -/
def sy (b : Bool) : Term := ret (if b then K else EvenOdd.lp)
/-- The oldest symbol `b`, the younger ones `ws`, the youngest first; on its own bottom. -/
def Old (b : Bool) (ws : List Bool) : Term := syms (ba S Rn) (ws.map sy ++ [sy b]) ⬝ bu S (syms (ba S Rn) (ws.map sy ++ [sy b]))
/-- **The run stops iff the oldest symbol is the marked one**, `K` inert. -/
theorem old_stops (b : Bool) (ws : List Bool) : Race.Stops (Old b ws) ↔ b = true := by
  obtain ⟨u, s, r', h⟩ := back_syms S S (if b then K else EvenOdd.lp) (ws.map sy) []
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨_, _, h, .inl (ReturnBase.hdK_eq r' _)⟩⟩
  | false => exact ⟨fun hs => absurd hs (Race.Endless.of_hd h (EvenOdd.lp_endless _ (s :: r'))).not_stops, fun h => nomatch h⟩
theorem sy_SK (b : Bool) : Race.SK (sy b) := by cases b <;> repeat constructor
theorem syms_SK {b : Term} (hb : Race.SK b) : ∀ cs : List Term, (∀ c ∈ cs, Race.SK c) → Race.SK (syms b cs)
  | [], _ => hb
  | c :: cs, h => by
    have h1 := h c (.head _)
    have h2 := syms_SK hb cs fun d hd => h d (.tail _ hd)
    show Race.SK (xc c (syms b cs))
    repeat first | exact h1 | exact h2 | constructor
/-- The start is over S and `K`. -/
theorem old_SK (b : Bool) (ws : List Bool) : Race.SK (Old b ws) := by
  have h : Race.SK (syms (ba S Rn) (ws.map sy ++ [sy b])) := syms_SK (by repeat constructor) _ fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hc
      exact sy_SK a
    · cases hc with
      | head => exact sy_SK b
      | tail _ h => cases h
  unfold Old
  refine .app h ?_
  repeat first | exact h | constructor

/-! ## Letters with a free code cannot be put on -/

open RightRank (Part Mark)
/-- **No program puts a letter `jl c` on an unknown `N`**, with `c` free of `N`: `N` is an inert atom, the program `p` is free of it and has no further argument.  See also `Nesting.letter_U`. -/
theorem no_jl {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v c : Term} (h : Hd n (p ⬝ N) v) (hc : ¬ Part N c) : ¬ Part (jl c N) v := fun q => by
  have h1 := (OneUnknown.order hN hp h q (.right _ (.right _ .refl))).1
  rcases OneUnknown.part_app hN h1 with h1 | h1
  · rcases hN with rfl | rfl <;> cases h1
  rcases OneUnknown.part_app hN h1 with h1 | h1
  · rcases OneUnknown.part_app hN h1 with h1 | h1 <;> rcases hN with rfl | rfl <;> cases h1
  · exact hc h1

/-! ## A walk carries no state -/

/-- On a layer `J c A` the visitor `q` comes to the head; the rest `A` is bound to the same `q`. -/
theorem walk_j (c A q : Term) : Hd 3 (J c ⬝ A ⬝ q) (q ⬝ (A ⬝ q) ⬝ (c ⬝ q ⬝ (A ⬝ q))) := .of_runH rfl
theorem walk_ly (k A p q : Term) : Hd 4 (ly k A p ⬝ q) (q ⬝ (A ⬝ q) ⬝ (k ⬝ q ⬝ (A ⬝ q)) ⬝ (p ⬝ q)) := .of_runH rfl
theorem nt_app {A q : Term} (hq : ¬ Tower q) : ¬ Tower (A ⬝ q) := fun h => by cases h with | app h => exact hq h
/-- **What stands behind the visitor never matters**, for a visitor that is no tower. -/
theorem behind_j (c A : Term) {q : Term} (hq : ¬ Tower q) (r r' : List Term) : Hits (on (J c ⬝ A ⬝ q) r) ↔ Hits (on (J c ⬝ A ⬝ q) r') :=
  (Forget.hits_hd ((walk_j c A q).apps r)).trans ((Travel.two_hits hq (nt_app hq) (nt_app (nt_app hq)) r r').trans (Forget.hits_hd ((walk_j c A q).apps r')).symm)
theorem behind_ly (k A p : Term) {q : Term} (hq : ¬ Tower q) (r r' : List Term) : Hits (on (ly k A p ⬝ q) r) ↔ Hits (on (ly k A p ⬝ q) r') :=
  (Forget.hits_hd ((walk_ly k A p q).apps r)).trans ((Travel.two_hits hq (nt_app hq) (nt_app (nt_app hq)) ((p ⬝ q) :: r) ((p ⬝ q) :: r')).trans (Forget.hits_hd ((walk_ly k A p q).apps r')).symm)

end ReadReturn
