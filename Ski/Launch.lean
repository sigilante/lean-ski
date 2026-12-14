import Ski.ReadReturn
open Term HnfS

/-!
# The program starts its number on a packet from which the top symbol can be read (UNIV-P4-FEEDBACK §143)

Notes: `notes/UNIV-P4-FEEDBACK.md` §137, §138, §143; `notes/checks/univ/fb181_launch5.py`.

**Setting.**  As in `SameCopy` and `PushPop`: `ba e C` is the base with the program `C`, `nn u = S S u` the visitor it sends, and `Nu b w f y` says that `y` is a number on `b`: on every visitor it comes to `b` in `w` steps, and what it has written falls back to the visitor in `f` steps.  All letters are arbitrary terms unless said otherwise.

* **LAUNCH, the small form** (`L1_launch`, `L1_good`, `L1_free`).  `F1`, pure S, `17` leaves: `F1 r` comes to `r Z ⋯` in `16` steps with `Z = S (T3 (S r))`, `T3 = S (S (S S))`.  `Z P q` comes to `q (S r q) ⋯` in `5` steps, and `S r q v` to `r v (q v)` in one.  So the first visitor of `r` can hand out a term that later gives `r` any visitor `v`.
* **LAUNCH, the packet** (`launch`).  `F2`, pure S, `20` leaves: `F2 y` starts `y` on the bottom `bt2 y` (`15` steps), and for every number `y` on a base `ba e C` the program `C` is called on the packet `pk2 y u = S (S S (S y) (nn u))`, at step `48 + w + f`.
* **The top symbol is read from the packet** (`visit`, `read_top`, `read_sym`).  `pk2 y u a (S S b)` comes to `y (S S b) ⋯` in `8` steps, for every `a` and `b`, and a visitor `S S b` calls the code of the top letter.  For the symbols `xc c N` of `PushPop` at step `56 + w + f`, with the holder of `N`; for the letters `xi c y` below at step `58 + w + f`.
* **A letter whose code can return to the program** (`xi_rule`, `push_rule`).  `xi c y` is a chain of closed prefixes on `y` if `c` is closed, and `px c M y` comes to `M (xi c y) ⋯` in `14` steps for every `y`.  The letter costs `23` steps to pass and `6` to fall (`nu_xi`).  Its code gets `nn u` and `hh y (nn u)`, which holds `y`.
* **The answer** (`answer`).  For the codes `c0` (`6` leaves) and `c1` (`15` leaves) the program `C` of the base is called again, on `a0 y n = S (hh y n)` or on `a1 y n = S (S S (S (hh y n)))`, at step `79 + w + f` or `87 + w + f`.  The codes do not hold the program.
* **A decision by the top symbol** (`decide0`, `decide1`, `decides`).  With the program `dec X0 X1 = S (T3 X1) (J X0)` in the base, the read from the packet of a word over the two letters calls `X1` if the top code is `c1` and `X0` if it is `c0`, for all `X0`, `X1`: for `k` letters below the top at step `98 + 29 k` and `116 + 58 k`.
  The two calls are not alike: `X1` gets the answer itself, `X0` a fresh visitor of the base, and the answer only applied to it, as second argument (`decide1`, `decide0`; `decides` hides this).
  `top_stops`: closed starts over S and `K`, one for each nonempty list of marks, that stop iff the TOP letter is marked, `K` inert.  In `ReadReturn.old_stops` the OLDEST symbol decides, and there the programs stand in the symbols; here both stand in the base, and the symbols hold only `c0` or `c1`.
* **Given words with a true rest** (`pi_rule`, `pi_read`, `rest_free`, `skips`).  The letter `pi c y = S (S y) (S S (S c (T3 (S y))))` costs `2` steps to pass and `2` to fall.  A visitor `S S b` calls `c` on `S S b` and on the rest `er y b = T3 (S y) (S S b)`, and `er y b v` comes to `y v ⋯` in `7` steps for every `v`.  The code `skip`, `7` leaves, starts `y` again on a visitor of the same kind.
  So with `k` letters `pi skip` on top of `pi c y` the code `c` is called, for every `k`, at step `19 + s + k (31 + s) + 2 k (k + 1)`, `s = w + f` for `y`.

**What this is not.**  The rest in an answer is no rest of a stack that a program could use again and again.  On the visitor `S`, with an entry below, `hh y n` does let the next symbol be read (`StackStop.eps_reads`); in the review no other visitor of at most `8` leaves did (a search, not a theorem), and no program here uses it.  Each such read needs a bare `S` as visitor; by hand, from `RightRank`, a run has only boundedly many of them (§138).  The letters `pi` have such a rest, but no program is given that puts one on an unknown number, so words with them are given words; `TruePop.lam` is a letter with such a rest that a program does put on.
No closed loop is built from these parts: the decider has one decision for each start, and it does not tell the packet of a launch from the answer `a0`: in the runs tried both go to `X0`.  At most one stack is in sight, not a tape.  Nothing is said about universality.
-/

namespace Launch
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop

/-! ## LAUNCH, the small form -/

def T3 : Term := S ⬝ (S ⬝ (S ⬝ S))
def F1 : Term := U S (U T3 (S ⬝ U (S ⬝ S) (S ⬝ S) ⬝ S))
theorem F1_pure : PureS F1 ∧ TransferLoop.sz F1 = 17 := ⟨by repeat constructor, rfl⟩
/-- The first visitor of `r`. -/
def Z1 (r : Term) : Term := S ⬝ (T3 ⬝ (S ⬝ r))
theorem L1_launch (r : Term) (q : List Term) : ∃ q', Hd 16 (on (F1 ⬝ r) q) (on (r ⬝ Z1 r) q') := by
  have h : ∃ l, Hd 16 (F1 ⬝ r) (on (r ⬝ Z1 r) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h q⟩
theorem L1_good (r P q : Term) (s : List Term) : ∃ s', Hd 5 (on (Z1 r ⬝ P ⬝ q) s) (on (q ⬝ (S ⬝ r ⬝ q)) s') := by
  have h : ∃ l, Hd 5 (Z1 r ⬝ P ⬝ q) (on (q ⬝ (S ⬝ r ⬝ q)) l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h s⟩
/-- `S r q` gives `r` any visitor. -/
theorem L1_free (r q v : Term) : Hd 1 (S ⬝ r ⬝ q ⬝ v) (r ⬝ v ⬝ (q ⬝ v)) := .of_runH rfl

/-! ## LAUNCH, the packet -/

/-- The bottom. -/
def bt2 (y : Term) : Term := S ⬝ (S ⬝ g) ⬝ (S ⬝ S ⬝ (S ⬝ y))
/-- The packet that holds `y`. -/
def pk2 (y u : Term) : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ y) ⬝ nn u)
def F2 : Term := U S (U (S ⬝ S) (S ⬝ g ⬝ (S ⬝ (S ⬝ g))))
theorem F2_pure : PureS F2 ∧ TransferLoop.sz F2 = 20 := ⟨by repeat constructor, rfl⟩
theorem start (y : Term) (r : List Term) : ∃ r', Hd 15 (on (F2 ⬝ y) r) (on (y ⬝ bt2 y) r') := by
  have h : ∃ l, Hd 15 (F2 ⬝ y) (on (y ⬝ bt2 y) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem bottom (y C G : Term) (r : List Term) : ∃ r',
    Hd 23 (on (bt2 y ⬝ nn (J C ⬝ G)) r) (on (C ⬝ pk2 y (J C ⬝ G) ⬝ (G ⬝ pk2 y (J C ⬝ G))) r') := by
  have h : ∃ l, Hd 23 (bt2 y ⬝ nn (J C ⬝ G)) (on (C ⬝ pk2 y (J C ⬝ G) ⬝ (G ⬝ pk2 y (J C ⬝ G))) l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **LAUNCH**: the program in the base of the number `y` gets the packet that holds `y`. -/
theorem launch {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (r : List Term) : ∃ G r', Falls f G (bt2 y) ∧
    Hd (48 + w + f) (on (F2 ⬝ y) r) (on (C ⬝ pk2 y (J C ⬝ G) ⬝ (G ⬝ pk2 y (J C ⬝ G))) r') := by
  obtain ⟨r₁, h1⟩ := start y r
  obtain ⟨G, r₂, hG, h2⟩ := h (bt2 y) r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨q, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨r', h5⟩ := bottom y C G (q :: r₄)
  exact ⟨G, r', hG, ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)⟩
/-- From the packet `y` gets the visitor `S S b`, for every `a` and `b`. -/
theorem visit (y u a b : Term) (r : List Term) : ∃ r', Hd 8 (on (pk2 y u ⬝ a ⬝ nn b) r) (on (y ⬝ nn b) r') := by
  have h : ∃ l, Hd 8 (pk2 y u ⬝ a ⬝ nn b) (on (y ⬝ nn b) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The top symbol of `PushPop` is read from the packet**, with the holder of the rest. -/
theorem read_sym {e C N : Term} {w f : Nat} (h : Ln (ba e C) w f N) (c a b u : Term) (r : List Term) : ∃ v r',
    Hd (56 + w + f) (on (pk2 (xc c N) u ⬝ a ⬝ nn b) r) (on (c ⬝ nn v ⬝ hold N (nn v)) r') := by
  obtain ⟨r₁, h1⟩ := visit (xc c N) u a b r
  obtain ⟨v, r', h2⟩ := shown_n h b c r₁
  exact ⟨v, r', (h1.trans h2).cast (by omega)⟩

/-! ## A letter whose code can return to the program -/

/-- What holds the rest `y`, before it gets the visitor. -/
def hh (y : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ y))
def tx (c y : Term) : Term := S ⬝ S ⬝ (S ⬝ c) ⬝ hh y
/-- The letter. -/
def xi (c y : Term) : Term := wl (tx c y)
/-- The layer it writes. -/
def gx (c y A : Term) : Term := S ⬝ (J (tx c y) ⬝ A) ⬝ (S ⬝ c ⬝ hh y ⬝ (S ⬝ (J (tx c y) ⬝ A)))
theorem xi_rule (c y A : Term) (r : List Term) : ∃ r', Hd 23 (on (xi c y ⬝ A) r) (on (y ⬝ gx c y A) r') := by
  have h : ∃ l, Hd 23 (xi c y ⬝ A) (on (y ⬝ gx c y A) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem xi_fall (c y A u : Term) : ∃ a b, Hd 6 (gx c y A ⬝ nn u) (A ⬝ nn u ⬝ (tx c y ⬝ nn u ⬝ (A ⬝ nn u)) ⬝ a ⬝ b) := ⟨_, _, .of_runH rfl⟩
theorem xi_falls (c y A : Term) : Falls 6 (gx c y A) A := fun u w r =>
  let ⟨a, b, h⟩ := xi_fall c y A u
  ⟨_, a :: b :: w :: r, h.apps (w :: r)⟩
/-- The letter on a number is a number. -/
theorem nu_xi {b y : Term} {w f : Nat} (h : Nu b w f y) (c : Term) : Nu b (w + 23) (f + 6) (xi c y) := fun A r =>
  let ⟨r₁, h1⟩ := xi_rule c y A r
  let ⟨G, r', hG, h2⟩ := h (gx c y A) r₁
  ⟨G, r', hG.trans (xi_falls c y A), (h1.trans h2).cast (Nat.add_comm _ _)⟩
/-- The program that puts the letter on and goes on with `M`. -/
def px (c M : Term) : Term := U S (U S (U (S ⬝ S) (U (S ⬝ S ⬝ (S ⬝ c)) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) M))))))
/-- **A program writes this letter on any `y`.** -/
theorem push_rule (c M y : Term) (r : List Term) : ∃ r', Hd 14 (on (px c M ⬝ y) r) (on (M ⬝ xi c y) r') := by
  have h : ∃ l, Hd 14 (px c M ⬝ y) (on (M ⬝ xi c y) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The visitor `S S b` at the bottom calls the code. -/
theorem xi_read (c y b u X : Term) (r : List Term) : ∃ r', Hd 11 (on (nn b ⬝ nn u ⬝ (tx c y ⬝ nn u ⬝ X)) r) (on (c ⬝ nn u ⬝ (hh y ⬝ nn u)) r') := by
  have h : ∃ l, Hd 11 (nn b ⬝ nn u ⬝ (tx c y ⬝ nn u ⬝ X)) (on (c ⬝ nn u ⬝ (hh y ⬝ nn u)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **READ**: from the packet the code of the top letter is called. -/
theorem read_top {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (c a b u : Term) (r : List Term) : ∃ G r',
    Hd (58 + w + f) (on (pk2 (xi c y) u ⬝ a ⬝ nn b) r) (on (c ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) r') := by
  obtain ⟨r₁, h1⟩ := visit (xi c y) u a b r
  obtain ⟨r₂, h2⟩ := xi_rule c y (nn b) r₁
  obtain ⟨G, r₃, hG, h3⟩ := h (gx c y (nn b)) r₂
  obtain ⟨r₄, h4⟩ := base_rule e C G r₃
  obtain ⟨q, r₅, h5⟩ := hG (J C ⬝ G) _ r₄
  obtain ⟨x, z, h6⟩ := xi_fall c y (nn b) (J C ⬝ G)
  obtain ⟨r', h7⟩ := xi_read c y b (J C ⬝ G) _ (x :: z :: q :: r₅)
  exact ⟨G, r', ((((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.apps (q :: r₅))).trans h7).cast (by omega)⟩

/-! ## Two codes that return -/

def c0 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S)
def c1 : Term := S ⬝ U S (U (S ⬝ S) (S ⬝ g ⬝ S))
theorem codes_size : TransferLoop.sz c0 = 6 ∧ TransferLoop.sz c1 = 15 ∧ PureS c0 ∧ PureS c1 := ⟨rfl, rfl, by repeat constructor, by repeat constructor⟩
/-- The two answers. -/
def a0 (y n : Term) : Term := S ⬝ (hh y ⬝ n)
def a1 (y n : Term) : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ (hh y ⬝ n)))
theorem ret0 (y C G : Term) (r : List Term) : ∃ r', Hd 21 (on (c0 ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) r) (on (C ⬝ a0 y (nn (J C ⬝ G))) r') := by
  have h : ∃ l, Hd 21 (c0 ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) (on (C ⬝ a0 y (nn (J C ⬝ G))) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem ret1 (y C G : Term) (r : List Term) : ∃ r', Hd 29 (on (c1 ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) r) (on (C ⬝ a1 y (nn (J C ⬝ G))) r') := by
  have h : ∃ l, Hd 29 (c1 ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) (on (C ⬝ a1 y (nn (J C ⬝ G))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
def code (i : Bool) : Term := if i then c1 else c0
def ans (i : Bool) (y n : Term) : Term := if i then a1 y n else a0 y n
/-- **RETURN**: from the packet the program is called again; the answer depends on the top letter and holds the rest `y`. -/
theorem answer {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (i : Bool) (a b u : Term) (r : List Term) : ∃ v r',
    Hd ((if i then 87 else 79) + w + f) (on (pk2 (xi (code i) y) u ⬝ a ⬝ nn b) r) (on (C ⬝ ans i y (nn v)) r') := by
  obtain ⟨G, r₁, h1⟩ := read_top h (code i) a b u r
  cases i with
  | false => obtain ⟨r', h2⟩ := ret0 y C G r₁; exact ⟨_, r', (h1.trans h2).cast (by show 58 + w + f + 21 = 79 + w + f; omega)⟩
  | true => obtain ⟨r', h2⟩ := ret1 y C G r₁; exact ⟨_, r', (h1.trans h2).cast (by show 58 + w + f + 29 = 87 + w + f; omega)⟩

/-! ## A decision by the top letter -/

/-- The program that tells the two answers apart. -/
def dec (X0 X1 : Term) : Term := S ⬝ (T3 ⬝ X1) ⬝ J X0
theorem dec1 (X0 X1 y n : Term) (r : List Term) : ∃ r', Hd 11 (on (dec X0 X1 ⬝ a1 y n) r) (on (X1 ⬝ a1 y n) r') := by
  have h : ∃ l, Hd 11 (dec X0 X1 ⬝ a1 y n) (on (X1 ⬝ a1 y n) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- On the other answer the number `y` is run once more. -/
theorem dec0_in (X0 X1 y u : Term) (r : List Term) : ∃ r', Hd 15 (on (dec X0 X1 ⬝ a0 y (nn u)) r) (on (y ⬝ (nn u ⬝ (J X0 ⬝ a0 y (nn u)))) r') := by
  have h : ∃ l, Hd 15 (dec X0 X1 ⬝ a0 y (nn u)) (on (y ⬝ (nn u ⬝ (J X0 ⬝ a0 y (nn u)))) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem dec0_out (X0 y u v : Term) (r : List Term) : ∃ r', Hd 12 (on (nn u ⬝ (J X0 ⬝ a0 y (nn u)) ⬝ nn v) r) (on (X0 ⬝ nn v ⬝ (a0 y (nn u) ⬝ nn v)) r') := by
  have h : ∃ l, Hd 12 (nn u ⬝ (J X0 ⬝ a0 y (nn u)) ⬝ nn v) (on (X0 ⬝ nn v ⬝ (a0 y (nn u) ⬝ nn v)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- `X1` is called on the answer, which holds `y`. -/
theorem decide1 {e X0 X1 y : Term} {w f : Nat} (h : Nu (ba e (dec X0 X1)) w f y) (a b u : Term) (r : List Term) : ∃ v r',
    Hd (98 + w + f) (on (pk2 (xi c1 y) u ⬝ a ⬝ nn b) r) (on (X1 ⬝ a1 y (nn v)) r') := by
  obtain ⟨v, r₁, h1⟩ := answer h true a b u r
  obtain ⟨r', h2⟩ := dec1 X0 X1 y (nn v) r₁
  exact ⟨v, r', (h1.trans h2).cast (by show 87 + w + f + 11 = 98 + w + f; omega)⟩
/-- `X0` is called on a visitor of the base, with the answer behind it. -/
theorem decide0 {e X0 X1 y : Term} {w f : Nat} (h : Nu (ba e (dec X0 X1)) w f y) (a b u : Term) (r : List Term) : ∃ v v' r',
    Hd (116 + 2 * (w + f)) (on (pk2 (xi c0 y) u ⬝ a ⬝ nn b) r) (on (X0 ⬝ nn v' ⬝ (a0 y (nn v) ⬝ nn v')) r') := by
  obtain ⟨v, r₁, h1⟩ := answer h false a b u r
  obtain ⟨r₂, h2⟩ := dec0_in X0 X1 y v r₁
  obtain ⟨G, r₃, hG, h3⟩ := h _ r₂
  obtain ⟨r₄, h4⟩ := base_rule e (dec X0 X1) G r₃
  obtain ⟨q, r₅, h5⟩ := hG (J (dec X0 X1) ⬝ G) _ r₄
  obtain ⟨r', h6⟩ := dec0_out X0 y v (J (dec X0 X1) ⬝ G) (q :: r₅)
  exact ⟨v, _, r', (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by show 79 + w + f + 15 + w + 10 + f + 12 = _; omega)⟩

/-- A word over the two letters, the top letter first. -/
def wd (b : Term) : List Bool → Term
  | [] => b
  | i :: ws => xi (code i) (wd b ws)
theorem nu_wd (b : Term) : ∀ ws : List Bool, Nu b (23 * ws.length) (6 * ws.length) (wd b ws)
  | [] => .zero b
  | i :: ws => nu_xi (nu_wd b ws) (code i)
/-- **LAUNCH on a word.** -/
theorem launch_wd (e C : Term) (ws : List Bool) (r : List Term) : ∃ u r',
    Hd (48 + 29 * ws.length) (on (F2 ⬝ wd (ba e C) ws) r) (on (C ⬝ pk2 (wd (ba e C) ws) u) r') := by
  obtain ⟨_, r', _, h⟩ := launch (nu_wd (ba e C) ws) r
  exact ⟨_, _ :: r', h.cast (by omega)⟩
/-- **The top letter decides**, whatever is below it. -/
theorem decides (e X0 X1 : Term) (i : Bool) (ws : List Bool) (a b u : Term) (r : List Term) : ∃ x r',
    Hd (if i then 98 + 29 * ws.length else 116 + 58 * ws.length) (on (pk2 (wd (ba e (dec X0 X1)) (i :: ws)) u ⬝ a ⬝ nn b) r) (on ((if i then X1 else X0) ⬝ x) r') := by
  cases i with
  | false =>
    obtain ⟨_, _, r', h⟩ := decide0 (nu_wd (ba e (dec X0 X1)) ws) a b u r
    exact ⟨_, _ :: r', h.cast (by show _ = 116 + 58 * ws.length; omega)⟩
  | true =>
    obtain ⟨_, r', h⟩ := decide1 (nu_wd (ba e (dec X0 X1)) ws) a b u r
    exact ⟨_, r', h.cast (by show _ = 98 + 29 * ws.length; omega)⟩
/-- The read of the top letter `i` over the letters `ws`; the program calls `K` or a program that never stops. -/
def Top (i : Bool) (ws : List Bool) : Term := pk2 (wd (ba S (dec EvenOdd.lp K)) (i :: ws)) S ⬝ S ⬝ nn S
/-- **The run stops iff the top letter is the marked one**, `K` inert. -/
theorem top_stops (i : Bool) (ws : List Bool) : Race.Stops (Top i ws) ↔ i = true := by
  obtain ⟨x, r', h⟩ := decides S EvenOdd.lp K i ws S S S []
  cases i with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨_, _, h, .inl (ReturnBase.hdK_eq r' _)⟩⟩
  | false => exact ⟨fun hs => absurd hs (Race.Endless.of_hd h (EvenOdd.lp_endless x r')).not_stops, fun h => nomatch h⟩
theorem wd_SK {b : Term} (hb : Race.SK b) : ∀ ws : List Bool, Race.SK (wd b ws)
  | [] => hb
  | i :: ws => by
    have h := wd_SK hb ws
    have hc : Race.SK (code i) := by cases i <;> repeat constructor
    show Race.SK (xi (code i) (wd b ws))
    repeat first | exact h | exact hc | constructor
theorem top_SK (i : Bool) (ws : List Bool) : Race.SK (Top i ws) := by
  have h : Race.SK (wd (ba S (dec EvenOdd.lp K)) (i :: ws)) := wd_SK (by repeat constructor) _
  unfold Top
  repeat first | exact h | constructor

/-! ## Given words with a true rest -/

def lq (c y : Term) : Term := S ⬝ c ⬝ (T3 ⬝ (S ⬝ y))
/-- The letter.  No program is given that puts it on an unknown `y`. -/
def pi (c y : Term) : Term := S ⬝ (S ⬝ y) ⬝ (S ⬝ S ⬝ lq c y)
theorem pi_rule (c y A : Term) : Hd 2 (pi c y ⬝ A) (y ⬝ (S ⬝ S ⬝ lq c y ⬝ A) ⬝ (A ⬝ (S ⬝ S ⬝ lq c y ⬝ A))) := .of_runH rfl
theorem pi_falls (c y A : Term) : Falls 2 (S ⬝ S ⬝ lq c y ⬝ A) A := fun u w r =>
  have h : Hd 2 (S ⬝ S ⬝ lq c y ⬝ A ⬝ nn u) (A ⬝ nn u ⬝ (lq c y ⬝ A ⬝ nn u)) := .of_runH rfl
  ⟨_, w :: r, h.apps (w :: r)⟩
theorem nu_pi {b y : Term} {w f : Nat} (h : Nu b w f y) (c : Term) : Nu b (w + 2) (f + 2) (pi c y) := fun A r =>
  let ⟨G, r', hG, h2⟩ := h (S ⬝ S ⬝ lq c y ⬝ A) ((A ⬝ (S ⬝ S ⬝ lq c y ⬝ A)) :: r)
  ⟨G, r', hG.trans (pi_falls c y A), (((pi_rule c y A).apps r).trans h2).cast (Nat.add_comm _ _)⟩
/-- The rest that the code gets. -/
def er (y b : Term) : Term := T3 ⬝ (S ⬝ y) ⬝ nn b
/-- **The rest gives `y` any visitor.** -/
theorem rest_free (y b v : Term) (r : List Term) : ∃ r', Hd 7 (on (er y b ⬝ v) r) (on (y ⬝ v) r') := by
  have h : ∃ l, Hd 7 (er y b ⬝ v) (on (y ⬝ v) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem pi_call (c y b u : Term) (r : List Term) : ∃ r', Hd 7 (on (S ⬝ S ⬝ lq c y ⬝ nn b ⬝ nn u) r) (on (c ⬝ nn b ⬝ er y b) r') := by
  have h : ∃ l, Hd 7 (S ⬝ S ⬝ lq c y ⬝ nn b ⬝ nn u) (on (c ⬝ nn b ⬝ er y b) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- A visitor `S S b` calls the code of the top letter, with the rest. -/
theorem pi_read {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (c b : Term) (r : List Term) : ∃ r',
    Hd (19 + w + f) (on (pi c y ⬝ nn b) r) (on (c ⬝ nn b ⬝ er y b) r') := by
  obtain ⟨G, r₁, hG, h1⟩ := h (S ⬝ S ⬝ lq c y ⬝ nn b) ((nn b ⬝ (S ⬝ S ⬝ lq c y ⬝ nn b)) :: r)
  obtain ⟨r₂, h2⟩ := base_rule e C G r₁
  obtain ⟨q, r₃, h3⟩ := hG (J C ⬝ G) _ r₂
  obtain ⟨r', h4⟩ := pi_call c y b (J C ⬝ G) (q :: r₃)
  exact ⟨r', (((((pi_rule c y (nn b)).apps r).trans h1).trans h2).trans h3 |>.trans h4).cast (by omega)⟩
/-- The code that goes on to the next letter. -/
def skip : Term := S ⬝ U (S ⬝ S) (S ⬝ S)
theorem skip_size : TransferLoop.sz skip = 7 ∧ PureS skip := ⟨rfl, by repeat constructor⟩
theorem skip_rule (y b : Term) (r : List Term) : ∃ r', Hd 12 (on (skip ⬝ nn b ⬝ er y b) r) (on (y ⬝ nn (er y b)) r') := by
  have h : ∃ l, Hd 12 (skip ⬝ nn b ⬝ er y b) (on (y ⬝ nn (er y b)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem nu_skips {b y : Term} {w f : Nat} (h : Nu b w f y) : ∀ k, Nu b (w + 2 * k) (f + 2 * k) (word (pi skip) y k)
  | 0 => h
  | k + 1 => nu_pi (nu_skips h k) skip
/-- **`k` letters `skip` on top: the code `c` below them is called**, for every `k`, with the rest `y`. -/
theorem skips {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (c : Term) : ∀ (k : Nat) (b : Term) (r : List Term), ∃ b' r',
    Hd (19 + (w + f) + k * (31 + (w + f)) + 2 * (k * (k + 1))) (on (word (pi skip) (pi c y) k ⬝ nn b) r) (on (c ⬝ nn b' ⬝ er y b') r')
  | 0, b, r => let ⟨r', h1⟩ := pi_read h c b r; ⟨b, r', h1.cast (by omega)⟩
  | k + 1, b, r => by
    obtain ⟨r₁, h1⟩ := pi_read (nu_skips (nu_pi h c) k) skip b r
    obtain ⟨r₂, h2⟩ := skip_rule (word (pi skip) (pi c y) k) b r₁
    obtain ⟨b', r', h3⟩ := skips h c k _ r₂
    refine ⟨b', r', ((h1.trans h2).trans h3).cast ?_⟩
    have e1 : (k + 1) * (31 + (w + f)) = k * (31 + (w + f)) + (31 + (w + f)) := Nat.succ_mul _ _
    have e2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [e1, e2]; omega

end Launch
