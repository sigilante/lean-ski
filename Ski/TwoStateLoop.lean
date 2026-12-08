import Ski.ReusedLoop
import Ski.TableStrength
open Term HnfS

/-!
# The loop with one written program and two states (UNIV-P4-FEEDBACK §165)

Notes: `notes/UNIV-P4-FEEDBACK.md` §165; `notes/checks/univ/fb209_twostates.py`.  The machine and the two rules of its program are a reviewer's; the rest is new here.

`ReusedLoop` has one state.  Here the rounds alternate between two, with one written program `prog`, 124 leaves with the round programs of both states in it, in front of the second store.

* **The state is a place in the text.**  On the visitor `zv q` of `F1` the program gives `q` an argument that begins with its own round program `q0 p1`, and `q` calls it, on a term that holds `q` (`state0`, `Sh.go`); on the visitor `cv (wk P q)` of `ck P` it calls the program `P` in the visitor (`state1`).  The round of state 0 ends with the launcher `ck p1`, the round of state 1 with `F1`.  No program contains itself.
* **The rounds for any launcher** (`Thru`, `pop0`, `pop1`, `empty0`, `empty1`).  A round takes a letter off, puts the pair together and calls its launcher `L` on it.  `Thru L` is all that is asked of `L` for this: what the round leaves, and the reader in it, must give the visitors `cv w` on to the old pair.  It holds for `ck P`, any `P`, and for `F1`.  What `L` sends must then be a visitor on which `prog` acts as above.
* **Both visitors pass what the rounds of both states leave**, since both are of the form `cv w` (`Sh`).
* **The state after `i` rounds** (`after_rounds`).  From `m + i` letters on the first store the program is called with the visitor of the state `i mod 2`; the first side has `m` letters, and the second side is the same term.  This is the call number `i + 1` (`called`), the visitors of the two states are different terms (`vis_ne`), and on the base of this loop the count `m` is determined by the pair (`ReusedLoop.pair_unique`).
* **The machine** (`loop`).  From `m` letters on the first store and `k + 1` on the second the run comes to the program `CD` in the base of the second, any term, on a packet with a stack of `k` letters, for all `m` and `k`.
* **The calls** (`calls`, `calls0`, `calls1`, `calls_all`), each with the label in the place of the program counted.  `prog` is called `m + 2` times; the round program of state 0 in `(m + 2) / 2` rounds and once more at the end; that of state 1 in `(m + 1) / 2` rounds.  With the atom `I` for `CD` there are no more calls.  The last of the `m + 1` rounds finds the first store empty.  The three counts are of the same run: with any exit the run without labels has the same number of steps (`exit_all`, for `e = e' = S`).
* **Who hands the store over.**  Not `prog`, which only lets the visit go on: `cy`, 43 leaves, in the base of the first store, and the `S F2` in it, which takes one letter off the second store and launches the rest.  `F1`, 17 leaves, starts the run, and every letter holds a copy of it, which makes it readable; no letter holds `prog`, a round program or a state.
* **In reach, unchanged.**  During the rounds the second side is the same term, and every visitor `cv w` sent to the pair comes to it, so to `prog` with `D (cv w)` next, not to `D` itself.  At the end one letter is taken off.

**What this is not.**
* **The states have no effect on the outcome.**  `loop` holds in the same words for the one-state program of `ReusedLoop` (`one_state`); both round programs do the same work, so this is a loop written out twice.  Only `after_rounds`, `called`, `calls0` and `calls1` see the states.
* **The end is not told the state.**  `cy` in the base of the first store and `S F2` in it are the same texts in both states, and `CD` gets the same kind of packet for every `m`.  No program is known here that reads the state off there.
* **The number handed over does not depend on `m`**: `CD` gets the second store less one letter.  (The packet as a term differs, in tests.)  Nothing is computed from the number.
* **The second store is never written** during the rounds, and no letter goes from one store to the other.
* **One pass.**  That `CD` can start another is not shown.
* The state only alternates; the first store holds letters of one kind, so there is no table of symbols and states.
* An empty second store is not covered here (`ReusedLoop.bare_loop` is for one state).
* The numbers of steps are not given.  Nothing is said about universality.
-/

namespace TwoStateLoop
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd er
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk lk launchk readk at_letter Ms)
open LastingPair (cv wk ck Qr Pair rebuild ck_launch pre_launch first_all second_a hl_second)
open EndOfPass (ce enter at_base back_a)
open ReusedLoop (zv qf cy deliver again mus_size mus_pure)
open TableStrength (run_erD er_on)

/-! ## The programs -/

/-- The program in front of the second store, with any program `Q` for state 0. -/
def cq (Q : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ cv Q))
/-- The round program of state 0, with the program `p` for state 1 in it. -/
def q0 (p : Term) : Term := lk (Qr p)
/-- The round program of state 1. -/
def p1 : Term := U LastingPair.pre (lk qf)
/-- **The one written program.** -/
def prog : Term := cq (q0 p1)
theorem prog_closed : PureS prog ∧ TransferLoop.sz prog = 124 := ⟨by repeat constructor, rfl⟩
/-- What the visitor holds, and the visitor, in state `s`. -/
def vw (p : Term) : Bool → Term → Term
  | false, q => S ⬝ q
  | true, q => wk p q
def vis (p : Term) (s : Bool) (q : Term) : Term := cv (vw p s q)

/-- **State 0**: `q` comes to the head with an argument that begins with the program's own `Q`.  A pair of the loop then calls it (`Sh.go`), on a term that holds `q`. -/
theorem state0 (Q q t : Term) (r : List Term) : ∃ b r', Hd 16 (on (cq Q ⬝ zv q ⬝ t) r) (on (q ⬝ (Q ⬝ (S ⬝ q ⬝ b))) r') := by
  have h : ∃ b l, Hd 16 (cq Q ⬝ zv q ⬝ t) (on (q ⬝ (Q ⬝ (S ⬝ q ⬝ b))) l) := ⟨_, [_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun b h => h.elim fun _ h => ⟨b, _, over h r⟩
/-- **State 1**: the program calls the program `P` in the visitor. -/
theorem state1 (Q P q t : Term) (r : List Term) : ∃ b r', Hd 24 (on (cq Q ⬝ cv (wk P q) ⬝ t) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ b) r') := by
  have h : ∃ b l, Hd 24 (cq Q ⬝ cv (wk P q) ⬝ t) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ b) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun b h => h.elim fun _ h => ⟨b, _, over h r⟩
set_option maxRecDepth 8000 in
/-- The program on the visitor of the end: `Q` is called once more, and if it is `lk Z`, for any `Z`, the visit `t` to the second store goes on. -/
theorem leave (Q R t : Term) (r : List Term) : ∃ a l, Hd 53 (on (cq Q ⬝ cv (wk (S ⬝ F2) R) ⬝ t) r) (on (Q ⬝ a) l) ∧ ∀ Z, ∃ r', Hd 82 (on (lk Z ⬝ a) l) (on t r') := by
  have h : ∃ a l, Hd 53 (cq Q ⬝ cv (wk (S ⬝ F2) R) ⬝ t) (on (Q ⬝ a) l) ∧ ∀ Z, ∃ l', Hd 82 (on (lk Z ⬝ a) l) (on t l') :=
    ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl, fun _ => ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩⟩
  obtain ⟨a, l, h1, h2⟩ := h
  refine ⟨a, l ++ r, over h1 r, fun Z => ?_⟩
  obtain ⟨l', h3⟩ := h2 Z
  have h4 := over h3 r
  rw [show on (on (lk Z ⬝ a) l) r = on (lk Z ⬝ a) (l ++ r) from List.foldl_append.symm] at h4
  exact ⟨l' ++ r, h4⟩

/-! ## The pairs of the loop, for any launcher in the rounds -/

/-- A pair that also calls whatever it is given. -/
structure Sh (y Z q : Term) : Prop where
  pair : Pair y Z q
  go : ∀ X r, ∃ n a r', Hd n (on (q ⬝ X) r) (on (X ⬝ a) r')
theorem Sh.hl (Y Z : Term) : Sh Y Z (hl Y Z) := ⟨Pair.hl Y Z, fun X r => by
  have h : ∃ a l, Hd 5 (FirstReader.hl Y Z ⬝ X) (on (X ⬝ a) l) := ⟨_, [_, _], .of_runH rfl⟩
  exact h.elim fun a h => h.elim fun _ h => ⟨_, a, _, over h r⟩⟩
/-- What a pop leaves if the launcher `L` is in its reader and the pair was held by `h`. -/
def sh (L h y u : Term) : Term := T3 ⬝ h ⬝ (S ⬝ re y (vk (S ⬝ (S ⬝ L)) h) u)
/-- **What a launcher must do to stand in a round**: what the round leaves, and its reader alone, must give the visitors `cv w` on to `h`. -/
structure Thru (L : Term) : Prop where
  shell : ∀ h y u w r, ∃ n r', Hd n (on (sh L h y u ⬝ cv w) r) (on (h ⬝ cv w) r')
  reader : ∀ h u w r, ∃ n r', Hd n (on (vk (S ⬝ (S ⬝ L)) h ⬝ nn u ⬝ cv w) r) (on (h ⬝ cv w) r')
theorem thru_ck (P : Term) : Thru (ck P) := ⟨fun h y u w r => ⟨_, second_a h y P u w r⟩, fun h u w r => ⟨_, back_a P h u w r⟩⟩
set_option maxRecDepth 8000 in
theorem thru_F1 : Thru F1 := ⟨fun h y u w r => by
  have h : ∃ l, Hd 77 (sh F1 h y u ⬝ cv w) (on (h ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, _, over h r⟩, fun h u w r => ⟨_, again h u w r⟩⟩
theorem Sh.sh {L h Z Y : Term} (hL : Thru L) (hh : Pair Y Z h) (y u : Term) : Sh y Z (sh L h y u) :=
  ⟨⟨fun hV r => ⟨_, first_all hV h y _ r⟩, fun w r =>
    let ⟨_, r₁, h1⟩ := hL.shell h y u w r; let ⟨_, r₂, h2⟩ := hh.second w r₁; ⟨_, r₂, h1.trans h2⟩⟩, fun X r => by
    have h : ∃ a l, Hd 10 (TwoStateLoop.sh L h y u ⬝ X) (on (X ⬝ a) l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
    exact h.elim fun a h => h.elim fun _ h => ⟨_, a, _, over h r⟩⟩
/-- The two terms that hold a pair during a round are pairs. -/
theorem held0 {y Z q : Term} (h : Pair y Z q) (b : Term) : Pair y Z (S ⬝ q ⬝ b) := by
  have h1 : ∀ V, Hd 1 (S ⬝ q ⬝ b ⬝ V) (q ⬝ V ⬝ (b ⬝ V)) := fun _ => .of_runH rfl
  exact ⟨fun {κ V} hV r => let ⟨_, r₁, h2⟩ := h.first hV ((b ⬝ V) :: r); ⟨_, r₁, ((h1 V).apps r).trans h2⟩,
    fun w r => let ⟨_, r₁, h2⟩ := h.second w ((b ⬝ cv w) :: r); ⟨_, r₁, ((h1 _).apps r).trans h2⟩⟩
theorem pre_second (q w : Term) (r : List Term) : ∃ r', Hd 13 (on (LastingPair.pre ⬝ (S ⬝ S ⬝ q) ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  have h : ∃ l, Hd 13 (LastingPair.pre ⬝ (S ⬝ S ⬝ q) ⬝ cv w) (on (q ⬝ cv w) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- A letter comes off, whatever launcher `L` is in the round; `h` holds the pair. -/
theorem taken {e C y : Term} {w f : Nat} (hy : Ln (ba e C) w f y) (L h : Term) (r : List Term) : ∃ n u r',
    Hd n (on (mu y ⬝ vk (S ⬝ (S ⬝ L)) h) r) (on (L ⬝ sh L h y u) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter hy (vk (S ⬝ (S ⬝ L)) h) r
  obtain ⟨r₂, h2⟩ := readk (S ⬝ (S ⬝ L)) h y u r₁
  obtain ⟨r₃, h3⟩ := rebuild L (T3 ⬝ h) (S ⬝ re y (vk (S ⬝ (S ⬝ L)) h) u) r₂
  exact ⟨_, u, r₃, (h1.trans h2).trans h3⟩
/-- **The round of state 0**, with any launcher `L`: from what holds the pair of `mu y` and `Z` to `L` on a pair of `y` and `Z`. -/
theorem pop0 {L e C y Z q : Term} {w f : Nat} (hL : Thru L) (hy : Ln (ba e C) w f y) (h : Pair (mu y) Z q) (b : Term) (r : List Term) : ∃ n N r', Sh y Z N ∧
    Hd n (on (lk (S ⬝ (S ⬝ L)) ⬝ (S ⬝ q ⬝ b)) r) (on (L ⬝ N) r') := by
  obtain ⟨r₁, h1⟩ := launchk (S ⬝ (S ⬝ L)) (S ⬝ q ⬝ b) r
  obtain ⟨_, r₂, h2⟩ := (held0 h b).first (pk_vb _ : Pk 4 (vk (S ⬝ (S ⬝ L)) (S ⬝ q ⬝ b))) r₁
  obtain ⟨_, u, r₃, h3⟩ := taken hy L (S ⬝ q ⬝ b) r₂
  exact ⟨_, _, r₃, .sh hL (held0 h b) y u, (h1.trans h2).trans h3⟩
/-- What holds the pair in state 1 gives the visitors `cv w` on, and that is all that is needed of it. -/
theorem sh1 {L Z Y q : Term} (hL : Thru L) (h : Pair Y Z q) (y u : Term) : Sh y Z (sh L (LastingPair.pre ⬝ (S ⬝ S ⬝ q)) y u) :=
  ⟨⟨fun hV r => ⟨_, first_all hV _ y _ r⟩, fun w r =>
    let ⟨_, r₁, h1⟩ := hL.shell (LastingPair.pre ⬝ (S ⬝ S ⬝ q)) y u w r; let ⟨r₂, h2⟩ := pre_second q w r₁; let ⟨_, r₃, h3⟩ := h.second w r₂; ⟨_, r₃, (h1.trans h2).trans h3⟩⟩, fun X r => by
    have h : ∃ a l, Hd 10 (sh L (LastingPair.pre ⬝ (S ⬝ S ⬝ q)) y u ⬝ X) (on (X ⬝ a) l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
    exact h.elim fun a h => h.elim fun _ h => ⟨_, a, _, over h r⟩⟩
/-- **The round of state 1**, with any launcher `L`. -/
theorem pop1 {L e C y Z q : Term} {w f : Nat} (hL : Thru L) (hy : Ln (ba e C) w f y) (h : Pair (mu y) Z q) (r : List Term) : ∃ n N r', Sh y Z N ∧
    Hd n (on (U LastingPair.pre (lk (S ⬝ (S ⬝ L))) ⬝ (S ⬝ S ⬝ q)) r) (on (L ⬝ N) r') := by
  obtain ⟨r₁, h1⟩ := pre_launch (S ⬝ (S ⬝ L)) q r
  obtain ⟨_, r₂, h2⟩ := h.first (pk_vb _ : Pk 4 (vk (S ⬝ (S ⬝ L)) (LastingPair.pre ⬝ (S ⬝ S ⬝ q)))) r₁
  obtain ⟨_, u, r₃, h3⟩ := taken hy L (LastingPair.pre ⬝ (S ⬝ S ⬝ q)) r₂
  exact ⟨_, _, r₃, sh1 hL h y u, (h1.trans h2).trans h3⟩
/-- **The first store is empty in state 0**: its base program `ce E` sends a visitor that holds `E` to the second side. -/
theorem empty0 {L e E Z q : Term} (hL : Thru L) (h : Pair (ba e (ce E)) Z q) (b : Term) (r : List Term) : ∃ n R r',
    Hd n (on (lk (S ⬝ (S ⬝ L)) ⬝ (S ⬝ q ⬝ b)) r) (on (Z ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := launchk (S ⬝ (S ⬝ L)) (S ⬝ q ⬝ b) r
  obtain ⟨_, r₂, h2⟩ := (held0 h b).first (pk_vb _ : Pk 4 (vk (S ⬝ (S ⬝ L)) (S ⬝ q ⬝ b))) r₁
  obtain ⟨r₃, h3⟩ := base_rule e (ce E) (vk (S ⬝ (S ⬝ L)) (S ⬝ q ⬝ b)) r₂
  obtain ⟨r₄, h4⟩ := at_base _ _ (ce E) _ _ r₃
  obtain ⟨r₅, h5⟩ := enter E _ _ r₄
  obtain ⟨_, r₆, h6⟩ := hL.reader _ _ _ r₅
  obtain ⟨_, r₇, h7⟩ := (held0 h b).second _ r₆
  exact ⟨_, _, r₇, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
/-- **The same in state 1.** -/
theorem empty1 {L e E Z q : Term} (hL : Thru L) (h : Pair (ba e (ce E)) Z q) (r : List Term) : ∃ n R r',
    Hd n (on (U LastingPair.pre (lk (S ⬝ (S ⬝ L))) ⬝ (S ⬝ S ⬝ q)) r) (on (Z ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := pre_launch (S ⬝ (S ⬝ L)) q r
  obtain ⟨_, r₂, h2⟩ := h.first (pk_vb _ : Pk 4 (vk (S ⬝ (S ⬝ L)) (LastingPair.pre ⬝ (S ⬝ S ⬝ q)))) r₁
  obtain ⟨r₃, h3⟩ := base_rule e (ce E) (vk (S ⬝ (S ⬝ L)) (LastingPair.pre ⬝ (S ⬝ S ⬝ q))) r₂
  obtain ⟨r₄, h4⟩ := at_base _ _ (ce E) _ _ r₃
  obtain ⟨r₅, h5⟩ := enter E _ _ r₄
  obtain ⟨_, r₆, h6⟩ := hL.reader _ _ _ r₅
  obtain ⟨r₇, h7⟩ := pre_second q _ r₆
  obtain ⟨_, r₈, h8⟩ := h.second _ r₇
  exact ⟨_, _, r₈, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8⟩

/-! ## Labels in the places of the programs -/

theorem run_trans {X : Term} {i j n m : Nat} {t v w : Term} (h : Run X i n t v) (h' : Run X j m v w) : Run X (i + j) (n + m) t w := by
  induction h with
  | hd h => rw [Nat.zero_add]; exact StackTable.pre h h'
  | call h hk _ ih => have := Run.call h hk (ih h'); rwa [← Nat.add_assoc, Nat.add_right_comm] at this
/-- `Lab X c' c i`: in the place of the program `c` stands `c` itself, and nothing is counted, or the label, and it stands for `c`. -/
def Lab (X c' c : Term) (i : Nat) : Prop := (c' = c ∧ i = 0) ∨ (c' = K ∧ X = c ∧ i = 1)
theorem Lab.call {X c' c : Term} {i : Nat} (h : Lab X c' c i) (a : Term) (r : List Term) : Run X i 0 (on (c' ⬝ a) r) (on (c ⬝ a) r) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .hd (.refl _)
  · have h : Run X 0 0 (unl X (on (K ⬝ a) r)) (on (X ⬝ a) r) := by rw [unl_on]; exact .hd (.refl _)
    exact .call (.refl _) (ReturnBase.hdK_eq r _) h

section
-- the three programs with their labels: `c` in front of the second store, `q'` in it, and `p` in `q'`
variable {X c q' p : Term} {ic iq ip : Nat}

/-- One call of the program in front, and one of the program of the state. -/
def cnt (ic iq ip : Nat) : Bool → Nat
  | false => ic + iq
  | true => ic + ip
/-- **One round in state `s`**: a letter comes off the first store, and the second side `Z` gets the visitor of the other state. -/
theorem round {e C y Z q : Term} {w f : Nat} (hc : Lab X c (cq q') ic) (hq : Lab X q' (q0 p) iq) (hp : Lab X p p1 ip) (hy : Ln (ba e C) w f y) (h : Sh (mu y) Z q) (s : Bool) (t : Term) (r : List Term) :
    ∃ n N r', Sh y Z N ∧ Run X (cnt ic iq ip s) n (on (c ⬝ vis p s q ⬝ t) r) (on (Z ⬝ vis p (!s) N) r') := by
  have h0 := hc.call (vis p s q) (t :: r)
  cases s with
  | false =>
    obtain ⟨b, r₁, h1⟩ := state0 q' q t r
    obtain ⟨_, a, r₂, h2⟩ := h.go (q' ⬝ (S ⬝ q ⬝ b)) r₁
    have h3 := hq.call (S ⬝ q ⬝ b) (a :: r₂)
    obtain ⟨_, N, r₃, hN, h4⟩ := pop0 (thru_ck p) hy h.pair b (a :: r₂)
    obtain ⟨r₄, h5⟩ := ck_launch p N r₃
    obtain ⟨_, r₅, h6⟩ := hN.pair.second (wk p N) r₄
    exact ⟨_, N, r₅, hN, run_trans h0 (StackTable.pre (h1.trans h2) (h3.snoc ((h4.trans h5).trans h6)))⟩
  | true =>
    obtain ⟨b, r₁, h1⟩ := state1 q' p q t r
    have h3 := hp.call (S ⬝ S ⬝ q) (b :: r₁)
    obtain ⟨_, N, r₃, hN, h4⟩ := pop1 thru_F1 hy h.pair (b :: r₁)
    obtain ⟨r₄, h5⟩ := ReusedLoop.start N r₃
    obtain ⟨_, r₅, h6⟩ := hN.pair.second (S ⬝ N) r₄
    exact ⟨_, N, r₅, hN, run_trans h0 (StackTable.pre h1 (h3.snoc ((h4.trans h5).trans h6)))⟩
/-- **The round that finds the first store empty.** -/
theorem empty {e E Z q : Term} (hc : Lab X c (cq q') ic) (hq : Lab X q' (q0 p) iq) (hp : Lab X p p1 ip) (h : Sh (ba e (ce E)) Z q) (s : Bool) (t : Term) (r : List Term) :
    ∃ n R r', Run X (cnt ic iq ip s) n (on (c ⬝ vis p s q ⬝ t) r) (on (Z ⬝ cv (wk E R)) r') := by
  have h0 := hc.call (vis p s q) (t :: r)
  cases s with
  | false =>
    obtain ⟨b, r₁, h1⟩ := state0 q' q t r
    obtain ⟨_, a, r₂, h2⟩ := h.go (q' ⬝ (S ⬝ q ⬝ b)) r₁
    have h3 := hq.call (S ⬝ q ⬝ b) (a :: r₂)
    obtain ⟨_, R, r₃, h4⟩ := empty0 (thru_ck p) h.pair b (a :: r₂)
    exact ⟨_, R, r₃, run_trans h0 (StackTable.pre (h1.trans h2) (h3.snoc h4))⟩
  | true =>
    obtain ⟨b, r₁, h1⟩ := state1 q' p q t r
    have h3 := hp.call (S ⬝ S ⬝ q) (b :: r₁)
    obtain ⟨_, R, r₃, h4⟩ := empty1 thru_F1 h.pair (b :: r₁)
    exact ⟨_, R, r₃, run_trans h0 (StackTable.pre h1 (h3.snoc h4))⟩

/-- The second side: the program `c` in front of any store `D`. -/
theorem front (c D V : Term) (r : List Term) : Hd 1 (on (S ⬝ c ⬝ D ⬝ V) r) (on (c ⬝ V ⬝ (D ⬝ V)) r) := (Hd.of_runH rfl : Hd 1 (S ⬝ c ⬝ D ⬝ V) (c ⬝ V ⬝ (D ⬝ V))).apps r
/-- The state after `i` rounds, and the calls in them. -/
def nth (s : Bool) : Nat → Bool
  | 0 => s
  | i + 1 => nth (!s) i
def tot (ic iq ip : Nat) : Bool → Nat → Nat
  | _, 0 => 0
  | s, i + 1 => cnt ic iq ip s + tot ic iq ip (!s) i
/-- **`i` rounds**, with any store `D` and any program in the base of the first.  The second argument is the visit to `D`, literally. -/
theorem rounds (e C D : Term) (hc : Lab X c (cq q') ic) (hq : Lab X q' (q0 p) iq) (hp : Lab X p p1 ip) (m : Nat) : ∀ (i : Nat) (s : Bool) {q : Term}, Sh (mus (ba e C) (m + i)) (S ⬝ c ⬝ D) q → ∀ r, ∃ n N r',
    Sh (mus (ba e C) m) (S ⬝ c ⬝ D) N ∧ Run X (tot ic iq ip s i) n (on (c ⬝ vis p s q ⬝ (D ⬝ vis p s q)) r) (on (c ⬝ vis p (nth s i) N ⬝ (D ⬝ vis p (nth s i) N)) r')
  | 0, s, q, h, r => ⟨_, q, r, h, .hd (.refl _)⟩
  | i + 1, s, q, h, r => by
    obtain ⟨_, N, r₁, hN, h1⟩ := round hc hq hp (nu_mus (ba e C) (m + i)).ln h s _ r
    obtain ⟨_, N', r₂, hN', h2⟩ := rounds e C D hc hq hp m i (!s) hN r₁
    exact ⟨_, N', r₂, hN', run_trans (h1.snoc (front c D _ r₁)) h2⟩
/-- **The end**, in either state: the base program of the second store gets the rest of that store in a packet.  The program in front and the one of state 0 are called once more. -/
theorem finish (e e' CD : Term) (k : Nat) (hc : Lab X c (cq q') ic) (hq : Lab X q' (q0 p) iq) (hp : Lab X p p1 ip) {q : Term} (h : Sh (ba e cy) (S ⬝ c ⬝ mus (ba e' CD) (k + 1)) q) (s : Bool) (t : Term) (r : List Term) :
    ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Run X (cnt ic iq ip s + (ic + iq)) n (on (c ⬝ vis p s q ⬝ t) r) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨_, R, r₁, h1⟩ := empty hc hq hp h s t r
  have h2 := hc.call (cv (wk (S ⬝ F2) R)) ((mus (ba e' CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) :: r₁)
  obtain ⟨a, l, h3, h4⟩ := leave q' R (mus (ba e' CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) r₁
  have h5 := hq.call a l
  obtain ⟨r₂, h6⟩ := h4 (Qr p)
  obtain ⟨N, w, f, a', o, u, r₃, hN, h7⟩ := deliver e' CD R k r₂
  exact ⟨_, N, w, f, a', o, u, r₃, hN, run_trans (h1.snoc (front c _ _ r₁)) (run_trans h2 (StackTable.pre h3 (h5.snoc (h6.trans h7))))⟩

/-- The start, with `c` in front of the second store: `m` letters on the first, `k + 1` on the second. -/
def Start (c e C e' CD : Term) (m k : Nat) : Term := F1 ⬝ hl (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1))
theorem first_call (c p e C e' CD : Term) (m k : Nat) : ∃ r, Hd 27 (Start c e C e' CD m k)
    (on (c ⬝ vis p false (hl (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1))) ⬝ (mus (ba e' CD) (k + 1) ⬝ vis p false (hl (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1))))) r) := by
  obtain ⟨r₁, h1⟩ := ReusedLoop.start (hl (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1))) []
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1)) (S ⬝ hl (mus (ba e C) m) (S ⬝ c ⬝ mus (ba e' CD) (k + 1))) r₁
  exact ⟨r₂, (h1.trans h2).trans (front c _ _ r₂)⟩
/-- The calls on the whole way. -/
theorem whole (e e' CD : Term) (m k : Nat) (hc : Lab X c (cq q') ic) (hq : Lab X q' (q0 p) iq) (hp : Lab X p p1 ip) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Run X (tot ic iq ip false (m + 1) + (ic + iq)) n (Start c e cy e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨r₁, h1⟩ := first_call c p e cy e' CD m k
  obtain ⟨_, N, r₂, hN, h2⟩ := rounds e cy (mus (ba e' CD) (k + 1)) hc hq hp 0 m false (by rw [Nat.zero_add]; exact .hl _ _) r₁
  obtain ⟨_, N', w, f, a, o, u, r₃, hN', h3⟩ := finish e e' CD k hc hq hp hN (nth false m) _ r₂
  have key : ∀ i s, tot ic iq ip s i + (cnt ic iq ip (nth s i) + (ic + iq)) = tot ic iq ip s (i + 1) + (ic + iq) := by
    intro i
    induction i with
    | zero => intro s; simp only [tot, nth]; omega
    | succ i ih => intro s; have := ih (!s); simp only [tot, nth] at this ⊢; omega
  exact ⟨_, N', w, f, a, o, u, r₃, hN', StackTable.pre h1 (key m false ▸ run_trans h2 h3)⟩
end

theorem nth_mod (i : Nat) : nth false i = (i % 2 == 1) ∧ nth true i = (i % 2 == 0) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h' : (i + 1) % 2 = 1 := by omega
      exact ⟨by show nth true i = _; rw [ih.2, h, h']; rfl, by show nth false i = _; rw [ih.1, h, h']; rfl⟩
    · have h' : (i + 1) % 2 = 0 := by omega
      exact ⟨by show nth true i = _; rw [ih.2, h, h']; rfl, by show nth false i = _; rw [ih.1, h, h']; rfl⟩
theorem tot_zero : ∀ (i : Nat) (s : Bool), tot 0 0 0 s i = 0
  | 0, _ => rfl
  | i + 1, false => by simp only [tot, cnt, tot_zero i]
  | i + 1, true => by simp only [tot, cnt, tot_zero i]
/-- Half of the rounds are in state 0, rounded up. -/
theorem tot_eq (i : Nat) : (tot 1 0 0 false i = i ∧ tot 0 1 0 false i = (i + 1) / 2 ∧ tot 0 0 1 false i = i / 2) ∧ tot 1 0 0 true i = i ∧ tot 0 1 0 true i = i / 2 ∧ tot 0 0 1 true i = (i + 1) / 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := ih
    simp only [tot, cnt, Bool.not_false, Bool.not_true, a, b, c, a', b', c']
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

/-- The program is there, and nothing is counted. -/
theorem Lab.self (X c : Term) : Lab X c c 0 := .inl ⟨rfl, rfl⟩
/-- The label is there. -/
theorem Lab.lab (c : Term) : Lab c K c 1 := .inr ⟨rfl, rfl, rfl⟩

/-- **THE STATE AFTER `i` ROUNDS**: from `m + i` letters on the first store, the program in front of the second is called with the visitor of the state `i mod 2`, which holds a pair; the first side has `m` letters, and the second side is the same term.  The second argument is the visit to the second store, literally.  `C` and `CD` are any terms. -/
theorem after_rounds (e C e' CD : Term) (m i k : Nat) : ∃ n q r, Sh (mus (ba e C) m) (S ⬝ prog ⬝ mus (ba e' CD) (k + 1)) q ∧
    Hd n (Start prog e C e' CD (m + i) k) (on (prog ⬝ vis p1 (i % 2 == 1) q ⬝ (mus (ba e' CD) (k + 1) ⬝ vis p1 (i % 2 == 1) q)) r) := by
  obtain ⟨r₁, h1⟩ := first_call prog p1 e C e' CD (m + i) k
  obtain ⟨_, q, r₂, hq, h2⟩ := rounds (X := S) e C (mus (ba e' CD) (k + 1)) (.self _ prog) (.self _ (q0 p1)) (.self _ p1) m i false (.hl _ _) r₁
  rw [(nth_mod i).1] at h2
  rw [tot_zero] at h2
  cases h2 with
  | hd h2 => exact ⟨_, q, r₂, hq, h1.trans h2⟩
/-- **THE CALL NUMBER `i + 1` IS IN THE STATE `i mod 2`**: with the label in the place of the one written program there are `i` calls before it. -/
theorem called (e C e' CD : Term) (m i k : Nat) : ∃ n q r, Sh (mus (ba e C) m) (S ⬝ K ⬝ mus (ba e' CD) (k + 1)) q ∧
    Run prog i n (Start K e C e' CD (m + i) k) (on (K ⬝ vis p1 (i % 2 == 1) q ⬝ (mus (ba e' CD) (k + 1) ⬝ vis p1 (i % 2 == 1) q)) r) := by
  obtain ⟨r₁, h1⟩ := first_call K p1 e C e' CD (m + i) k
  obtain ⟨_, q, r₂, hq, h2⟩ := rounds e C (mus (ba e' CD) (k + 1)) (.lab prog) (.self _ (q0 p1)) (.self _ p1) m i false (.hl _ _) r₁
  rw [(nth_mod i).1, (tot_eq i).1.1] at h2
  exact ⟨_, q, r₂, hq, StackTable.pre h1 h2⟩
/-- The visitors of the two states are different terms, whatever they hold. -/
theorem vis_ne {p q q' : Term} : vis p false q ≠ vis p true q' := by
  intro h; simp [vis, vw, cv, wk] at h

/-- **THE LOOP WITH TWO STATES**: the `m` letters of the first store are taken off one by one, in the states 0, 1, 0, …, and then the program `CD` in the base of the second store, any term, gets a packet with a stack of exactly `k` letters. -/
theorem loop (e e' CD : Term) (m k : Nat) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Hd n (Start prog e cy e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨n, N, w, f, a, o, u, r, hN, h⟩ := whole (X := S) e e' CD m k (.self _ prog) (.self _ (q0 p1)) (.self _ p1)
  rw [tot_zero] at h
  cases h with
  | hd h => exact ⟨n, N, w, f, a, o, u, r, hN, h⟩

/-- **The states do not change the outcome**: the conclusion of `loop` holds in the same words for the one-state program `ReusedLoop.cl`. -/
theorem one_state (e e' CD : Term) (m k : Nat) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Hd n (Start ReusedLoop.cl e cy e' CD m k) (on (CD ⬝ pk2 N u) r') :=
  let ⟨N, w, f, a, o, u, r, h1, h2⟩ := ReusedLoop.loop e e' CD m k []; ⟨_, N, w, f, a, o, u, r, h1, h2⟩

/-! ## The calls -/

/-- **The program in front of the second store is called `m + 2` times**, with the label in its place. -/
theorem calls (e e' CD : Term) (m k : Nat) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Run prog (m + 2) n (Start K e cy e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨n, N, w, f, a, o, u, r, hN, h⟩ := whole e e' CD m k (.lab prog) (.self _ (q0 p1)) (.self _ p1)
  rw [(tot_eq (m + 1)).1.1] at h
  exact ⟨n, N, w, f, a, o, u, r, hN, h⟩
/-- **The round program of state 0** is called in every second round, the first one among them, and once more at the end. -/
theorem calls0 (e e' CD : Term) (m k : Nat) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Run (q0 p1) ((m + 2) / 2 + 1) n (Start (cq K) e cy e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨n, N, w, f, a, o, u, r, hN, h⟩ := whole e e' CD m k (.self _ (cq K)) (.lab (q0 p1)) (.self _ p1)
  rw [(tot_eq (m + 1)).1.2.1] at h
  exact ⟨n, N, w, f, a, o, u, r, hN, h⟩
/-- **The round program of state 1** is called in the others. -/
theorem calls1 (e e' CD : Term) (m k : Nat) : ∃ n N w f a o u r', Ms (ba e' CD) k w f a o N ∧ Run p1 ((m + 1) / 2) n (Start (cq (q0 K)) e cy e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨n, N, w, f, a, o, u, r, hN, h⟩ := whole e e' CD m k (.self _ (cq (q0 K))) (.self _ (q0 K)) (.lab p1)
  rw [(tot_eq (m + 1)).1.2.2] at h
  exact ⟨n, N, w, f, a, o, u, r, hN, h⟩
/-- **There are no other calls**: with the atom `I` for `CD` no run has more. -/
theorem calls_all (e e' : Term) (m k : Nat) {j n : Nat} {v : Term} :
    (Run prog j n (Start K e cy e' I m k) v → j ≤ m + 2) ∧ (Run (q0 p1) j n (Start (cq K) e cy e' I m k) v → j ≤ (m + 2) / 2 + 1) ∧ (Run p1 j n (Start (cq (q0 K)) e cy e' I m k) v → j ≤ (m + 1) / 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, N, _, _, _, _, u, r, _, h1⟩ := calls e e' I m k
    exact (h1.stuck (ReturnBase.hdS_eq r (I ⬝ pk2 N u)) (ReturnBase.hdK_eq r (I ⬝ pk2 N u)) h).1
  · obtain ⟨_, N, _, _, _, _, u, r, _, h1⟩ := calls0 e e' I m k
    exact (h1.stuck (ReturnBase.hdS_eq r (I ⬝ pk2 N u)) (ReturnBase.hdK_eq r (I ⬝ pk2 N u)) h).1
  · obtain ⟨_, N, _, _, _, _, u, r, _, h1⟩ := calls1 e e' I m k
    exact (h1.stuck (ReturnBase.hdS_eq r (I ⬝ pk2 N u)) (ReturnBase.hdK_eq r (I ⬝ pk2 N u)) h).1

/-! ## One number of steps for all these runs, and any exit -/

theorem er_mus {D u b : Term} : ∀ m, er D u (mus b m) = mus (er D u b) m
  | 0 => rfl
  | m + 1 => by show mu (er D u (mus b m)) = _; rw [er_mus m]; rfl
theorem er_start (c D u : Term) (m k : Nat) : er D u (Start c S cy S I m k) = Start (er D u c) S cy S u m k := by
  show F1 ⬝ (S ⬝ (T3 ⬝ er D u (mus (ba S cy) m)) ⬝ (S ⬝ er D u c ⬝ er D u (mus (ba S I) (k + 1)))) = _
  rw [er_mus, er_mus]; rfl
/-- A run with a label in the place of one program, up to the exit, has as many steps as the run without, for any exit `u`, and no run with the label has more calls. -/
theorem exit_one (X c : Term) (j m k : Nat) (u : Term) (hX : PureS X) (hc : er X u c = prog)
    (h : ∃ n N w f a o v r', Ms (ba S I) k w f a o N ∧ Run X j n (Start c S cy S I m k) (on (I ⬝ pk2 N v) r')) :
    ∃ n, (∃ a r, Run X j n (Start c S cy S I m k) (on (I ⬝ a) r)) ∧ (∀ {j' n' v}, Run X j' n' (Start c S cy S I m k) v → j' ≤ j ∧ n' ≤ n) ∧ ∃ a r, Hd n (Start prog S cy S u m k) (on (u ⬝ a) r) := by
  obtain ⟨n, N, _, _, _, _, v, r, _, h1⟩ := h
  refine ⟨n, ⟨_, r, h1⟩, fun h' => h1.stuck (ReturnBase.hdS_eq r (I ⬝ pk2 N v)) (ReturnBase.hdK_eq r (I ⬝ pk2 N v)) h', ?_⟩
  have h2 := run_erD (D := X) u (er_pure u hX) h1
  rw [er_start, hc, er_on] at h2
  exact ⟨_, _, h2⟩
/-- **ONE NUMBER OF STEPS**: the run without labels, with any exit `u`, and the three runs in which the calls are counted have the same number of steps. -/
theorem exit_all (m k : Nat) (u : Term) : ∃ n, (∃ a r, Hd n (Start prog S cy S u m k) (on (u ⬝ a) r)) ∧
    (∃ a r, Run prog (m + 2) n (Start K S cy S I m k) (on (I ⬝ a) r)) ∧ (∃ a r, Run (q0 p1) ((m + 2) / 2 + 1) n (Start (cq K) S cy S I m k) (on (I ⬝ a) r)) ∧ (∃ a r, Run p1 ((m + 1) / 2) n (Start (cq (q0 K)) S cy S I m k) (on (I ⬝ a) r)) := by
  have hp : PureS p1 := by repeat constructor
  have hq : PureS (q0 p1) := by repeat constructor
  obtain ⟨n, h1, _, _⟩ := exit_one prog K _ m k I prog_closed.1 rfl (calls S S I m k)
  have arr : ∀ {X c j}, PureS X → er X I c = prog → (∃ n N w f a o v r', Ms (ba S I) k w f a o N ∧ Run X j n (Start c S cy S I m k) (on (I ⬝ pk2 N v) r')) → ∃ a r, Run X j n (Start c S cy S I m k) (on (I ⬝ a) r) := by
    intro X c j hX hc h
    obtain ⟨n', ⟨a, r, h2⟩, _, a', r', h3⟩ := exit_one X c j m k I hX hc h
    obtain ⟨n'', ⟨a1, r1, h4⟩, _, a2, r2, h5⟩ := exit_one prog K _ m k I prog_closed.1 rfl (calls S S I m k)
    obtain ⟨a3, r3, h6⟩ := h1
    have e1 : n'' = n := Nat.le_antisymm (h6.stuck (ReturnBase.hdS_eq r3 (I ⬝ a3)) (ReturnBase.hdK_eq r3 (I ⬝ a3)) h4).2 (h4.stuck (ReturnBase.hdS_eq r1 (I ⬝ a1)) (ReturnBase.hdK_eq r1 (I ⬝ a1)) h6).2
    have e2 : n' = n'' := Nat.le_antisymm (hd_le h3 h5 (ReturnBase.hdS_eq r2 (I ⬝ a2))) (hd_le h5 h3 (ReturnBase.hdS_eq r' (I ⬝ a')))
    rw [← e1, ← e2]; exact ⟨a, r, h2⟩
  obtain ⟨a0, r0, h0⟩ := id h1
  have h2 := run_erD (D := prog) u (er_pure u prog_closed.1) h0
  rw [er_start, er_on] at h2
  exact ⟨n, ⟨_, _, h2⟩, h1, arr hq rfl (calls0 S S I m k), arr hp rfl (calls1 S S I m k)⟩

/-- The start is closed and pure if `CD` is. -/
theorem start_closed {CD : Term} (h : PureS CD) (m k : Nat) : PureS (Start prog S cy S CD m k) ∧ TransferLoop.sz (Start prog S cy S CD m k) = 245 + 33 * m + 33 * k + TransferLoop.sz CD := by
  constructor
  · have h1 : PureS (mus (ba S cy) m) := mus_pure (by repeat constructor) m
    have h2 : PureS (mus (ba S CD) (k + 1)) := mus_pure (by repeat first | exact h | constructor) _
    have h3 := prog_closed.1
    show PureS (F1 ⬝ (S ⬝ (T3 ⬝ _) ⬝ (S ⬝ prog ⬝ _)))
    exact .app (by repeat constructor) (.app (.app .S (.app (by repeat constructor) h1)) (.app (.app .S h3) h2))
  · have h1 : TransferLoop.sz (ba S cy) = 54 := rfl
    have h2 : TransferLoop.sz (ba S CD) = 11 + TransferLoop.sz CD := by simp only [ba, U, J, TransferLoop.sz]; omega
    have h3 : TransferLoop.sz (Start prog S cy S CD m k) = 17 + (1 + (4 + TransferLoop.sz (mus (ba S cy) m)) + (1 + 124 + TransferLoop.sz (mus (ba S CD) (k + 1)))) := rfl
    rw [h3, mus_size, mus_size, h1, h2]; omega
end TwoStateLoop
