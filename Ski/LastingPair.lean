import Ski.FirstReader
open Term HnfS

/-!
# A pair of stores that lasts while letters are taken off the first (UNIV-P4-FEEDBACK §156)

Notes: `notes/UNIV-P4-FEEDBACK.md` §156 with the corrections of its review; `notes/checks/univ/fb199_lasting.py`.  The construction is one reviewer's; `ln_all`, `first_all` and the version on literal stacks are another's.

`FirstReader.pop_first` takes a letter off the first store of `hl Y D` and leaves two separate arguments: the old pair under `T3`, and the rest of the first store.  Here the two are put together again.

* **One move** (`rebuild`).  `S (S G) a b` comes to `G (a b)` in 2 steps.  With the two arguments of `pop_first`, `a b` is the term `qq h y P u`, and it is a pair again.
* **A pair** (`Pair`).  `Pair y D t` says what is meant: `t` gives every visitor that calls its first argument (`Pk`) to `y`, and every visitor `cv w = S (T3 w)`, for any `w`, to `D`; all literally.  `hl Y D` is one (`Pair.hl`).  If `t` is one, so are the terms after a pop (`Pair.qa`, `Pair.qb`): the first side is the rest, the second side is the same `D`.
* **Why the second side is reached.**  A visitor `cv w` on the new term runs back into the reader that is held in it, which calls `ck P` once more; this launches a visitor, and that one sends `cv w` on to the old pair, in 95 steps (`second_a`) or 108 (`second_b`).
* **A round** (`r1`, `r2`, `round1`, `round2`).  A letter is taken off the first store, the pair is put together, the second store is read once, and `P` gets `S S q`, with `q` the new pair, and a rest of the second store.  `r1` starts from a pair, `r2` from what the round before hands over.
* **Any number of rounds** (`rounds`, `rounds_lit`).  On two stacks of letters `mu`, the first with `m + j + 1` letters and the second with `k + 1`, each on a base with any program, the program `r1 (rs P j)` takes `j + 1` letters off the first.  `P`, any term, gets `S S q` with `q` a pair of the first stack with `m` letters and the second with all its `k + 1`.

**What this is not.**
* **The second store must not be empty.**  Each round reads its top letter.  If it is a bare base, the first round ends in the program of that base (`empty_second`).
* **For each number of rounds it is another program**, of `54 + 63 j` leaves besides `P` (`rounds_size`).  No code is reused.  The term `hq q u` in a packet gives a visitor `cv w` to `u` (`packet_loses`).  In a real packet `u` is `J C G`, and then the program `C` of the base is called on the visitor (`packet_real`); what happens next depends on `C`.  With `u = S S` the visitor does come to `q` (`packet_gives`).  So the way through the base as in `FirstReader.call` does not by itself keep the second side in reach; this is no statement about every program.
* **Nothing is written.**  No letter is put on either store, and the second is read and never made shorter.  There is no transfer.
* **Only the visitors named above.**  The readers `vq` of `StateRead` and `v2` of `FirstReader` go to the second side of `hl Y D`, but nothing is proved about them on the terms after a pop.  So `FirstReader.pop_second` does not apply there.
* No step counts are given for the rounds.  The way to the second store gets longer with each.
* Nothing is said about universality.
-/

namespace LastingPair
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm nu_mu)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk lk launchk readk at_letter)

/-! ## The terms -/

/-- The visitors that the second side gets; `w` is any term. -/
def cv (w : Term) : Term := S ⬝ (T3 ⬝ w)
/-- What `ck P` puts there. -/
def wk (P h : Term) : Term := S ⬝ S ⬝ P ⬝ (S ⬝ S ⬝ h)
/-- Starts its argument on `cv (wk P h)`. -/
def ck (P : Term) : Term := U (S ⬝ S) (U (S ⬝ S ⬝ P) (U T3 (S ⬝ g ⬝ S)))
/-- The prefix for the later rounds. -/
def pre : Term := S ⬝ (S ⬝ (T3 ⬝ S))
def Qr (P : Term) : Term := S ⬝ (S ⬝ ck P)
/-- What `Qr P` makes of the two arguments after a pop. -/
def qq (h y P u : Term) : Term := T3 ⬝ h ⬝ (S ⬝ re y (vk (Qr P) h) u)

/-- **The two arguments become one term.** -/
theorem rebuild (G a b : Term) (r : List Term) : ∃ r', Hd 2 (on (S ⬝ (S ⬝ G) ⬝ a ⬝ b) r) (on (G ⬝ (a ⬝ b)) r') := by
  have h : ∃ l, Hd 2 (S ⬝ (S ⬝ G) ⬝ a ⬝ b) (on (G ⬝ (a ⬝ b)) l) := ⟨[_], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem ck_launch (P h : Term) (r : List Term) : ∃ r', Hd 34 (on (ck P ⬝ h) r) (on (h ⬝ cv (wk P h)) r') := by
  have h : ∃ l, Hd 34 (ck P ⬝ h) (on (h ⬝ cv (wk P h)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- That visitor reads the letter `mu y` and calls `P` on what holds `h` and on the rest. -/
theorem ck_read (P h y u : Term) (r : List Term) : ∃ r', Hd 32 (on (cv (wk P h) ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (cv (wk P h) ⬝ nn u))) r) (on (P ⬝ (S ⬝ S ⬝ h) ⬝ re y (cv (wk P h)) u) r') := by
  have h : ∃ l, Hd 32 (cv (wk P h) ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (cv (wk P h) ⬝ nn u))) (on (P ⬝ (S ⬝ S ⬝ h) ⬝ re y (cv (wk P h)) u) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- A visitor `cv w` calls its second argument. -/
theorem cv_picks (w p q : Term) (r : List Term) : ∃ r', Hd 5 (on (cv w ⬝ p ⬝ q) r) (on q r') := by
  have h : ∃ l, Hd 5 (cv w ⬝ p ⬝ q) (on q l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The launcher of the later rounds starts from `S S h`. -/
theorem pre_launch (Q h : Term) (r : List Term) : ∃ r', Hd 59 (on (U pre (lk Q) ⬝ (S ⬝ S ⬝ h)) r) (on (h ⬝ vk Q (pre ⬝ (S ⬝ S ⬝ h))) r') := by
  have h : ∃ l, Hd 59 (U pre (lk Q) ⬝ (S ⬝ S ⬝ h)) (on (h ⬝ vk Q (pre ⬝ (S ⬝ S ⬝ h))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## The sides of the new term -/

/-- **Every visitor that calls its first argument goes to `y`**, whatever `h` and `X` are. -/
theorem first_all {κ : Nat} {V : Term} (hV : Pk κ V) (h y X : Term) (r : List Term) : ∃ r', Hd (10 + κ) (on (T3 ⬝ h ⬝ (S ⬝ hl y X) ⬝ V) r) (on (y ⬝ V) r') := by
  have h1 : ∃ l, Hd 5 (T3 ⬝ h ⬝ (S ⬝ hl y X) ⬝ V) (on (hl y X ⬝ V) l) := ⟨[_, _], .of_runH rfl⟩
  obtain ⟨l, h1⟩ := h1
  obtain ⟨r', h2⟩ := hV.hold y X (l ++ r)
  exact ⟨r', ((over h1 r).trans h2).cast (by omega)⟩
set_option maxRecDepth 4000 in
/-- **Every visitor `cv w` goes to the old pair `h`.** -/
theorem second_a (h y P u w : Term) (r : List Term) : ∃ r', Hd 95 (on (qq h y P u ⬝ cv w) r) (on (h ⬝ cv w) r') := by
  have h : ∃ l, Hd 95 (qq h y P u ⬝ cv w) (on (h ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 4000 in
/-- The same after a later round, where the old pair stands under `pre` and `S S`. -/
theorem second_b (h y P u w : Term) (r : List Term) : ∃ r', Hd 108 (on (qq (pre ⬝ (S ⬝ S ⬝ h)) y P u ⬝ cv w) r) (on (h ⬝ cv w) r') := by
  have h : ∃ l, Hd 108 (qq (pre ⬝ (S ⬝ S ⬝ h)) y P u ⬝ cv w) (on (h ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem hl_second (Y D w : Term) (r : List Term) : ∃ r', Hd 10 (on (hl Y D ⬝ cv w) r) (on (D ⬝ cv w) r') := by
  have h : ∃ l, Hd 10 (hl Y D ⬝ cv w) (on (D ⬝ cv w) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **A pair**: `t` gives the visitors that call their first argument to `y`, and the visitors `cv w` to `D`, all literally.  Two separate runs from the same term. -/
structure Pair (y D t : Term) : Prop where
  first : ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ n r', Hd n (on (t ⬝ V) r) (on (y ⬝ V) r')
  second : ∀ w r, ∃ n r', Hd n (on (t ⬝ cv w) r) (on (D ⬝ cv w) r')
theorem Pair.hl (Y D : Term) : Pair Y D (hl Y D) := ⟨fun hV r => ⟨_, hV.hold Y D r⟩, fun w r => ⟨_, hl_second Y D w r⟩⟩
/-- After the first round. -/
theorem Pair.qa {Y D t : Term} (h : Pair Y D t) (y P u : Term) : Pair y D (qq t y P u) :=
  ⟨fun hV r => ⟨_, first_all hV t y _ r⟩, fun w r =>
    let ⟨r₁, h1⟩ := second_a t y P u w r; let ⟨_, r₂, h2⟩ := h.second w r₁; ⟨_, r₂, h1.trans h2⟩⟩
/-- After a later round. -/
theorem Pair.qb {Y D t : Term} (h : Pair Y D t) (y P u : Term) : Pair y D (qq (pre ⬝ (S ⬝ S ⬝ t)) y P u) :=
  ⟨fun hV r => ⟨_, first_all hV _ y _ r⟩, fun w r =>
    let ⟨r₁, h1⟩ := second_b t y P u w r; let ⟨_, r₂, h2⟩ := h.second w r₁; ⟨_, r₂, h1.trans h2⟩⟩

/-! ## The rounds -/

/-- The first round, on a pair. -/
def r1 (P : Term) : Term := lk (Qr P)
/-- A later round, on what the round before hands over. -/
def r2 (P : Term) : Term := U pre (r1 P)
/-- `j` later rounds, then `P`. -/
def rs (P : Term) : Nat → Term
  | 0 => P
  | j + 1 => r2 (rs P j)
theorem r1_size (P : Term) : TransferLoop.sz (r1 P) = 54 + TransferLoop.sz P := by
  simp only [r1, (FirstReader.pair_sizes _).1, Qr, ck, U, T3, g, TransferLoop.sz]; omega
/-- **The program grows with the number of rounds.** -/
theorem rounds_size (P : Term) : ∀ j, TransferLoop.sz (r1 (rs P j)) = 54 + 63 * j + TransferLoop.sz P
  | 0 => r1_size P
  | j + 1 => by
    have h : TransferLoop.sz (rs P (j + 1)) = 9 + TransferLoop.sz (r1 (rs P j)) := by simp only [rs, r2, pre, U, T3, TransferLoop.sz]; omega
    rw [r1_size, h, rounds_size P j]; omega

/-- From the visit of the first store to the launch of the visitor for the second. -/
theorem taken {e C y : Term} {w f : Nat} (hy : Ln (ba e C) w f y) (P h : Term) (r : List Term) :
    ∃ n u r', Hd n (on (mu y ⬝ vk (Qr P) h) r) (on (qq h y P u ⬝ cv (wk P (qq h y P u))) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter hy (vk (Qr P) h) r
  obtain ⟨r₂, h2⟩ := readk (Qr P) h y u r₁
  obtain ⟨r₃, h3⟩ := rebuild (ck P) (T3 ⬝ h) (S ⬝ re y (vk (Qr P) h) u) r₂
  obtain ⟨r₄, h4⟩ := ck_launch P (qq h y P u) r₃
  exact ⟨_, u, r₄, ((h1.trans h2).trans h3).trans h4⟩
/-- From the visit of the first store to the call of `P`. -/
theorem after {e C e' C' y d : Term} {w f w' f' : Nat} (hy : Ln (ba e C) w f y) (hd : Ln (ba e' C') w' f' d) (P h : Term)
    (hq : ∀ u, Pair y (mu d) (qq h y P u)) (r : List Term) :
    ∃ n q v u r', Pair y (mu d) q ∧ Hd n (on (mu y ⬝ vk (Qr P) h) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re d v u) r') := by
  obtain ⟨_, u, r₁, h1⟩ := taken hy P h r
  obtain ⟨_, r₂, h2⟩ := (hq u).second (wk P (qq h y P u)) r₁
  obtain ⟨u', r₃, h3⟩ := at_letter hd (cv (wk P (qq h y P u))) r₂
  obtain ⟨r₄, h4⟩ := ck_read P (qq h y P u) d u' r₃
  exact ⟨_, _, _, u', r₄, hq u, ((h1.trans h2).trans h3).trans h4⟩
/-- **The first round.**  `y` and `d` are numbers on a base with any program. -/
theorem round1 {e C e' C' y d t : Term} {w f w' f' : Nat} (hy : Ln (ba e C) w f y) (hd : Ln (ba e' C') w' f' d) (ht : Pair (mu y) (mu d) t) (P : Term) (r : List Term) :
    ∃ n q v u r', Pair y (mu d) q ∧ Hd n (on (r1 P ⬝ t) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re d v u) r') := by
  obtain ⟨r₁, h1⟩ := launchk (Qr P) t r
  obtain ⟨_, r₂, h2⟩ := ht.first (pk_vb _ : Pk 4 (vk (Qr P) t)) r₁
  obtain ⟨_, q, v, u, r₃, hq, h3⟩ := after hy hd P t (fun u => ht.qa y P u) r₂
  exact ⟨_, q, v, u, r₃, hq, (h1.trans h2).trans h3⟩
/-- **A later round**: from `S S t`, `t` a pair of `mu y` and `mu d`, to `S S q`, `q` a pair of `y` and `mu d`.  The other argument `x` is not used. -/
theorem round2 {e C e' C' y d t : Term} {w f w' f' : Nat} (hy : Ln (ba e C) w f y) (hd : Ln (ba e' C') w' f' d) (ht : Pair (mu y) (mu d) t) (P x : Term) (r : List Term) :
    ∃ n q v u r', Pair y (mu d) q ∧ Hd n (on (r2 P ⬝ (S ⬝ S ⬝ t) ⬝ x) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re d v u) r') := by
  obtain ⟨r₁, h1⟩ := pre_launch (Qr P) t (x :: r)
  obtain ⟨_, r₂, h2⟩ := ht.first (pk_vb _ : Pk 4 (vk (Qr P) (pre ⬝ (S ⬝ S ⬝ t)))) r₁
  obtain ⟨_, q, v, u, r₃, hq, h3⟩ := after hy hd P (pre ⬝ (S ⬝ S ⬝ t)) (fun u => ht.qb y P u) r₂
  exact ⟨_, q, v, u, r₃, hq, (h1.trans h2).trans h3⟩

/-- Letters on a number give a number. -/
theorem ln_all {b y : Term} {w f : Nat} (h : Ln b w f y) : ∀ k, ∃ w f, Ln b w f (mus y k)
  | 0 => ⟨w, f, h⟩
  | k + 1 => let ⟨_, _, h1⟩ := ln_all h k; ⟨_, _, (nu_mu h1).ln⟩
theorem later {e C e' C' y d : Term} {w f w' f' : Nat} (hy : Ln (ba e C) w f y) (hd : Ln (ba e' C') w' f' d) (P : Term) : ∀ (j : Nat) (t x : Term) (r : List Term), Pair (mus y (j + 1)) (mu d) t →
    ∃ n q v u r', Pair y (mu d) q ∧ Hd n (on (rs P (j + 1) ⬝ (S ⬝ S ⬝ t) ⬝ x) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re d v u) r')
  | 0, _, x, r, ht => round2 hy hd ht P x r
  | j + 1, _, x, r, ht => by
    obtain ⟨_, _, hk⟩ := ln_all hy (j + 1)
    obtain ⟨_, q, v, u, r₁, hq, h1⟩ := round2 hk hd ht (rs P (j + 1)) x r
    obtain ⟨_, q', v', u', r₂, hq', h2⟩ := later hy hd P j q (re d v u) r₁ hq
    exact ⟨_, q', v', u', r₂, hq', h1.trans h2⟩
/-- **Any number of rounds**: `j + 1` letters are taken off the first store.  `y` and `d` are numbers on a base; the second store `mu d` has a letter on top, is read in every round, and is the second side of the last pair. -/
theorem rounds {e C e' C' y d : Term} {w f w' f' : Nat} (hy : Ln (ba e C) w f y) (hd : Ln (ba e' C') w' f' d) (P : Term) (j : Nat) (r : List Term) :
    ∃ n q v u r', Pair y (mu d) q ∧ Hd n (on (r1 (rs P j) ⬝ hl (mus y (j + 1)) (mu d)) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re d v u) r') := by
  obtain ⟨_, _, hk⟩ := ln_all hy j
  obtain ⟨_, q, v, u, r₁, hq, h1⟩ := round1 hk hd (Pair.hl _ _) (rs P j) r
  cases j with
  | zero => exact ⟨_, q, v, u, r₁, hq, h1⟩
  | succ j =>
    obtain ⟨_, q', v', u', r₂, hq', h2⟩ := later hy hd P j q (re d v u) r₁ hq
    exact ⟨_, q', v', u', r₂, hq', h1.trans h2⟩
theorem mus_add (b : Term) (m : Nat) : ∀ k, mus (mus b m) k = mus b (m + k)
  | 0 => rfl
  | k + 1 => congrArg mu (mus_add b m k)
/-- **THE PAIR LASTS, on two literal stacks**, with no hypothesis: `m + j + 1` letters on the first, `k + 1` on the second, each on a base with any program.
`j + 1` letters are taken off the first, and `P`, any term, gets `S S q`, with `q` a pair of the first stack with `m` letters and the whole second stack, and a rest of the second with `k` letters.  The program `r1 (rs P j)` depends on `j`. -/
theorem rounds_lit (e C e' C' P : Term) (m k j : Nat) (r : List Term) : ∃ n q v u r', Pair (mus (ba e C) m) (mus (ba e' C') (k + 1)) q ∧
    Hd n (on (r1 (rs P j) ⬝ hl (mus (ba e C) (m + (j + 1))) (mus (ba e' C') (k + 1))) r) (on (P ⬝ (S ⬝ S ⬝ q) ⬝ re (mus (ba e' C') k) v u) r') := by
  have h := rounds (nu_mus (ba e C) m).ln (nu_mus (ba e' C') k).ln P j r
  rwa [mus_add] at h

/-- The term `hq q u` of a packet hands a visitor `cv w` to `u`, for every `q`.  What `u` does with it is another matter: see `packet_gives` and `packet_real`. -/
theorem packet_loses (q u w : Term) (r : List Term) : ∃ r', Hd 9 (on (hq q u ⬝ cv w) r) (on (u ⬝ cv w) r') := by
  have h : ∃ l, Hd 9 (hq q u ⬝ cv w) (on (u ⬝ cv w) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- With `u = S S` it goes on to `q`, literally. -/
theorem packet_gives (q w : Term) (r : List Term) : ∃ r', Hd 12 (on (hq q (S ⬝ S) ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  have h : ∃ l, Hd 12 (hq q (S ⬝ S) ⬝ cv w) (on (q ⬝ cv w) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- With the `u` of a real packet the program `C` of the base is called on it. -/
theorem packet_real (q C G w : Term) (r : List Term) : ∃ r', Hd 17 (on (hq q (J C ⬝ G) ⬝ cv w) r) (on (C ⬝ cv w) r') := by
  have h : ∃ l, Hd 17 (hq q (J C ⬝ G) ⬝ cv w) (on (C ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **With an empty second store the first round does not come back**: the program of the base of that store is called. -/
theorem empty_second {e C e' C' y : Term} {w f : Nat} (hy : Ln (ba e C) w f y) (P : Term) (r : List Term) :
    ∃ n u r', Hd n (on (r1 P ⬝ hl (mu y) (ba e' C')) r) (on (C' ⬝ nn u) r') := by
  obtain ⟨r₁, h1⟩ := launchk (Qr P) (hl (mu y) (ba e' C')) r
  obtain ⟨r₂, h2⟩ := (pk_vb _ : Pk 4 (vk (Qr P) (hl (mu y) (ba e' C')))).hold (mu y) (ba e' C') r₁
  obtain ⟨_, u, r₃, h3⟩ := taken hy P (hl (mu y) (ba e' C')) r₂
  obtain ⟨_, r₄, h4⟩ := ((Pair.hl (mu y) (ba e' C')).qa y P u).second (wk P (qq (hl (mu y) (ba e' C')) y P u)) r₃
  obtain ⟨r₅, h5⟩ := base_rule e' C' (cv (wk P (qq (hl (mu y) (ba e' C')) y P u))) r₄
  obtain ⟨r₆, h6⟩ := cv_picks _ _ _ r₅
  exact ⟨_, _, _ :: r₆, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)⟩
end LastingPair
