import Ski.EndOfPass
open Term HnfS

/-!
# One written program runs the loop, and both stores stay in reach (UNIV-P4-FEEDBACK §163)

Notes: `notes/UNIV-P4-FEEDBACK.md` §163; `notes/checks/univ/fb207_reuse.py`.  The machine and the rules of one round are a reviewer's; the induction, the end, the exact steps and the calls are new here.

In `LastingPair` each round is a program of its own, and on a trip through the base of the first store a visitor for the second side comes to the program of that base (`LastingPair.packet_real`).  Here the program stands **in front of the second store**.

* **The place** of the program `cl`, 61 leaves: the second side of the pair is `S cl D`, and `S cl D V` is `cl V (D V)` after one step.  Every round visits the second side, so every round calls `cl`, on the visitor `V`.
* **The visitor holds the whole pair.**  `F1 q` starts `q` on `zv q = S (T3 (S q))`.  From it `cl` takes `q` out (`call`) and starts the next round on it.
* **The pairs of the loop** (`Lp`): the first is `hl Y Z`, and each round puts the new one around the old.  They give visitors of the first kind to the first store (`Lp.first`), and every visitor `cv w` to the second side `Z` (`Lp.second`), in `10 + 78 j` steps after `j` rounds.
* **A round** (`round`) takes one letter off the first store and calls what is in front of the second.
* **The end** (`finish`, `leave`).  In the base of the first store is `cy = ce (S F2)`.  When no letter is left it sends a visitor to the second side; `cl` is called once more and, as this visitor holds `S F2`, lets the visit to `D` go on.  `S F2` takes one letter off `D` and launches the rest.
* **The machine** (`loop`).  From two literal stacks, `m` letters on the first and `k + 1` on the second, the run comes to the program `CD` in the base of the second, any term, on a packet with a stack of `k` letters, in the class `FirstReader.Ms`, after `516 + 104 k + 336 m + 65 m²` steps, for all `m` and `k`; the run with the label has the same number (`loop_calls`).
* **The program is written once** (`loop_calls`, `calls_all`).  With a label in its place it is called `m + 2` times on the way, once for each letter, once more to find the first store empty, and once at the end; with the atom `I` for `CD` there are no more calls.  The calls of the other programs are not counted here.
* **Letter by letter** (`called`, `called_start`).  After `i` calls the first side has `i` letters less, and the second side is the same term.  At the call number `i + 1` from the start the second argument is literally the second store with the visitor (`called_lit`), and the number of letters on the first side is determined by the pair (`pair_unique`).
* **In reach** means: every visitor `cv w` sent to the pair comes to `S cl D`, so to `cl` with `D (cv w)` next.  It does not mean that every visitor comes to `D`.
* **Who hands the store over.**  Not `cl`, which only lets the visit go on: `cy`, 43 leaves, in the base of the first store sends the visitor, and the `S F2` in it takes the letter off and launches the rest.  The run is started by `F1`, 17 leaves, and every letter holds a copy of `F1`, which makes it readable.
* **What is handed over** has one count (`ms_unique`) and can be used as a store: with a table of `FirstReader` in the place of `CD` the run comes to the exit of the table (`then_table`); that it goes through the letters is in the proof, not in the statement.

**What this is not.**
* **The result does not depend on `m`.**  The first store is used up, and what `CD` gets is the second store less one letter, whatever `m` is; only the steps and the calls depend on `m`.  Nothing is computed from the number.
* **The second store is never changed** during the rounds.  It is visited, not written: no letter goes from one store to the other, so there is no transfer.
* **There is one state.**
* **One pass.**  The program `cy` in the base of the first store, and `CD`, are other texts than `cl`.  That `CD` can start another pass is not shown here.
* The one letter that is taken off `D` at the end is not a count: the second store starts with `k + 1` letters and is handed over with `k`.  With an empty second store `CD` is called on `S S u` and not on a packet (`bare_loop`).  The store is shown to be usable as one store, not as a side of a new pair in this loop.
* Nothing is said about universality.
-/

namespace ReusedLoop
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk lk at_letter Ms ms_mus report ta Fs LQ answer pop pop_empty)
open LastingPair (cv wk ck_read cv_picks hl_second first_all)
open EndOfPass (ce enter at_base)

/-! ## The program and the pairs -/

/-- The visitor of `F1`; it holds `q`. -/
def zv (q : Term) : Term := cv (S ⬝ q)
/-- What a round does after the pop: the pair is put together and launched with `F1`. -/
def qf : Term := S ⬝ (S ⬝ F1)
def rd : Term := lk qf
/-- **The program of the loop.** -/
def cl : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ cv rd))
theorem cl_closed : PureS cl ∧ TransferLoop.sz cl = 61 := ⟨by repeat constructor, rfl⟩
/-- What holds the pair `q` during a round. -/
def oo (q t : Term) : Term := S ⬝ q ⬝ (cv rd ⬝ (zv q ⬝ t))
/-- The new pair around the old one. -/
def nw (q t y u : Term) : Term := T3 ⬝ oo q t ⬝ (S ⬝ re y (vk qf (oo q t)) u)

/-- `Lp Z j y q`: `q` is a pair of the loop after `j` rounds, with the first side `y` and the second side `Z`. -/
inductive Lp (Z : Term) : Nat → Term → Term → Prop
  | nil (Y : Term) : Lp Z 0 Y (hl Y Z)
  | cons {j y q} (t u : Term) : Lp Z j (mu y) q → Lp Z (j + 1) y (nw q t y u)

/-! ## The rules -/

theorem start (q : Term) (r : List Term) : ∃ r', Hd 16 (on (F1 ⬝ q) r) (on (q ⬝ zv q) r') := by
  have h : ∃ l, Hd 16 (F1 ⬝ q) (on (q ⬝ zv q) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The program takes the pair out of its visitor**, and `q` gets the next round. -/
theorem call (q t : Term) (r : List Term) : ∃ r', Hd 16 (on (cl ⬝ zv q ⬝ t) r) (on (q ⬝ (rd ⬝ oo q t)) r') := by
  have h : ∃ l, Hd 16 (cl ⬝ zv q ⬝ t) (on (q ⬝ (rd ⬝ oo q t)) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem go_hl (Y Z o : Term) (r : List Term) : ∃ r', Hd 43 (on (hl Y Z ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  have h : ∃ l, Hd 43 (hl Y Z ⬝ (rd ⬝ o)) (on (o ⬝ vk qf o) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
theorem go_nw (q t y u o : Term) (r : List Term) : ∃ r', Hd 48 (on (nw q t y u ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  have h : ∃ l, Hd 48 (nw q t y u ⬝ (rd ⬝ o)) (on (o ⬝ vk qf o) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- What holds the pair gives it every visitor. -/
theorem holder (q t V : Term) (r : List Term) : ∃ r', Hd 1 (on (oo q t ⬝ V) r) (on (q ⬝ V) r') := by
  have h : ∃ l, Hd 1 (oo q t ⬝ V) (on (q ⬝ V) l) := ⟨[_], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- At a letter the new pair is made, and the old one gets the visitor that holds it. -/
theorem back (q t y u : Term) (r : List Term) : ∃ r', Hd 171 (on (vk qf (oo q t) ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf (oo q t) ⬝ nn u))) r) (on (q ⬝ zv (nw q t y u)) r') := by
  have h : ∃ l, Hd 171 (vk qf (oo q t) ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf (oo q t) ⬝ nn u))) (on (q ⬝ zv (nw q t y u)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- The new pair gives a visitor for the second side to the old one. -/
theorem nw_second (q t y u w : Term) (r : List Term) : ∃ r', Hd 78 (on (nw q t y u ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  have h : ∃ l, Hd 78 (nw q t y u ⬝ cv w) (on (q ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- The same inside the end: the reader of the round gives the visitor on. -/
theorem again (o u w : Term) (r : List Term) : ∃ r', Hd 60 (on (vk qf o ⬝ nn u ⬝ cv w) r) (on (o ⬝ cv w) r') := by
  have h : ∃ l, Hd 60 (vk qf o ⬝ nn u ⬝ cv w) (on (o ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- **The program on the visitor of the end**: the visit `t` to the second store goes on, with other arguments after it. -/
theorem leave (R t : Term) (r : List Term) : ∃ r', Hd 135 (on (cl ⬝ cv (wk (S ⬝ F2) R) ⬝ t) r) (on t r') := by
  have h : ∃ l, Hd 135 (cl ⬝ cv (wk (S ⬝ F2) R) ⬝ t) (on t l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The steps of `Lp.go` and `Lp.first`, which are others for the first pair. -/
def gx : Nat → Nat | 0 => 43 | _ + 1 => 48
def fx : Nat → Nat | 0 => 5 | _ + 1 => 10
/-- A pair of the loop starts the round. -/
theorem Lp.go {Z y q : Term} {j : Nat} (h : Lp Z j y q) (o : Term) (r : List Term) : ∃ r', Hd (gx j) (on (q ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  cases h with
  | nil => exact go_hl _ _ o r
  | cons t u _ => exact go_nw _ t _ u o r
/-- **The first side gets every visitor that calls its first argument.** -/
theorem Lp.first {Z y q : Term} {j : Nat} (h : Lp Z j y q) {κ : Nat} {V : Term} (hV : Pk κ V) (r : List Term) : ∃ r', Hd (fx j + κ) (on (q ⬝ V) r) (on (y ⬝ V) r') := by
  cases h with
  | nil => exact hV.hold _ _ r
  | cons t u _ => exact first_all hV _ _ _ r
/-- **The second side gets every visitor `cv w`**, through all the pairs inside. -/
theorem Lp.second {Z y q : Term} {j : Nat} (h : Lp Z j y q) (w : Term) : ∀ r, ∃ r', Hd (10 + 78 * j) (on (q ⬝ cv w) r) (on (Z ⬝ cv w) r') := by
  induction h with
  | nil Y => exact hl_second Y Z w
  | cons t u _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := nw_second _ t _ u w r
    obtain ⟨r₂, h2⟩ := ih r₁
    exact ⟨r₂, (h1.trans h2).cast (by omega)⟩
/-- From the call of the program to the first store. -/
theorem Lp.down {Z y q : Term} {j : Nat} (h : Lp Z j y q) (t : Term) (r : List Term) : ∃ r', Hd (21 + gx j + fx j) (on (cl ⬝ zv q ⬝ t) r) (on (y ⬝ vk qf (oo q t)) r') := by
  obtain ⟨r₁, h1⟩ := call q t r
  obtain ⟨r₂, h2⟩ := h.go (oo q t) r₁
  obtain ⟨r₃, h3⟩ := holder q t (vk qf (oo q t)) r₂
  obtain ⟨r₄, h4⟩ := h.first (pk_vb _ : Pk 4 (vk qf (oo q t))) r₃
  exact ⟨r₄, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-! ## The rounds and the end -/

/-- **One round**: a letter is taken off the first store, and the second side `Z`, any term, gets the visitor with the new pair. -/
theorem round {Z e C y q : Term} {j w f : Nat} (hy : Ln (ba e C) w f y) (h : Lp Z j (mu y) q) (t : Term) (r : List Term) : ∃ q' r', Lp Z (j + 1) y q' ∧
    Hd (264 + w + f + 78 * j + gx j + fx j) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨u, r₂, h2⟩ := at_letter hy (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := back q t y u r₂
  obtain ⟨r₄, h4⟩ := h.second (S ⬝ nw q t y u) r₃
  exact ⟨_, r₄, .cons t u h, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
/-- **The first store is empty**: the program `ce E` in its base sends a visitor that holds `E` to the second side. -/
theorem finish {Z e E q : Term} {j : Nat} (h : Lp Z j (ba e (ce E)) q) (t : Term) (r : List Term) : ∃ R r',
    Hd (149 + 78 * j + gx j + fx j) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨r₂, h2⟩ := base_rule e (ce E) (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := at_base qf _ (ce E) _ _ r₂
  obtain ⟨r₄, h4⟩ := enter E _ _ r₃
  obtain ⟨r₅, h5⟩ := again (oo q t) _ _ r₄
  obtain ⟨r₆, h6⟩ := holder q t _ r₅
  obtain ⟨r₇, h7⟩ := h.second _ r₆
  exact ⟨_, r₇, (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)).cast (by omega)⟩
/-- **The end program `S F2` on the second store**: one letter comes off, and the program of its base gets the rest in a packet. -/
theorem deliver (e CD R : Term) (k : Nat) (r : List Term) : ∃ N w f a o u r', Ms (ba e CD) k w f a o N ∧
    Hd (156 + 104 * k) (on (mus (ba e CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) r) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter (nu_mus (ba e CD) k).ln (cv (wk (S ⬝ F2) R)) r
  obtain ⟨r₂, h2⟩ := ck_read (S ⬝ F2) R (mus (ba e CD) k) u r₁
  have h3 : ∀ a N, Hd 1 (S ⬝ F2 ⬝ a ⬝ N) (F2 ⬝ N ⬝ (a ⬝ N)) := fun _ _ => .of_runH rfl
  have hN : Ms (ba e CD) k (46 * k) (6 * k) 1 0 (re (mus (ba e CD) k) (cv (wk (S ⬝ F2) R)) u) := .hold _ (ms_mus _ k)
  obtain ⟨u', r₃, h4⟩ := report (Nu.zero _) false hN (_ :: r₂)
  exact ⟨_, _, _, _, _, u', r₃, hN, (((h1.trans h2).trans ((h3 _ _).apps r₂)).trans h4).cast (by simp only [Bool.false_eq_true, if_false]; omega)⟩

/-- The program in the base of the first store. -/
def cy : Term := ce (S ⬝ F2)
/-- The steps from a call with `m` letters on the first store, after `j` rounds. -/
def tl (k : Nat) : Nat → Nat → Nat
  | 0, j => 441 + 104 * k + 78 * j + gx j + fx j
  | m + 1, j => 265 + 52 * m + 78 * j + gx j + fx j + tl k m (j + 1)
theorem tl_later (k : Nat) : ∀ m j, tl k m (j + 1) = 65 * (m * m) + 414 * m + 78 * (m * j) + 577 + 78 * j + 104 * k
  | 0, j => by simp only [tl, gx, fx]; omega
  | m + 1, j => by
    have h := tl_later k m (j + 1)
    simp only [tl, gx, fx, h, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
theorem tl_start (k m : Nat) : 28 + tl k m 0 = 517 + 104 * k + 336 * m + 65 * (m * m) := by
  cases m with
  | zero => simp only [tl, gx, fx]; omega
  | succ m => simp only [tl, tl_later, gx, fx, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_zero]; omega

/-- The second side, with `c` in front of the stack. -/
def sd (c e CD : Term) (k : Nat) : Term := S ⬝ c ⬝ mus (ba e CD) (k + 1)
theorem in_front (c e CD V : Term) (k : Nat) (r : List Term) : Hd 1 (on (sd c e CD k ⬝ V) r) (on (c ⬝ V ⬝ (mus (ba e CD) (k + 1) ⬝ V)) r) := (Hd.of_runH rfl : Hd 1 (sd c e CD k ⬝ V) (c ⬝ V ⬝ (mus (ba e CD) (k + 1) ⬝ V))).apps r
/-- From a call to the end. -/
theorem runs (e e' CD : Term) (k : Nat) : ∀ (m j : Nat) {q : Term}, Lp (sd cl e' CD k) j (mus (ba e cy) m) q → ∀ t r, ∃ N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Hd (tl k m j) (on (cl ⬝ zv q ⬝ t) r) (on (CD ⬝ pk2 N u) r')
  | 0, j, q, h, t, r => by
    obtain ⟨R, r₁, h1⟩ := finish h t r
    obtain ⟨r₂, h2⟩ := leave R (mus (ba e' CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) r₁
    obtain ⟨N, w, f, a, o, u, r₃, hN, h3⟩ := deliver e' CD R k r₂
    exact ⟨N, w, f, a, o, u, r₃, hN, (((h1.trans (in_front cl e' CD _ k r₁)).trans h2).trans h3).cast (by simp only [tl]; omega)⟩
  | m + 1, j, q, h, t, r => by
    obtain ⟨q', r₁, hq, h1⟩ := round (nu_mus (ba e cy) m).ln h t r
    obtain ⟨N, w, f, a, o, u, r₂, hN, h2⟩ := runs e e' CD k m (j + 1) hq _ r₁
    exact ⟨N, w, f, a, o, u, r₂, hN, ((h1.trans (in_front cl e' CD _ k r₁)).trans h2).cast (by simp only [tl]; omega)⟩

/-- The start: `m` letters on the first store, `k + 1` on the second, and `c` in front of it. -/
def Start (c e e' CD : Term) (m k : Nat) : Term := F1 ⬝ hl (mus (ba e cy) m) (sd c e' CD k)
/-- **THE LOOP WITH ONE WRITTEN PROGRAM**: the `m` letters of the first store are taken off one by one, and then the program `CD` in the base of the second store, any term, gets a packet with a stack of exactly `k` letters. -/
theorem loop (e e' CD : Term) (m k : Nat) (r : List Term) : ∃ N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Hd (516 + 104 * k + 336 * m + 65 * (m * m)) (on (Start cl e e' CD m k) r) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨r₁, h1⟩ := start (hl (mus (ba e cy) m) (sd cl e' CD k)) r
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e cy) m) (sd cl e' CD k) (S ⬝ hl (mus (ba e cy) m) (sd cl e' CD k)) r₁
  obtain ⟨N, w, f, a, o, u, r₃, hN, h3⟩ := runs e e' CD k m 0 (.nil _) _ r₂
  have := tl_start k m
  exact ⟨N, w, f, a, o, u, r₃, hN, (((h1.trans h2).trans (in_front cl e' CD _ k r₂)).trans h3).cast (by omega)⟩

/-! ## The calls -/

/-- The same with the label `K` in front of the second store: one call for each round and one at the end. -/
theorem runs_lab (e e' CD : Term) (k : Nat) : ∀ (m j : Nat) {q : Term}, Lp (sd K e' CD k) j (mus (ba e cy) m) q → ∀ t r, ∃ N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Run cl (m + 1) (tl k m j) (on (cl ⬝ zv q ⬝ t) r) (on (CD ⬝ pk2 N u) r')
  | 0, j, q, h, t, r => by
    obtain ⟨R, r₁, h1⟩ := finish h t r
    obtain ⟨r₂, h2⟩ := leave R (mus (ba e' CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) r₁
    obtain ⟨N, w, f, a, o, u, r₃, hN, h3⟩ := deliver e' CD R k r₂
    have h4 := Run.call (C := cl) (h1.trans (in_front K e' CD _ k r₁)) (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact .hd (h2.trans h3))
    exact ⟨N, w, f, a, o, u, r₃, hN, by rw [show tl k 0 j = 149 + 78 * j + gx j + fx j + 1 + (135 + (156 + 104 * k)) by simp only [tl]; omega]; exact h4⟩
  | m + 1, j, q, h, t, r => by
    obtain ⟨q', r₁, hq, h1⟩ := round (nu_mus (ba e cy) m).ln h t r
    obtain ⟨N, w, f, a, o, u, r₂, hN, h2⟩ := runs_lab e e' CD k m (j + 1) hq _ r₁
    have h4 := Run.call (C := cl) (h1.trans (in_front K e' CD _ k r₁)) (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact h2)
    exact ⟨N, w, f, a, o, u, r₂, hN, by rw [show tl k (m + 1) j = 264 + 46 * m + 6 * m + 78 * j + gx j + fx j + 1 + tl k m (j + 1) by simp only [tl]; omega]; exact h4⟩
/-- **The calls**: with the label in the place of the one written program it is called `m + 2` times before `CD`, after the same number of steps. -/
theorem loop_calls (e e' CD : Term) (m k : Nat) : ∃ N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Run cl (m + 2) (516 + 104 * k + 336 * m + 65 * (m * m)) (Start K e e' CD m k) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨r₁, h1⟩ := start (hl (mus (ba e cy) m) (sd K e' CD k)) []
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e cy) m) (sd K e' CD k) (S ⬝ hl (mus (ba e cy) m) (sd K e' CD k)) r₁
  obtain ⟨N, w, f, a, o, u, r₃, hN, h3⟩ := runs_lab e e' CD k m 0 (.nil _) (mus (ba e' CD) (k + 1) ⬝ zv (hl (mus (ba e cy) m) (sd K e' CD k))) r₂
  have h4 := Run.call (C := cl) ((h1.trans h2).trans (in_front K e' CD _ k r₂)) (ReturnBase.hdK_eq r₂ _) (by rw [unl_on]; exact h3)
  have := tl_start k m
  exact ⟨N, w, f, a, o, u, r₃, hN, by rw [show 516 + 104 * k + 336 * m + 65 * (m * m) = 16 + 10 + 1 + tl k m 0 by omega]; exact h4⟩
/-- **There are no others**: with the atom `I` for `CD` no run has more calls. -/
theorem calls_all (e e' : Term) (m k : Nat) {q n : Nat} {v : Term} (h : Run cl q n (Start K e e' I m k) v) : q ≤ m + 2 ∧ n ≤ 516 + 104 * k + 336 * m + 65 * (m * m) := by
  obtain ⟨N, _, _, _, _, u, r, _, h1⟩ := loop_calls e e' I m k
  exact h1.stuck (ReturnBase.hdS_eq r (I ⬝ pk2 N u)) (ReturnBase.hdK_eq r (I ⬝ pk2 N u)) h

theorem mus_size (b : Term) : ∀ m, TransferLoop.sz (mus b m) = 33 * m + TransferLoop.sz b
  | 0 => (Nat.zero_add _).symm
  | m + 1 => by show TransferLoop.sz (mu (mus b m)) = _; rw [StackTable.mu_size, mus_size b m]; omega
theorem mus_pure {b : Term} (h : PureS b) : ∀ m, PureS (mus b m)
  | 0 => h
  | m + 1 => by
    have := mus_pure h m
    show PureS (mu (mus b m))
    repeat first | exact this | constructor
/-- The start is closed and pure if `CD` is. -/
theorem start_closed {CD : Term} (h : PureS CD) (m k : Nat) : PureS (Start cl S S CD m k) ∧ TransferLoop.sz (Start cl S S CD m k) = 182 + 33 * m + 33 * k + TransferLoop.sz CD := by
  constructor
  · have h1 : PureS (mus (ba S cy) m) := mus_pure (by repeat constructor) m
    have h2 : PureS (mus (ba S CD) (k + 1)) := mus_pure (by repeat first | exact h | constructor) _
    have h3 := cl_closed.1
    show PureS (F1 ⬝ (S ⬝ (T3 ⬝ _) ⬝ (S ⬝ cl ⬝ _)))
    exact .app (by repeat constructor) (.app (.app .S (.app (by repeat constructor) h1)) (.app (.app .S h3) h2))
  · have h1 : TransferLoop.sz (ba S cy) = TransferLoop.sz (ba S S) + 42 := rfl
    have h2 : TransferLoop.sz (ba S CD) = 11 + TransferLoop.sz CD := by simp only [ba, U, J, TransferLoop.sz]; omega
    have h3 : TransferLoop.sz (Start cl S S CD m k) = 17 + (1 + (4 + TransferLoop.sz (mus (ba S cy) m)) + (1 + 61 + TransferLoop.sz (mus (ba S CD) (k + 1)))) := rfl
    have h4 : TransferLoop.sz (ba S S) = 12 := rfl
    rw [h3, mus_size, mus_size, h1, h2, h4]; omega

/-! ## The second store during the rounds, and after them -/

/-- **Letter by letter**: after `i` calls of the one written program the first side has `m` of its `m + i` letters, and the second side is the same term. -/
theorem called (e e' CD : Term) (k m : Nat) : ∀ (i j : Nat) {q : Term}, Lp (sd K e' CD k) j (mus (ba e cy) (m + i)) q → ∀ t r, ∃ n q' t' r',
    Lp (sd K e' CD k) (j + i) (mus (ba e cy) m) q' ∧ Run cl i n (on (K ⬝ zv q ⬝ t) r) (on (K ⬝ zv q' ⬝ t') r')
  | 0, j, q, h, t, r => ⟨0, q, t, r, h, .hd (.refl _)⟩
  | i + 1, j, q, h, t, r => by
    obtain ⟨q₁, r₁, hq, h1⟩ := round (nu_mus (ba e cy) (m + i)).ln h t r
    obtain ⟨n, q', t', r', h2, h3⟩ := called e e' CD k m i (j + 1) hq _ r₁
    exact ⟨_, q', t', r', by rw [show j + (i + 1) = j + 1 + i by omega]; exact h2,
      .call (.refl _) (ReturnBase.hdK_eq r _) (by rw [unl_on]; exact StackTable.pre (h1.trans (in_front K e' CD _ k r₁)) h3)⟩
/-- The same from the start, which comes to the first call. -/
theorem called_start (e e' CD : Term) (k m i : Nat) : ∃ n q t r, Lp (sd K e' CD k) i (mus (ba e cy) m) q ∧ Run cl i n (Start K e e' CD (m + i) k) (on (K ⬝ zv q ⬝ t) r) := by
  obtain ⟨r₁, h1⟩ := start (hl (mus (ba e cy) (m + i)) (sd K e' CD k)) []
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e cy) (m + i)) (sd K e' CD k) (S ⬝ hl (mus (ba e cy) (m + i)) (sd K e' CD k)) r₁
  obtain ⟨n, q, t, r, hq, h3⟩ := called e e' CD k m i 0 (.nil _) (mus (ba e' CD) (k + 1) ⬝ zv (hl (mus (ba e cy) (m + i)) (sd K e' CD k))) r₂
  exact ⟨_, q, t, r, (Nat.zero_add i) ▸ hq, StackTable.pre ((h1.trans h2).trans (in_front K e' CD _ k r₂)) h3⟩

/-- **The call number `i + 1`**: from the start with `m + i` letters there are `i` calls before it; then the visitor holds a pair with `m` letters on the first side, and the second argument is literally the second store with this visitor. -/
theorem called_lit (e e' CD : Term) (k m i : Nat) : ∃ n q r, Lp (sd K e' CD k) i (mus (ba e cy) m) q ∧
    Run cl i n (Start K e e' CD (m + i) k) (on (K ⬝ zv q ⬝ (mus (ba e' CD) (k + 1) ⬝ zv q)) r) := by
  have go : ∀ (i j : Nat) {q : Term}, Lp (sd K e' CD k) j (mus (ba e cy) (m + i)) q → ∀ r, ∃ n q' r', Lp (sd K e' CD k) (j + i) (mus (ba e cy) m) q' ∧
      Run cl i n (on (K ⬝ zv q ⬝ (mus (ba e' CD) (k + 1) ⬝ zv q)) r) (on (K ⬝ zv q' ⬝ (mus (ba e' CD) (k + 1) ⬝ zv q')) r') := by
    intro i
    induction i with
    | zero => exact fun j q h r => ⟨0, q, r, h, .hd (.refl _)⟩
    | succ i ih =>
      intro j q h r
      obtain ⟨q₁, r₁, hq, h1⟩ := round (nu_mus (ba e cy) (m + i)).ln h (mus (ba e' CD) (k + 1) ⬝ zv q) r
      obtain ⟨n, q', r', h2, h3⟩ := ih (j + 1) hq r₁
      exact ⟨_, q', r', by rw [show j + (i + 1) = j + 1 + i by omega]; exact h2,
        .call (.refl _) (ReturnBase.hdK_eq r _) (by rw [unl_on]; exact StackTable.pre (h1.trans (in_front K e' CD _ k r₁)) h3)⟩
  obtain ⟨r₁, h1⟩ := start (hl (mus (ba e cy) (m + i)) (sd K e' CD k)) []
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e cy) (m + i)) (sd K e' CD k) (S ⬝ hl (mus (ba e cy) (m + i)) (sd K e' CD k)) r₁
  obtain ⟨n, q, r, hq, h3⟩ := go i 0 (.nil _) r₂
  exact ⟨_, q, r, (Nat.zero_add i) ▸ hq, StackTable.pre ((h1.trans h2).trans (in_front K e' CD _ k r₂)) h3⟩
/-- A pair of the loop is a pair in the sense of `LastingPair`. -/
theorem Lp.pair {Z y q : Term} {j : Nat} (h : Lp Z j y q) : LastingPair.Pair y Z q :=
  ⟨fun hV r => let ⟨r', h1⟩ := h.first hV r; ⟨_, r', h1⟩, fun w r => let ⟨r', h1⟩ := h.second w r; ⟨_, r', h1⟩⟩
/-- A stack of letters has one count. -/
theorem mus_inj {b : Term} {m m' : Nat} (h : mus b m = mus b m') : m = m' := by
  have := congrArg TransferLoop.sz h
  rw [mus_size, mus_size] at this; omega
/-- Two runs that end where no step is possible end at the same term. -/
theorem same_end {n n' : Nat} {t v v' : Term} (h : Hd n t v) (h' : Hd n' t v') (hs : hdS v = false) (hs' : hdS v' = false) : v = v' := by
  obtain rfl := Nat.le_antisymm (hd_le h h' hs') (hd_le h' h hs)
  exact hd_same h h'
/-- The first two arguments of the head `K`. -/
def two : Term → Term × Term
  | .app (.app .K x) y => (x, y)
  | .app f _ => two f
  | t => (t, t)
theorem two_on (x y : Term) : ∀ (l : List Term) (t : Term), two t = (x, y) → (∃ a b, t = a ⬝ b ∧ a ≠ K ∧ ∀ z, a ≠ K ⬝ z) ∨ t = K ⬝ x ⬝ y → two (on t l) = (x, y) := by
  intro l
  induction l with
  | nil => intro t h _; exact h
  | cons z l ih =>
    intro t h ht
    have hne : t ≠ K ∧ ∀ w, t ≠ K ⬝ w := by
      rcases ht with ⟨a, b, rfl, h1, h2⟩ | rfl
      · exact ⟨(nomatch ·), fun w e => h1 (by injection e)⟩
      · exact ⟨(nomatch ·), fun w e => by injection e with e _; cases e⟩
    refine ih (t ⬝ z) ?_ (.inl ⟨t, z, rfl, hne⟩)
    rw [two]
    · exact h
    · intro w e; exact hne.2 w e
theorem two_K (x y : Term) (l : List Term) : two (on (K ⬝ x ⬝ y) l) = (x, y) := two_on x y l _ rfl (.inr rfl)

/-- A letter calls the atom of the reader on the store below it. -/
theorem reads_letter (e C : Term) (m : Nat) (r : List Term) : ∃ n u l, Hd n (on (mus (ba e C) (m + 1) ⬝ nn K) r) (on (K ⬝ nn u ⬝ StackTable.hm (mus (ba e C) m) (nn u) K) l) := by
  obtain ⟨u, r₁, h1⟩ := at_letter (nu_mus (ba e C) m).ln (nn K) r
  obtain ⟨r₂, h2⟩ := StackTable.mu_read (mus (ba e C) m) K u r₁
  exact ⟨_, u, r₂, h1.trans h2⟩
set_option maxRecDepth 20000 in
/-- The bare base with `cy` in it calls that atom on something else. -/
theorem reads_base (e : Term) (r : List Term) : ∃ a b l, Hd 108 (on (ba e cy ⬝ nn K) r) (on (K ⬝ (S ⬝ a) ⬝ b) l) ∧ a ≠ S := by
  have h : ∃ a1 a2 b l, Hd 108 (ba e cy ⬝ nn K) (on (K ⬝ (S ⬝ (a1 ⬝ a2)) ⬝ b) l) := ⟨_, _, _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨a1, a2, b, l, h⟩ := h
  exact ⟨a1 ⬝ a2, b, l ++ r, over h r, (nomatch ·)⟩
/-- **The first side of a pair has one count**: on the base of this loop the number of letters is determined by the pair. -/
theorem pair_unique {e Z Z' q : Term} {m m' : Nat} (h : LastingPair.Pair (mus (ba e cy) m) Z q) (h' : LastingPair.Pair (mus (ba e cy) m') Z' q) : m = m' := by
  obtain ⟨_, r, h1⟩ := h.first (FirstReader.pk_nn K) []
  obtain ⟨_, r', h1'⟩ := h'.first (FirstReader.pk_nn K) []
  have ks : ∀ x y l, hdS (on (K ⬝ x ⬝ y) l) = false := fun x y l => ReturnBase.hdS_eq l _
  cases m with
  | zero =>
    cases m' with
    | zero => rfl
    | succ m' =>
      obtain ⟨a, b, l, h2, _⟩ := reads_base e r
      obtain ⟨_, u, l', h2'⟩ := reads_letter e cy m' r'
      have := congrArg two (same_end (h1.trans h2) (h1'.trans h2') (ks _ _ _) (ks _ _ _))
      rw [two_K, two_K] at this; cases this
  | succ m =>
    obtain ⟨_, u, l, h2⟩ := reads_letter e cy m r
    cases m' with
    | zero =>
      obtain ⟨a, b, l', h2', _⟩ := reads_base e r'
      have := congrArg two (same_end (h1.trans h2) (h1'.trans h2') (ks _ _ _) (ks _ _ _))
      rw [two_K, two_K] at this; cases this
    | succ m' =>
      obtain ⟨_, u', l', h2'⟩ := reads_letter e cy m' r'
      have := congrArg two (same_end (h1.trans h2) (h1'.trans h2') (ks _ _ _) (ks _ _ _))
      rw [two_K, two_K] at this
      have h3 := (Prod.mk.inj this).2
      simp only [StackTable.hm, Term.app.injEq, true_and] at h3
      rw [mus_inj h3.1]

theorem ms_notSX {e C X : Term} {m w f j o : Nat} (h : Ms (ba e C) m w f j o (S ⬝ X)) : False := by
  generalize hN : S ⬝ X = N at h
  cases h with
  | base => simp [ba, U] at hN
  | push _ => simp [mu] at hN
  | pack _ _ => simp [hq] at hN
  | hold _ _ => simp [hl] at hN
  | rest _ _ => simp at hN
/-- **One count, whatever the base holds**: a term that is in the class over two bases has the same number of letters over both. -/
theorem ms_unique2 {e C N : Term} {m w f j o : Nat} (h : Ms (ba e C) m w f j o N) : ∀ {e' C' m' w' f' j' o'}, Ms (ba e' C') m' w' f' j' o' N → m = m' := by
  induction h with
  | base =>
    intro e' C' m' _ _ _ _ h'
    have key : ∀ {N m' w' f' j' o'}, Ms (ba e' C') m' w' f' j' o' N → ba e C = N → 0 = m' := by
      intro N m' w' f' j' o' h' hN
      cases h' with
      | base => rfl
      | push _ => simp [ba, U, mu, J, F1] at hN
      | pack _ _ => simp [ba, U, hq] at hN
      | hold _ _ => simp [ba, U, hl, T3, J] at hN
      | rest _ h1 => simp only [ba, U, Term.app.injEq, true_and] at hN; rw [← hN.1] at h1; exact (ms_notSX h1).elim
    exact key h' rfl
  | @push m w f j o N _ ih =>
    intro e' C' m' _ _ _ _ h'
    generalize hN : mu N = N' at h'
    cases h' with
    | base => simp [ba, U, mu, J, F1] at hN
    | push h1 => simp [mu, fm, J] at hN; subst hN; rw [ih h1]
    | pack _ _ => simp [mu, hq] at hN
    | hold _ _ => simp [mu, hl, T3] at hN
    | rest _ h1 => simp [mu] at hN; exact (ms_notSX (hN.1 ▸ h1)).elim
  | @pack u m w f j o N _ ih =>
    intro e' C' m' _ _ _ _ h'
    generalize hN : hq N u = N' at h'
    cases h' with
    | base => simp [ba, U, hq] at hN
    | push _ => simp [mu, hq] at hN
    | pack _ h1 => simp [hq] at hN; obtain ⟨rfl, _⟩ := hN; exact ih h1
    | hold _ _ => simp [hq, hl] at hN
    | rest _ _ => simp [hq] at hN
  | @hold X m w f j o N _ ih =>
    intro e' C' m' _ _ _ _ h'
    generalize hN : hl N X = N' at h'
    cases h' with
    | base => simp [ba, U, hl, T3, J] at hN
    | push _ => simp [mu, hl, T3] at hN
    | pack _ _ => simp [hq, hl] at hN
    | hold _ h1 => simp [hl] at hN; obtain ⟨rfl, _⟩ := hN; exact ih h1
    | rest _ h1 =>
      simp [hl, T3] at hN
      obtain ⟨rfl, _⟩ := hN
      generalize hM : S ⬝ (S ⬝ (S ⬝ S)) ⬝ N = M at h1
      cases h1 with
      | base => simp [ba, U, J] at hM
      | push _ => simp [mu, F1, U] at hM
      | pack _ _ => simp [hq] at hM
      | hold _ _ => simp [hl, T3] at hM
      | rest _ h2 => simp at hM; exact (ms_notSX (hM.1 ▸ h2)).elim
  | @rest n m w f j o N h0 ih =>
    intro e' C' m' _ _ _ _ h'
    generalize hN : S ⬝ N ⬝ n = N' at h'
    cases h' with
    | base => simp [ba, U] at hN; exact (ms_notSX (hN.1 ▸ h0)).elim
    | push _ => simp [mu] at hN; exact (ms_notSX (hN.1 ▸ h0)).elim
    | pack _ _ => simp [hq] at hN
    | hold _ h1 =>
      simp [hl, T3] at hN
      obtain ⟨rfl, _⟩ := hN
      generalize hM : S ⬝ (S ⬝ (S ⬝ S)) ⬝ _ = M at h0
      cases h0 with
      | base => simp [ba, U, J] at hM
      | push _ => simp [mu, F1, U] at hM
      | pack _ _ => simp [hq] at hM
      | hold _ _ => simp [hl, T3] at hM
      | rest _ h2 => simp at hM; exact (ms_notSX (hM.1 ▸ h2)).elim
    | rest _ h1 => simp at hN; obtain ⟨rfl, _⟩ := hN; exact ih h1
/-- **The store handed over has one count**: on a base the number of letters in `Ms` is determined by the term. -/
theorem ms_unique {e C N : Term} {m w f j o : Nat} (h : Ms (ba e C) m w f j o N) : ∀ {m' w' f' j' o'}, Ms (ba e C) m' w' f' j' o' N → m = m' := fun h' => ms_unique2 h h'
/-- **It can be used**: with a table of `FirstReader` in the place of `CD` the run comes to the exit `E`.  The proof goes through the `k` letters; the statement does not count them. -/
theorem then_table (e e' E : Term) (t : Bool → Bool) (m k : Nat) : ∃ n a r', Hd n (Start cl e e' (ta t E) m k) (on (E ⬝ a) r') := by
  obtain ⟨N, w, f, a, o, u, r₁, hN, h1⟩ := loop e e' (ta t E) m k []
  obtain ⟨h', r₂, hh, h2⟩ := answer (Nu.zero _) (LQ (Fs (t false))) (LQ (Fs (t true))) E false hN u r₁
  simp only [Bool.false_eq_true, if_false] at h2
  cases k with
  | zero =>
    obtain ⟨v, r₃, h3⟩ := pop_empty hh _ r₂
    obtain ⟨r₄, h4⟩ := StackTable.on_empty _ _ E v (_ :: r₃)
    exact ⟨_, _, r₄, ((h1.trans h2).trans h3).trans h4⟩
  | succ k =>
    obtain ⟨_, _, _, _, _, _, h3⟩ := pop (Nu.zero _) hh
    obtain ⟨N₁, r₃, hN₁, h3⟩ := h3 (Fs (t false)) r₂
    obtain ⟨_, _, _, _, _, N₂, r₄, _, hN₂, h4⟩ := FirstReader.rounds (Nu.zero _) k (t false) (m := 0) (by rw [Nat.zero_add]; exact hN₁) r₃
    obtain ⟨h'', r₅, hh', h5⟩ := FirstReader.call (Nu.zero _) _ hN₂ r₄
    rw [FirstReader.ta_act] at h5
    obtain ⟨v, r₆, h6⟩ := pop_empty hh' _ r₅
    obtain ⟨r₇, h7⟩ := StackTable.on_empty _ _ E v (_ :: r₆)
    exact ⟨_, _, r₇, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
theorem bare_runs (e e' CD : Term) : ∀ (m j : Nat) {q : Term}, Lp (S ⬝ cl ⬝ ba e' CD) j (mus (ba e cy) m) q → ∀ t r, ∃ n u r', Hd n (on (cl ⬝ zv q ⬝ t) r) (on (CD ⬝ nn u) r')
  | 0, j, q, h, t, r => by
    obtain ⟨R, r₁, h1⟩ := finish h t r
    have h0 : Hd 1 (on (S ⬝ cl ⬝ ba e' CD ⬝ cv (wk (S ⬝ F2) R)) r₁) (on (cl ⬝ cv (wk (S ⬝ F2) R) ⬝ (ba e' CD ⬝ cv (wk (S ⬝ F2) R))) r₁) := (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ ba e' CD ⬝ cv (wk (S ⬝ F2) R)) (cl ⬝ cv (wk (S ⬝ F2) R) ⬝ (ba e' CD ⬝ cv (wk (S ⬝ F2) R)))).apps r₁
    obtain ⟨r₂, h2⟩ := leave R (ba e' CD ⬝ cv (wk (S ⬝ F2) R)) r₁
    obtain ⟨r₃, h3⟩ := base_rule e' CD (cv (wk (S ⬝ F2) R)) r₂
    obtain ⟨r₄, h4⟩ := cv_picks _ _ _ r₃
    exact ⟨_, _, _ :: r₄, (((h1.trans h0).trans h2).trans h3).trans h4⟩
  | m + 1, j, q, h, t, r => by
    obtain ⟨q', r₁, hq, h1⟩ := round (nu_mus (ba e cy) m).ln h t r
    have h0 : Hd 1 (on (S ⬝ cl ⬝ ba e' CD ⬝ zv q') r₁) (on (cl ⬝ zv q' ⬝ (ba e' CD ⬝ zv q')) r₁) := (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ ba e' CD ⬝ zv q') (cl ⬝ zv q' ⬝ (ba e' CD ⬝ zv q'))).apps r₁
    obtain ⟨_, u, r₂, h2⟩ := bare_runs e e' CD m (j + 1) hq _ r₁
    exact ⟨_, u, r₂, (h1.trans h0).trans h2⟩
/-- **With an empty second store** the loop runs as before, but at the end `CD` is called on `S S u` and not on a packet. -/
theorem bare_loop (e e' CD : Term) (m : Nat) : ∃ n u r', Hd n (F1 ⬝ hl (mus (ba e cy) m) (S ⬝ cl ⬝ ba e' CD)) (on (CD ⬝ nn u) r') := by
  obtain ⟨r₁, h1⟩ := start (hl (mus (ba e cy) m) (S ⬝ cl ⬝ ba e' CD)) []
  obtain ⟨r₂, h2⟩ := hl_second (mus (ba e cy) m) (S ⬝ cl ⬝ ba e' CD) (S ⬝ hl (mus (ba e cy) m) (S ⬝ cl ⬝ ba e' CD)) r₁
  have h0 : ∀ V, Hd 1 (on (S ⬝ cl ⬝ ba e' CD ⬝ V) r₂) (on (cl ⬝ V ⬝ (ba e' CD ⬝ V)) r₂) := fun V => (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ ba e' CD ⬝ V) (cl ⬝ V ⬝ (ba e' CD ⬝ V))).apps r₂
  obtain ⟨_, u, r₃, h3⟩ := bare_runs e e' CD m 0 (.nil _) _ r₂
  exact ⟨_, u, r₃, ((h1.trans h2).trans (h0 _)).trans h3⟩
end ReusedLoop
