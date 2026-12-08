import Ski.EndOfPass
open Term HnfS

/-!
# One written program runs the loop, and both stores are kept (UNIV-P4-FEEDBACK §163)

Notes: `notes/UNIV-P4-FEEDBACK.md` §163; `notes/checks/univ/fb207_reuse.py`.  The machine and the rules of one round are a reviewer's; the induction, the end, the exact steps and the calls are new here.

In `LastingPair` each round is a program of its own, and a trip through the base of the first store loses the second (`packet_loses`).  Here the program stands **in front of the second store**.

* **The place** of the program `cl`, 61 leaves: the second side of the pair is `S cl D`, and `S cl D V` is `cl V (D V)` after one step.  Every round visits the second side, so every round calls `cl`, on the visitor `V`.
* **The visitor holds the whole pair.**  `F1 q` starts `q` on `zv q = S (T3 (S q))`.  From it `cl` takes `q` out (`call`) and starts the next round on it.
* **The pairs of the loop** (`Lp`): the first is `hl Y Z`, and each round puts the new one around the old.  They give visitors of the first kind to the first store (`Lp.first`), and every visitor `cv w` to the second side `Z` (`Lp.second`), in `10 + 78 j` steps after `j` rounds.
* **A round** (`round`) takes one letter off the first store and calls what is in front of the second.
* **The end** (`finish`, `leave`).  In the base of the first store is `cy = ce (S F2)`.  When no letter is left it sends a visitor to the second side; `cl` is called once more and, as this visitor holds `S F2`, lets the visit to `D` go on.  `S F2` takes one letter off `D` and launches the rest.
* **The machine** (`loop`).  From two literal stacks, `m` letters on the first and `k + 1` on the second, the run comes to the program `CD` in the base of the second, any term, on a packet with a stack of `k` letters, in the class `FirstReader.Ms`, after `516 + 104 k + 336 m + 65 m²` steps, for all `m` and `k`.
* **The program is written once** (`loop_calls`, `calls_all`).  With a label in its place it is called `m + 2` times on the way, once for each letter, once more to find the first store empty, and once at the end; with the atom `I` for `CD` there are no more calls.

**What this is not.**
* **The second store is never changed** during the rounds.  It is visited, not written: no letter goes from one store to the other, so there is no transfer.
* **There is one state.**
* **One pass.**  The program `cy` in the base of the first store, and `CD`, are other texts than `cl`.  That `CD` can start another pass is not shown here.
* The one letter that is taken off `D` at the end is not a count; with an empty second store the end is another (`EndOfPass.end_empty`).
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
open FirstReader (Pk pk_vb hl re vk lk at_letter Ms ms_mus report)
open LastingPair (cv wk ck_read hl_second first_all)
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
end ReusedLoop
