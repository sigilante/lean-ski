import Ski.LastingPair
open Term HnfS

/-!
# A visitor that carries a number (UNIV-P4-FEEDBACK §162)

Notes: `notes/UNIV-P4-FEEDBACK.md` §161, §162; `notes/checks/univ/fb206_carried.py`.  The construction is a reviewer's.

A pop from a pair leaves a shell around the old pair, and a visitor for the second store passes all shells on its way.  Here the shells change the visitor.

* **The visitor** `rv P q` holds the program `P` and a term `q`.  `gl P` starts its argument on it (`gl_launch`, 42 steps).
* **Two kinds of shell** (`sh1`, `sh0`).  On `rv O c` the shell `sh1` sends `rv P (jo (rv O c) h)` to the term `h` inside, a visitor that holds the old one (`sh1_rule`, 107 steps).  The shell `sh0` hands `rv O c` on as it is (`sh0_rule`, 90).  Both give visitors of the first kind to the rest `y` of the first store (`sh1_first`, `sh0_first`).
* **The number** (`Num`, `carried`).  For every word of such shells on `D`, any term, one launch comes to `D` with a visitor that holds the number of shells `sh1`, after 42 steps and 107 or 90 for each shell.
* **It is taken apart by one closed term** (`ul`, 14 leaves; `Num.pop`).  `ul (S S q)`, `q` the number `n + 1`, comes to `P (S S q')` with `q'` the number `n`, in 78 steps.  The number `0` is the term the visitor was launched on, literally.  For given `P` and bottom `t` the number is determined by the term (`num_unique`); every term is `0` above itself.
* **A shell `sh1` is what a pop leaves** (`popped`).  `pn (Q3 (gl P))` on the pair of `mu y` and `D` takes the letter off, and the run comes to `D` with a visitor that holds the number `1`.

**What this is not.**
* **The shells are given.**  No run here makes more than one shell `sh1`: after such a pop the visitor goes down to `D` at once and not on to the next letter.  No loop makes the words of `carried`.  The number that arrives is the count of the shells `sh1` written in the start: it is collected, not computed.
* **The words are not all made by the pops named here.**  In `sh0` the next program is fixed to be `lk R`, so a shell `sh0` directly under a shell `sh1` is not what these pops leave.  Runs of some plain pops and then a counting one do arrive with the number `1` (tested only), through a shell that is not in `Shells`.
* **There is no test for zero.**  On the number `0` the term `ul` runs on into the term the visitor was launched on, and nothing here says where that ends.
* **The number is not a stack of letters `mu`.**  It is read by the visitors of `ul`; nothing says that it can be the first store of a pair, or that it is a number in the sense of `Nu` or `Ln`.
* `D` is any term, so nothing is said about what is done with the visitor there.  There is no transfer, and nothing is said about universality.
-/

namespace CarriedNumber
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb vb hl re vk lk at_letter)
open LastingPair (first_all)

/-- A reader of the first kind that keeps `h` under `S (T3 ·)`. -/
def vn (Q h : Term) : Term := vb (T3 ⬝ Q ⬝ (S ⬝ (T3 ⬝ h)))
/-- Starts its argument on it. -/
def pn (Q : Term) : Term := U T3 (U S (U (T3 ⬝ Q) (U (S ⬝ (T3 ⬝ S)) (U S (S ⬝ (T3 ⬝ S) ⬝ T3)))))
/-- The visitor that carries a number. -/
def rv (P q : Term) : Term := S ⬝ (S ⬝ S ⬝ (T3 ⬝ (S ⬝ S ⬝ P ⬝ (S ⬝ S ⬝ q))))
/-- Starts its argument on it. -/
def gl (P : Term) : Term := U (S ⬝ S) (U (S ⬝ S ⬝ P) (U T3 (U (S ⬝ S) (S ⬝ g ⬝ S))))
/-- How the two arguments after a pop are joined here, by `Q3 G`. -/
def jo (z h : Term) : Term := z ⬝ (S ⬝ (T3 ⬝ h) ⬝ z)
def Q3 (G : Term) : Term := S ⬝ (S ⬝ (S ⬝ G))
/-- The shell that counts. -/
def sh1 (P h y u : Term) : Term := jo (S ⬝ re y (vn (Q3 (gl P)) h) u) h
/-- The shell that does not. -/
def sh0 (R h y u : Term) : Term := T3 ⬝ h ⬝ (S ⬝ re y (vk (S ⬝ (S ⬝ lk R)) h) u)
/-- The visitor that takes the number apart, and the term that launches it. -/
def uz (w : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ S)) ⬝ w)
def ul : Term := S ⬝ (S ⬝ g) ⬝ (S ⬝ (T3 ⬝ (S ⬝ S)))
theorem ul_closed : PureS ul ∧ TransferLoop.sz ul = 14 := ⟨by repeat constructor, rfl⟩

set_option maxRecDepth 8000 in
theorem pn_launch (Q h : Term) (r : List Term) : ∃ r', Hd 43 (on (pn Q ⬝ h) r) (on (h ⬝ vn Q h) r') := by
  have h : ∃ l, Hd 43 (pn Q ⬝ h) (on (h ⬝ vn Q h) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
theorem gl_launch (P h : Term) (r : List Term) : ∃ r', Hd 42 (on (gl P ⬝ h) r) (on (h ⬝ rv P h) r') := by
  have h : ∃ l, Hd 42 (gl P ⬝ h) (on (h ⬝ rv P h) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The two arguments become one term. -/
theorem made (G h z : Term) (r : List Term) : ∃ r', Hd 3 (on (Q3 G ⬝ (S ⬝ (T3 ⬝ h)) ⬝ z) r) (on (G ⬝ jo z h) r') := by
  have h : ∃ l, Hd 3 (Q3 G ⬝ (S ⬝ (T3 ⬝ h)) ⬝ z) (on (G ⬝ jo z h) l) := ⟨[_], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- The read of a letter `mu y`. -/
theorem vn_read (Q h y u : Term) (r : List Term) : ∃ r', Hd 78 (on (vn Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vn Q h ⬝ nn u))) r) (on (Q ⬝ (S ⬝ (T3 ⬝ h)) ⬝ (S ⬝ re y (vn Q h) u)) r') := by
  have h : ∃ l, Hd 78 (vn Q h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vn Q h ⬝ nn u))) (on (Q ⬝ (S ⬝ (T3 ⬝ h)) ⬝ (S ⬝ re y (vn Q h) u)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- Visitors of the first kind go to the rest of the first store. -/
theorem sh1_first {κ : Nat} {V : Term} (hV : Pk κ V) (P h y u : Term) (r : List Term) : ∃ r', Hd (6 + κ) (on (sh1 P h y u ⬝ V) r) (on (y ⬝ V) r') := by
  have h1 : ∃ a b c, Hd 6 (sh1 P h y u ⬝ V) (V ⬝ (y ⬝ V) ⬝ a ⬝ b ⬝ c) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, h1⟩ := h1
  obtain ⟨r₁, h2⟩ := hV (y ⬝ V) a (b :: c :: r)
  exact ⟨r₁, (h1.apps r).trans h2⟩
theorem sh0_first {κ : Nat} {V : Term} (hV : Pk κ V) (R h y u : Term) (r : List Term) : ∃ r', Hd (10 + κ) (on (sh0 R h y u ⬝ V) r) (on (y ⬝ V) r') := first_all hV h y _ r
set_option maxRecDepth 8000 in
/-- **The shell puts the visitor into a new one.** -/
theorem sh1_rule (P h y u O c : Term) (r : List Term) : ∃ r', Hd 107 (on (sh1 P h y u ⬝ rv O c) r) (on (h ⬝ rv P (jo (rv O c) h)) r') := by
  have h : ∃ l, Hd 107 (sh1 P h y u ⬝ rv O c) (on (h ⬝ rv P (jo (rv O c) h)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- **The other shell hands it on.** -/
theorem sh0_rule (R h y u O c : Term) (r : List Term) : ∃ r', Hd 90 (on (sh0 R h y u ⬝ rv O c) r) (on (h ⬝ rv O c) r') := by
  have h : ∃ l, Hd 90 (sh0 R h y u ⬝ rv O c) (on (h ⬝ rv O c) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The pair at the start gives it to the second side. -/
theorem hl_rv (Y D P q : Term) (r : List Term) : ∃ r', Hd 8 (on (hl Y D ⬝ rv P q) r) (on (D ⬝ rv P q) r') := by
  have h : ∃ l, Hd 8 (hl Y D ⬝ rv P q) (on (D ⬝ rv P q) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
theorem up (P q h w : Term) (r : List Term) : ∃ r', Hd 53 (on (jo (rv P q) h ⬝ uz w) r) (on (P ⬝ (S ⬝ S ⬝ q)) r') := by
  have h : ∃ l, Hd 53 (jo (rv P q) h ⬝ uz w) (on (P ⬝ (S ⬝ S ⬝ q)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem ul_rule (q : Term) (r : List Term) : ∃ r', Hd 25 (on (ul ⬝ (S ⬝ S ⬝ q)) r) (on (q ⬝ uz (S ⬝ S ⬝ q)) r') := by
  have h : ∃ l, Hd 25 (ul ⬝ (S ⬝ S ⬝ q)) (on (q ⬝ uz (S ⬝ S ⬝ q)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- `q` is the number `n` above `t`. -/
inductive Num (P t : Term) : Nat → Term → Prop
  | zero : Num P t 0 t
  | succ {n q} (h : Term) : Num P t n q → Num P t (n + 1) (jo (rv P q) h)
/-- The number `0` is `t` itself. -/
theorem Num.is_zero {P t q : Term} (h : Num P t 0 q) : q = t := by cases h; rfl
/-- **One off the number**, by the closed term `ul`; `P`, the program in the visitor, gets the number less one. -/
theorem Num.pop {P t q : Term} {n : Nat} (h : Num P t (n + 1) q) (r : List Term) : ∃ q' r', Num P t n q' ∧ Hd 78 (on (ul ⬝ (S ⬝ S ⬝ q)) r) (on (P ⬝ (S ⬝ S ⬝ q')) r') := by
  cases h with
  | @succ _ q' h hq =>
    obtain ⟨r₁, h1⟩ := ul_rule (jo (rv P q') h) r
    obtain ⟨r₂, h2⟩ := up P q' h _ r₁
    exact ⟨q', r₂, hq, h1.trans h2⟩

/-- Shells on `D`, the outer one first: `true` is `sh1` and `false` is `sh0`.  The rests `y` of the first stores, the `u` and the programs `R` are arbitrary. -/
inductive Shells (P D : Term) : List Bool → Term → Prop
  | nil : Shells P D [] D
  | one {bs h} (y u : Term) : Shells P D bs h → Shells P D (true :: bs) (sh1 P h y u)
  | none {bs h} (R y u : Term) : Shells P D bs h → Shells P D (false :: bs) (sh0 R h y u)
/-- How many count. -/
def ones : List Bool → Nat
  | [] => 0
  | true :: bs => ones bs + 1
  | false :: bs => ones bs
def steps : List Bool → Nat
  | [] => 0
  | true :: bs => 107 + steps bs
  | false :: bs => 90 + steps bs
theorem carry {P D t : Term} {bs : List Bool} {h : Term} (hs : Shells P D bs h) : ∀ {n q}, Num P t n q → ∀ r, ∃ q' r', Num P t (n + ones bs) q' ∧ Hd (steps bs) (on (h ⬝ rv P q) r) (on (D ⬝ rv P q') r') := by
  induction hs with
  | nil => exact fun {n q} hq r => ⟨q, r, hq, .refl _⟩
  | one y u hs ih =>
    intro n q hq r
    obtain ⟨r₁, h1⟩ := sh1_rule P _ y u P q r
    obtain ⟨q', r₂, h2, h3⟩ := ih (.succ _ hq) r₁
    exact ⟨q', r₂, (Nat.add_right_comm n 1 _) ▸ h2, h1.trans h3⟩
  | none R y u hs ih =>
    intro n q hq r
    obtain ⟨r₁, h1⟩ := sh0_rule R _ y u P q r
    obtain ⟨q', r₂, h2, h3⟩ := ih hq r₁
    exact ⟨q', r₂, h2, h1.trans h3⟩
/-- **THE VISITOR CARRIES THE NUMBER**: for every word of shells on `D`, any term, one launch comes to `D` with a visitor that holds the number of shells that count. -/
theorem carried {P D h : Term} {bs : List Bool} (hs : Shells P D bs h) (r : List Term) : ∃ q r', Num P h (ones bs) q ∧ Hd (42 + steps bs) (on (gl P ⬝ h) r) (on (D ⬝ rv P q) r') := by
  obtain ⟨r₁, h1⟩ := gl_launch P h r
  obtain ⟨q, r₂, h2, h3⟩ := carry hs (Num.zero (P := P) (t := h)) r₁
  exact ⟨q, r₂, by rw [Nat.zero_add] at h2; exact h2, h1.trans h3⟩
/-- **A pop makes the shell `sh1`**: from the pair of `mu y` and `D` to `D` on a visitor that holds the number `1`.  `y` is a number on a base. -/
theorem popped {e C y : Term} {w f : Nat} (hy : Ln (ba e C) w f y) (P D : Term) (r : List Term) : ∃ u q r', Num P (sh1 P (hl (mu y) D) y u) 1 q ∧
    Hd (352 + w + f) (on (pn (Q3 (gl P)) ⬝ hl (mu y) D) r) (on (D ⬝ rv P q) r') := by
  obtain ⟨r₁, h1⟩ := pn_launch (Q3 (gl P)) (hl (mu y) D) r
  obtain ⟨r₂, h2⟩ := (pk_vb _ : Pk 4 (vn (Q3 (gl P)) (hl (mu y) D))).hold (mu y) D r₁
  obtain ⟨u, r₃, h3⟩ := at_letter hy (vn (Q3 (gl P)) (hl (mu y) D)) r₂
  obtain ⟨r₄, h4⟩ := vn_read (Q3 (gl P)) (hl (mu y) D) y u r₃
  obtain ⟨r₅, h5⟩ := made (gl P) (hl (mu y) D) (S ⬝ re y (vn (Q3 (gl P)) (hl (mu y) D)) u) r₄
  obtain ⟨q, r₆, hq, h6⟩ := carried (.one y u (.nil (P := P) (D := hl (mu y) D))) r₅
  obtain ⟨r₇, h7⟩ := hl_rv (mu y) D P q r₆
  exact ⟨u, q, r₇, hq, (((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.trans h7)).cast (by simp only [steps]; omega)⟩

/-! ## The number is determined -/

theorem num_size {P t q : Term} {n : Nat} (h : Num P t n q) : TransferLoop.sz t + n ≤ TransferLoop.sz q := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h _ ih => simp only [jo, rv, TransferLoop.sz]; omega
/-- **For given `P` and `t` a term holds at most one number.** -/
theorem num_unique {P t q : Term} {n : Nat} (h : Num P t n q) : ∀ {n'}, Num P t n' q → n = n' := by
  induction h with
  | zero => intro n' h'; have := num_size h'; omega
  | @succ n q h h1 ih =>
    intro n' h'
    generalize hN : jo (rv P q) h = N at h'
    cases h' with
    | zero => have := num_size (Num.succ h h1); rw [hN] at this; omega
    | succ h2 h3 =>
      simp only [jo, rv, Term.app.injEq, true_and] at hN
      obtain ⟨e1, _⟩ := hN
      subst e1
      rw [ih h3]
end CarriedNumber
