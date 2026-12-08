import Ski.LastingPair
open Term HnfS

/-!
# The first store is empty: the end of a pass, and the second store becomes the first (UNIV-P4-FEEDBACK §158, §160)

Notes: `notes/UNIV-P4-FEEDBACK.md` §158, §160; `notes/checks/univ/fb201_cell.py`, `fb203_endpass.py`.  The constructions are two reviewers'; the statements for every pair, and so for the pairs after any number of rounds, are new here.

`LastingPair` takes letters off the first store of a pair.  Here is what happens when there are none left.

* **The program in the base of the first store** is `ce E = S (ck E)`, 22 leaves besides `E`.
* **The end** (`end_pass`, `end_pair`, `end_pair2`).  On a pair whose first store is the bare base `ba e (ce E)` the next round leads to the second store `D`, any term, with a visitor `cv (wk E R)` that reads it.  For the literal pair this takes 192 steps.
* **`E` gets the second store less one letter** (`pass`).  On two stacks with `m` and `k + 1` letters the program `r1 (rs M m)`, for any `M`, takes the `m` letters off and comes to `E` with a rest of the second stack with `k`.  So if that stack has one letter that is not counted, the count is handed over as it is.  Only the program of the rounds depends on `m`, and `r1 (rs M (a + m))`, with `a + m` later rounds after the first, serves `m` as well (`pass_upto`): so every number less than the number of rounds written.
* **If the second store is empty, the program of its own base is called** (`end_empty`, for the round `r1` on an empty first store).  If the first store still has letters, the first round has already left in this way (`LastingPair.empty_second`).
* **The second store becomes the first** (`Pair.swap`, `exchange`).  The new second store is a given term `D'`, written in the start; the old first store does not come back.  `S (S S D') x` is a pair with the first side `x` and the second side `D'`, and it is one closed prefix on `x` if `D'` is closed.  With `E = S (U (S (S S D')) M)` the run goes on with `M` on a pair of the old second stack, less one letter, and `D'`.

**A bottom for the second store that is not a letter** (`cell`, `put_rule`, `cell_first`, `cell_second`).  `put M`, a closed program for closed `M`, puts it on any pair; visitors of the first kind pass, and a visitor `cv w` calls `w`.  It hides what is below from the next such visitor (`cell_hides`).  No theorem here runs a round over it, and it is not shown to be a `Pair`.
The term `cz q` does not (`cz_first`, `cz_second`, `cz_rest`): it answers one visitor `cv w`, and its rest gives the next one to `q`.  No program is known that makes `cz q` from `q`.

**What this is not.**  The programs of the rounds and of successive passes are written out, one inside the other; no code is reused (see `ReusedLoop`).  Nothing is put on the second store during a pass, so there is no transfer.  `E` is not told a state.  Nothing is said about universality.
-/

namespace EndOfPass
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk lk launchk at_letter)
open LastingPair

/-- The program for the base of the first store. -/
def ce (E : Term) : Term := S ⬝ ck E
theorem ce_size (E : Term) : TransferLoop.sz (ce E) = 22 + TransferLoop.sz E := by simp only [ce, ck, U, T3, g, TransferLoop.sz]; omega
/-- At the base a reader `vk` calls the program there; `X` is any term. -/
theorem at_base (Q h C u X : Term) (r : List Term) : ∃ r', Hd 12 (on (vk Q h ⬝ nn u ⬝ (C ⬝ nn u ⬝ X)) r) (on (C ⬝ nn u ⬝ X) r') := by
  have h : ∃ l, Hd 12 (vk Q h ⬝ nn u ⬝ (C ⬝ nn u ⬝ X)) (on (C ⬝ nn u ⬝ X) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The program sends a visitor for the second store into what it gets second. -/
theorem enter (E n R : Term) (r : List Term) : ∃ r', Hd 35 (on (ce E ⬝ n ⬝ R) r) (on (R ⬝ cv (wk E R)) r') := by
  have h : ∃ l, Hd 35 (ce E ⬝ n ⬝ R) (on (R ⬝ cv (wk E R)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- That is the reader of the round, and it gives the visitor to the pair it keeps, -/
theorem back_a (M h u w : Term) (r : List Term) : ∃ r', Hd 78 (on (vk (Qr M) h ⬝ nn u ⬝ cv w) r) (on (h ⬝ cv w) r') := by
  have h : ∃ l, Hd 78 (vk (Qr M) h ⬝ nn u ⬝ cv w) (on (h ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- also in a later round. -/
theorem back_b (M t u w : Term) (r : List Term) : ∃ r', Hd 91 (on (vk (Qr M) (pre ⬝ (S ⬝ S ⬝ t)) ⬝ nn u ⬝ cv w) r) (on (t ⬝ cv w) r') := by
  have h : ∃ l, Hd 91 (vk (Qr M) (pre ⬝ (S ⬝ S ⬝ t)) ⬝ nn u ⬝ cv w) (on (t ⬝ cv w) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The end of a pass**, in full: on the empty first store the round leads to `D`, any term, with a visitor that reads it. -/
theorem end_pass (e E M D : Term) (r : List Term) : ∃ R r', Hd 192 (on (lk (Qr M) ⬝ hl (ba e (ce E)) D) r) (on (D ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := launchk (Qr M) (hl (ba e (ce E)) D) r
  obtain ⟨r₂, h2⟩ := (pk_vb _ : Pk 4 (vk (Qr M) (hl (ba e (ce E)) D))).hold (ba e (ce E)) D r₁
  obtain ⟨r₃, h3⟩ := base_rule e (ce E) (vk (Qr M) (hl (ba e (ce E)) D)) r₂
  obtain ⟨r₄, h4⟩ := at_base (Qr M) _ (ce E) _ _ r₃
  obtain ⟨r₅, h5⟩ := enter E _ _ r₄
  obtain ⟨r₆, h6⟩ := back_a M _ _ _ r₅
  obtain ⟨r₇, h7⟩ := hl_second _ D _ r₆
  exact ⟨_, r₇, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
/-- **The same for every pair** with the bare base as first side, so for the pairs after rounds; `r1 M` is the round. -/
theorem end_pair {e E D t : Term} (ht : Pair (ba e (ce E)) D t) (M : Term) (r : List Term) : ∃ n R r', Hd n (on (r1 M ⬝ t) r) (on (D ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := launchk (Qr M) t r
  obtain ⟨_, r₂, h2⟩ := ht.first (pk_vb _ : Pk 4 (vk (Qr M) t)) r₁
  obtain ⟨r₃, h3⟩ := base_rule e (ce E) (vk (Qr M) t) r₂
  obtain ⟨r₄, h4⟩ := at_base (Qr M) _ (ce E) _ _ r₃
  obtain ⟨r₅, h5⟩ := enter E _ _ r₄
  obtain ⟨r₆, h6⟩ := back_a M _ _ _ r₅
  obtain ⟨_, r₇, h7⟩ := ht.second _ r₆
  exact ⟨_, _, r₇, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
/-- **And for a later round** `r2 M`. -/
theorem end_pair2 {e E D t : Term} (ht : Pair (ba e (ce E)) D t) (M x : Term) (r : List Term) : ∃ n R r', Hd n (on (r2 M ⬝ (S ⬝ S ⬝ t) ⬝ x) r) (on (D ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := pre_launch (Qr M) t (x :: r)
  obtain ⟨_, r₂, h2⟩ := ht.first (pk_vb _ : Pk 4 (vk (Qr M) (LastingPair.pre ⬝ (S ⬝ S ⬝ t)))) r₁
  obtain ⟨r₃, h3⟩ := base_rule e (ce E) (vk (Qr M) (LastingPair.pre ⬝ (S ⬝ S ⬝ t))) r₂
  obtain ⟨r₄, h4⟩ := at_base (Qr M) _ (ce E) _ _ r₃
  obtain ⟨r₅, h5⟩ := enter E _ _ r₄
  obtain ⟨r₆, h6⟩ := back_b M _ _ _ r₅
  obtain ⟨_, r₇, h7⟩ := ht.second _ r₆
  exact ⟨_, _, r₇, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7⟩
/-- At a letter of the second store `E` gets the rest. -/
theorem end_read {e C d : Term} {w f : Nat} (hd : Ln (ba e C) w f d) (E R : Term) (r : List Term) : ∃ u r',
    Hd (94 + w + f) (on (mu d ⬝ cv (wk E R)) r) (on (E ⬝ (S ⬝ S ⬝ R) ⬝ re d (cv (wk E R)) u) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter hd (cv (wk E R)) r
  obtain ⟨r₂, h2⟩ := ck_read E R d u r₁
  exact ⟨u, r₂, (h1.trans h2).cast (by omega)⟩
/-- **If the second store is empty, the program of its own base is called.** -/
theorem end_empty {e E e' C t : Term} (ht : Pair (ba e (ce E)) (ba e' C) t) (M : Term) (r : List Term) : ∃ n u r', Hd n (on (r1 M ⬝ t) r) (on (C ⬝ nn u) r') := by
  obtain ⟨_, R, r₁, h1⟩ := end_pair ht M r
  obtain ⟨r₂, h2⟩ := base_rule e' C (cv (wk E R)) r₁
  obtain ⟨r₃, h3⟩ := cv_picks _ _ _ r₂
  exact ⟨_, _, _ :: r₃, (h1.trans h2).trans h3⟩

theorem rs_last (M : Term) : ∀ j, rs M (j + 1) = rs (r2 M) j
  | 0 => rfl
  | j + 1 => congrArg r2 (rs_last M j)
/-- **A PASS TO ITS END**, on two literal stacks: the `m` letters of the first are taken off, then `E` gets a rest of the second with one letter less.  `M` is any term; the program depends on `m`. -/
theorem pass (e E e' C M : Term) (m k : Nat) (r : List Term) : ∃ n R v u r',
    Hd n (on (r1 (rs M m) ⬝ hl (mus (ba e (ce E)) m) (mus (ba e' C) (k + 1))) r) (on (E ⬝ (S ⬝ S ⬝ R) ⬝ re (mus (ba e' C) k) v u) r') := by
  have hk := (nu_mus (ba e' C) k).ln
  cases m with
  | zero =>
    obtain ⟨_, R, r₁, h1⟩ := end_pair (Pair.hl (ba e (ce E)) (mus (ba e' C) (k + 1))) M r
    obtain ⟨u, r₂, h2⟩ := end_read hk E R r₁
    exact ⟨_, R, _, u, r₂, h1.trans h2⟩
  | succ j =>
    obtain ⟨_, q, v, u, r₁, hq, h1⟩ := rounds (Nu.zero (ba e (ce E))).ln hk (r2 M) j r
    obtain ⟨_, R, r₂, h2⟩ := end_pair2 hq M (re (mus (ba e' C) k) v u) r₁
    obtain ⟨u', r₃, h3⟩ := end_read hk E R r₂
    rw [rs_last]
    exact ⟨_, R, _, u', r₃, (h1.trans h2).trans h3⟩

theorem rs_add (M : Term) (a : Nat) : ∀ m, LastingPair.rs (LastingPair.rs M a) m = LastingPair.rs M (a + m)
  | 0 => rfl
  | m + 1 => congrArg r2 (rs_add M a m)
/-- **More rounds may be written than needed**: here `a + m + 1` are, and `m + 1` are needed, the last one to find the store empty. -/
theorem pass_upto (e E e' C M : Term) (a m k : Nat) (r : List Term) : ∃ n R v u r',
    Hd n (on (r1 (rs M (a + m)) ⬝ hl (mus (ba e (ce E)) m) (mus (ba e' C) (k + 1))) r) (on (E ⬝ (S ⬝ S ⬝ R) ⬝ re (mus (ba e' C) k) v u) r') := by
  rw [← rs_add]; exact pass e E e' C (LastingPair.rs M a) m k r

/-! ## The second store becomes the first -/

theorem swap_second (y D w : Term) (r : List Term) : ∃ r', Hd 8 (on (S ⬝ (S ⬝ S ⬝ D) ⬝ y ⬝ cv w) r) (on (D ⬝ cv w) r') := by
  have h : ∃ l, Hd 8 (S ⬝ (S ⬝ S ⬝ D) ⬝ y ⬝ cv w) (on (D ⬝ cv w) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **`S (S S D) x` is a pair**, if `x` gives the visitors that call their first argument to `y`. -/
theorem Pair.swap {x y : Term} (hx : ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ n r', Hd n (on (x ⬝ V) r) (on (y ⬝ V) r')) (D : Term) : Pair y D (S ⬝ (S ⬝ S ⬝ D) ⬝ x) :=
  ⟨fun {κ V} hV r => by
    have h1 : Hd 3 (S ⬝ (S ⬝ S ⬝ D) ⬝ x ⬝ V) (V ⬝ (x ⬝ V) ⬝ (D ⬝ V ⬝ (x ⬝ V))) := .of_runH rfl
    obtain ⟨r₁, h2⟩ := hV (x ⬝ V) (D ⬝ V ⬝ (x ⬝ V)) r
    obtain ⟨_, r₂, h3⟩ := hx hV r₁
    exact ⟨_, r₂, ((h1.apps r).trans h2).trans h3⟩, fun w r => ⟨_, swap_second x D w r⟩⟩
/-- The end program that puts the new second store `D` beside what it gets. -/
def ex (D M : Term) : Term := S ⬝ U (S ⬝ (S ⬝ S ⬝ D)) M
/-- **THE SECOND STORE BECOMES THE FIRST**: after the pass `M`, any term, gets a pair whose first side is the old second stack less one letter, and whose second side is `D'`, any term, given in the start. -/
theorem exchange (e e' C D' M M' : Term) (m k : Nat) (r : List Term) : ∃ n t r', Pair (mus (ba e' C) k) D' t ∧
    Hd n (on (r1 (rs M m) ⬝ hl (mus (ba e (ce (ex D' M'))) m) (mus (ba e' C) (k + 1))) r) (on (M' ⬝ t) r') := by
  obtain ⟨_, R, v, u, r₁, h1⟩ := pass e (ex D' M') e' C M m k r
  have h2 : ∀ a x, Hd 3 (ex D' M' ⬝ a ⬝ x) (M' ⬝ (S ⬝ (S ⬝ S ⬝ D') ⬝ x) ⬝ (x ⬝ (S ⬝ (S ⬝ S ⬝ D') ⬝ x)) ⬝ (a ⬝ x)) := fun _ _ => .of_runH rfl
  exact ⟨_, _, _ :: _ :: r₁, Pair.swap (fun hV r => ⟨_, hV.hold _ _ r⟩) D', h1.trans ((h2 _ _).apps r₁)⟩

/-! ## Cells on the second side -/

/-- A cell on `q`. -/
def cell (q : Term) : Term := T3 ⬝ (S ⬝ (T3 ⬝ S)) ⬝ (S ⬝ (T3 ⬝ q))
def put (M : Term) : Term := U T3 (U S (U (T3 ⬝ (S ⬝ (T3 ⬝ S))) M))
/-- A cell that counts, on `q`. -/
def cz (q : Term) : Term := S ⬝ (T3 ⬝ q) ⬝ (S ⬝ (LastingPair.pre ⬝ (T3 ⬝ q)))
/-- **A program puts the cell on**, on any term. -/
theorem put_rule (M q : Term) (r : List Term) : ∃ r', Hd 6 (on (put M ⬝ q) r) (on (M ⬝ cell q) r') := by
  have h : ∃ l, Hd 6 (put M ⬝ q) (on (M ⬝ cell q) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem cell_first {κ : Nat} {V : Term} (hV : Pk κ V) (q : Term) (r : List Term) : ∃ r', Hd (9 + κ) (on (cell q ⬝ V) r) (on (q ⬝ V) r') := by
  have h1 : ∃ a b c, Hd 9 (cell q ⬝ V) (V ⬝ (q ⬝ V) ⬝ a ⬝ b ⬝ c) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, h1⟩ := h1
  obtain ⟨r₁, h2⟩ := hV (q ⬝ V) a (b :: c :: r)
  exact ⟨r₁, (h1.apps r).trans h2⟩
/-- The cell answers, -/
theorem cell_second (q w : Term) (r : List Term) : ∃ r', Hd 29 (on (cell q ⬝ cv w) r) (on (w ⬝ (S ⬝ (T3 ⬝ q) ⬝ cv w)) r') := by
  have h : ∃ l, Hd 29 (cell q ⬝ cv w) (on (w ⬝ (S ⬝ (T3 ⬝ q) ⬝ cv w)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- and what it hands over gives the next visitor to the one before: the second side of `q` is hidden. -/
theorem cell_hides (q w w' : Term) (r : List Term) : ∃ r', Hd 15 (on (S ⬝ (T3 ⬝ q) ⬝ cv w ⬝ cv w') r) (on (w' ⬝ (cv w ⬝ cv w')) r') := by
  have h : ∃ l, Hd 15 (S ⬝ (T3 ⬝ q) ⬝ cv w ⬝ cv w') (on (w' ⬝ (cv w ⬝ cv w')) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem cz_first {κ : Nat} {V : Term} (hV : Pk κ V) (q : Term) (r : List Term) : ∃ r', Hd (5 + κ) (on (cz q ⬝ V) r) (on (q ⬝ V) r') := hV.hold q _ r
/-- The other cell answers too, -/
theorem cz_second (q w : Term) (r : List Term) : ∃ r', Hd 21 (on (cz q ⬝ cv w) r) (on (w ⬝ (S ⬝ (LastingPair.pre ⬝ (T3 ⬝ q)) ⬝ cv w)) r') := by
  have h : ∃ l, Hd 21 (cz q ⬝ cv w) (on (w ⬝ (S ⬝ (LastingPair.pre ⬝ (T3 ⬝ q)) ⬝ cv w)) l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **and the next visitor goes to `q`**, literally. -/
theorem cz_rest (q w w' : Term) (r : List Term) : ∃ r', Hd 26 (on (S ⬝ (LastingPair.pre ⬝ (T3 ⬝ q)) ⬝ cv w ⬝ cv w') r) (on (q ⬝ cv w') r') := by
  have h : ∃ l, Hd 26 (S ⬝ (LastingPair.pre ⬝ (T3 ⬝ q)) ⬝ cv w ⬝ cv w') (on (q ⬝ cv w') l) := ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
end EndOfPass
