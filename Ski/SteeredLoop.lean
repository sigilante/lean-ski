import Ski.AddrStack
open Term HnfS

/-!
# An endless loop in pure S with an unbounded count whose bottom holds the return address (UNIV-P4-FEEDBACK §83)

Notes: `notes/UNIV-P4-FEEDBACK.md` §83, `notes/checks/univ/fb99_steer.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
A tape is a nested term, an address is a tail of it, and a cell is called as `c P x y ⋯` with `P` the address after it.

**Tape** `tp c Q`: the cells `W, S, | W, S, S S, | J, | S, J, |` and then `Q`, where `J = S (S S c)` for any term `c` and
`W = S (S (S (S (S S)) J))`.  The addresses at the bars are `ee` (the loop), `rd` (the reader), `K1` and `Q`; `h0` and `hh` are the
addresses after the two cells `W`.

**The count.**  `V 0 = J (h0 x)` and `V (k + 1) = J (hh (V k))`, with `x` the entry on top at the start.  A count hands the head
to its first argument (`take`).  All counts have the same bottom `V 0`, by definition (`V_bottom`), and `V 0` holds the address of
the loop.  There is one number here, which carries its own return address.

**The loop.**
* `round`: from `ee` with `V k` on top to `ee` with `V (k + 1)` on top, in exactly `12 k + 19` head steps, for every `k`.
* `arrive`: from the start of the tape on any entry `x`, `ee` is reached after `7 + k (6 k + 13)` steps with `V k` on top and
  `x (V k)` second, for every `k`.  So the one tape passes `ee` again and again for ever, the count is `1` higher each time, and
  its bottom is the same in every round.
* `V_inj`: the counts for different `k` are different terms.
* `steer`: the bottom decides where the loop cell goes: with any term `b` as bottom address, `ee` on `k` letters over `J b` goes
  to `b` with `k + 1` letters over `J b` on top.
* `subL`: inside the loop the count is taken down letter by letter on the way to the bottom, in every round: the handler `hh` is
  called with the next smaller count on top.  The loop uses this only to get back to `ee`.
* `endless`, `never_K`: for all `c`, `Q`, `x` the run never ends, and every term of it has head `S`.  So with a marker `K` for `Q`
  or for `x`, the marker never comes to the head: **no run of `tp` from its start reaches `Q` or runs `x`**.

**Counting down.**  The reader is started from outside, at `rd` with `V k` on top.
* `sub`: `V (j + 1)`, run on the reader's entry `K1 w`, calls the handler `hh` with `V j` on top after `7` steps, and `7` steps
  later `V j` is run on the same entry.
* `zero`: `V 0`, run on the same entry, calls `h0` and not `hh` (they are different terms, `hh_ne_h0`) and goes to the loop
  address; from there `hh` is called once more, with the reader's entry on top, and the run goes on to `Q`, the cell after the
  reader.
* `downG`: with any term `b` as bottom address, the countdown of `k` letters ends at `b`.
* `down`: `V k` is counted down through `V (k - 1), …, V 0`, `14` steps each (`Down`), and then `Q` is reached, after exactly
  `14 k + 30` steps in all, with `J (hh (K1 (V k)))` on top; `V k` is still in it.
* `down_K`: with the marker `K` for `Q` this is the first arrival of `K`; so the time of the first arrival tells the count.
* `at_round`: this holds on the true stack of every round, if `ee` is replaced there by `rd`; the result of that is another term,
  not a later term of the same run.
If the head of an address is `S`, the stated arrival need not be the first.

**What this is not.**
* Growing the count and reading it by the reader never happen in one run: the loop does not stop by itself, and the reader and
  `Q` have no part in it (proved for `Q`; that `rd` and `K1` never come to the head was only observed in tests).
* There is one number.  The entry `x` can be a number of `Successor` made by the tape (`passenger`), but it never gets the head,
  so it does not steer and is not a second counter.
* `sub` is a step of the countdown, not an instruction: the handler only ever runs the smaller count on the reader's own entry,
  and no other cell gets it.  Both arms of the branch are fixed.
* After the countdown the entry on top is not shown to be a count, and no count is raised again after it was lowered.
* Nothing here says anything about universality.
-/

namespace SteeredLoop
open S10 ParityReader ParitySwitch ParityStack

variable (c Q x : Term)

/-- The cell that makes first-takers; `c` is any term. -/
def J : Term := S ⬝ (S ⬝ S ⬝ c)
/-- The cell that writes `J (P ·)`. -/
def W : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ J c))
/-- The second address of the reader: the cells `S`, `J`, then `Q`. -/
def K1 : Term := S ⬝ (J c ⬝ Q)
/-- The reader: the cell `J`, then `K1`. -/
def rd : Term := J c ⬝ K1 c Q
/-- The handler of the letters: the cells `S`, `S S`, then the reader. -/
def hh : Term := S ⬝ (S ⬝ S ⬝ rd c Q)
/-- The loop address: the cell `W`, then the handler. -/
def ee : Term := W c ⬝ hh c Q
/-- The handler of the bottom: the cell `S`, then the loop. -/
def h0 : Term := S ⬝ ee c Q
/-- The tape: the cell `W`, then the handler of the bottom. -/
def tp : Term := W c ⬝ h0 c Q

theorem tp_eq : tp c Q = tape [W c, S, W c, S, S ⬝ S, J c, S, J c] Q := rfl

/-- The count; its bottom `V 0` holds the address of the loop. -/
def V : Nat → Term
  | 0 => J c ⬝ (h0 c Q ⬝ x)
  | k + 1 => J c ⬝ (hh c Q ⬝ V k)

/-- `k` letters `J (hh ·)` on `y`. -/
def letters : Nat → Term → Term
  | 0, y => y
  | k + 1, y => J c ⬝ (hh c Q ⬝ letters k y)

/-- Every count is `k` letters over the same bottom `V 0`, by definition. -/
theorem V_bottom : ∀ k, V c Q x k = letters c Q k (V c Q x 0)
  | 0 => rfl
  | k + 1 => congrArg (fun y => J c ⬝ (hh c Q ⬝ y)) (V_bottom k)

/-- A number hands the head to its first argument. -/
theorem take (q a : Term) : ∃ z, Hd 3 (J c ⬝ q ⬝ a) (a ⬝ (q ⬝ a) ⬝ z) := ⟨_, .of_runH rfl⟩

theorem write (P y : Term) : ∃ z z', Hd 6 (W c ⬝ P ⬝ y) (P ⬝ y ⬝ (J c ⬝ (P ⬝ y)) ⬝ z ⬝ z') := ⟨_, _, .of_runH rfl⟩

theorem hh_rule (M v : Term) : ∃ z, Hd 3 (hh c Q ⬝ M ⬝ v) (v ⬝ (M ⬝ v) ⬝ z) := ⟨_, .of_runH rfl⟩

theorem h0_rule (v : Term) : Hd 1 (h0 c Q ⬝ x ⬝ v) (ee c Q ⬝ v ⬝ (x ⬝ v)) := .of_runH rfl

/-- `on t r` is `t` applied to the list `r`. -/
abbrev on (t : Term) (r : List Term) : Term := List.foldl Term.app t r

/-! ## The loop -/

/-- **The walk to the bottom**: the old count `V k` carries a first-taker `J q` to the loop address. -/
theorem walk (q : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (12 * k + 7) (on (V c Q x k ⬝ (J c ⬝ q)) r) (on (ee c Q ⬝ (J c ⬝ q) ⬝ (x ⬝ (J c ⬝ q))) r')
  | 0, r => by
    obtain ⟨z, h1⟩ := take c (h0 c Q ⬝ x) (J c ⬝ q)
    obtain ⟨z', h2⟩ := take c q (h0 c Q ⬝ x ⬝ (J c ⬝ q))
    exact ⟨_, ((h1.apps r).trans (h2.apps (z :: r))).trans ((h0_rule c Q x (J c ⬝ q)).apps (_ :: z' :: z :: r))⟩
  | k + 1, r => by
    obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ V c Q x k) (J c ⬝ q)
    obtain ⟨z₂, h2⟩ := take c q (hh c Q ⬝ V c Q x k ⬝ (J c ⬝ q))
    obtain ⟨z₃, h3⟩ := hh_rule c Q (V c Q x k) (J c ⬝ q)
    obtain ⟨z₄, h4⟩ := take c q (V c Q x k ⬝ (J c ⬝ q))
    obtain ⟨r', h5⟩ := walk q k (_ :: z₄ :: z₃ :: _ :: z₂ :: z₁ :: r)
    exact ⟨r', (((((h1.apps r).trans (h2.apps (z₁ :: r))).trans (h3.apps (_ :: z₂ :: z₁ :: r))).trans
      (h4.apps (z₃ :: _ :: z₂ :: z₁ :: r))).trans h5).cast (by omega)⟩

/-- **One round**: the count goes up by one, at the same address. -/
theorem round (k : Nat) (r : List Term) : ∃ r', Hd (12 * k + 19) (on (ee c Q ⬝ V c Q x k) r)
    (on (ee c Q ⬝ V c Q x (k + 1) ⬝ (x ⬝ V c Q x (k + 1))) r') := by
  obtain ⟨z, z', h1⟩ := write c (hh c Q) (V c Q x k)
  obtain ⟨z₃, h2⟩ := hh_rule c Q (V c Q x k) (V c Q x (k + 1))
  obtain ⟨z₄, h3⟩ := take c (hh c Q ⬝ V c Q x k) (V c Q x k ⬝ V c Q x (k + 1))
  obtain ⟨r', h4⟩ := walk c Q x (hh c Q ⬝ V c Q x k) k (_ :: z₄ :: z₃ :: z :: z' :: r)
  exact ⟨r', ((((h1.apps r).trans (h2.apps (z :: z' :: r))).trans (h3.apps (z₃ :: z :: z' :: r))).trans h4).cast (by omega)⟩

/-- The start of the tape makes the bottom `V 0` and enters the loop. -/
theorem start (r : List Term) : ∃ r', Hd 7 (on (tp c Q ⬝ x) r) (on (ee c Q ⬝ V c Q x 0 ⬝ (x ⬝ V c Q x 0)) r') := by
  obtain ⟨z, z', h1⟩ := write c (h0 c Q) x
  exact ⟨z :: z' :: r, (h1.apps r).trans ((h0_rule c Q x (V c Q x 0)).apps (z :: z' :: r))⟩

/-- **The loop, for every round.** -/
theorem arrive (r : List Term) : ∀ k : Nat, ∃ r', Hd (7 + k * (6 * k + 13)) (on (tp c Q ⬝ x) r)
    (on (ee c Q ⬝ V c Q x k ⬝ (x ⬝ V c Q x k)) r')
  | 0 => by
    obtain ⟨r', h⟩ := start c Q x r
    exact ⟨r', h.cast (by omega)⟩
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := arrive r k
    obtain ⟨r₂, h2⟩ := round c Q x k (_ :: r₁)
    refine ⟨r₂, (h1.trans h2).cast ?_⟩
    have e : k * (6 * (k + 1) + 13) = k * (6 * k + 13) + 6 * k := by
      rw [show 6 * (k + 1) + 13 = (6 * k + 13) + 6 by omega, Nat.mul_add, Nat.mul_comm k 6]
    rw [Nat.add_mul k 1, e]
    omega

theorem sz_V (k : Nat) : TransferLoop.sz (V c Q x k) < TransferLoop.sz (V c Q x (k + 1)) := by
  show _ < TransferLoop.sz (J c) + (TransferLoop.sz (hh c Q) + TransferLoop.sz (V c Q x k))
  have := TransferLoop.sz_pos (J c)
  omega

theorem sz_V_lt (k : Nat) : ∀ d, TransferLoop.sz (V c Q x k) < TransferLoop.sz (V c Q x (k + d + 1))
  | 0 => sz_V c Q x k
  | d + 1 => Nat.lt_trans (sz_V_lt k d) (sz_V c Q x (k + d + 1))

/-- **Different counts are different terms.** -/
theorem V_inj {j k : Nat} (h : V c Q x j = V c Q x k) : j = k := by
  rcases Nat.lt_trichotomy j k with l | l | l
  · have := sz_V_lt c Q x j (k - j - 1)
    rw [show j + (k - j - 1) + 1 = k by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)
  · exact l
  · have := sz_V_lt c Q x k (j - k - 1)
    rw [show k + (j - k - 1) + 1 = j by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)

/-! ## The loop: no end, the bottom address, the countdown inside -/

/-- **The run never ends**, and every term of it has head `S`, for all `c`, `Q`, `x` and further entries. -/
theorem endless (c Q x : Term) (r : List Term) (n : Nat) : ∃ v, _root_.iter n (on (tp c Q ⬝ x) r) = some v ∧ hdS v = true := by
  obtain ⟨r', h⟩ := arrive c Q x r (n + 1)
  refine h.iter.2 n ?_
  have : n + 1 ≤ (n+1) * (6 * (n+1) + 13) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- So `K` never comes to the head, also if it is put for `Q` or for `x`: the run does not reach `Q` and does not run `x`. -/
theorem never_K (c Q x : Term) (r : List Term) (n : Nat) : ¬ FirstK (on (tp c Q ⬝ x) r) n := by
  intro h
  obtain ⟨v, hv, hk⟩ := h.1
  obtain ⟨v', hv', hs⟩ := endless c Q x r n
  rw [hv] at hv'; cases hv'
  rw [hdK_of_hdS hs] at hk; cases hk

/-- The walk over `k` letters to any bottom `J b`. -/
theorem walkG (c Q b q : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (12 * k + 6) (on (letters c Q k (J c ⬝ b) ⬝ (J c ⬝ q)) r) (on (b ⬝ (J c ⬝ q)) r')
  | 0, r => by
    obtain ⟨z, h1⟩ := take c b (J c ⬝ q)
    obtain ⟨z', h2⟩ := take c q (b ⬝ (J c ⬝ q))
    exact ⟨_ :: z' :: z :: r, (h1.apps r).trans (h2.apps (z :: r))⟩
  | k + 1, r => by
    obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ letters c Q k (J c ⬝ b)) (J c ⬝ q)
    obtain ⟨z₂, h2⟩ := take c q (hh c Q ⬝ letters c Q k (J c ⬝ b) ⬝ (J c ⬝ q))
    obtain ⟨z₃, h3⟩ := hh_rule c Q (letters c Q k (J c ⬝ b)) (J c ⬝ q)
    obtain ⟨z₄, h4⟩ := take c q (letters c Q k (J c ⬝ b) ⬝ (J c ⬝ q))
    obtain ⟨r', h5⟩ := walkG c Q b q k (_ :: z₄ :: z₃ :: _ :: z₂ :: z₁ :: r)
    exact ⟨r', (((((h1.apps r).trans (h2.apps (z₁ :: r))).trans (h3.apps (_ :: z₂ :: z₁ :: r))).trans
      (h4.apps (z₃ :: _ :: z₂ :: z₁ :: r))).trans h5).cast (by omega)⟩

/-- **The bottom decides where the loop cell goes**: to `b`, any term, with one more letter on top. -/
theorem steer (c Q b : Term) (k : Nat) (r : List Term) : ∃ r', Hd (12 * k + 18) (on (ee c Q ⬝ letters c Q k (J c ⬝ b)) r)
    (on (b ⬝ letters c Q (k + 1) (J c ⬝ b)) r') := by
  let V := letters c Q k (J c ⬝ b)
  obtain ⟨z, z', h1⟩ := write c (hh c Q) V
  obtain ⟨z₃, h2⟩ := hh_rule c Q V (J c ⬝ (hh c Q ⬝ V))
  obtain ⟨z₄, h3⟩ := take c (hh c Q ⬝ V) (V ⬝ (J c ⬝ (hh c Q ⬝ V)))
  obtain ⟨r', h4⟩ := walkG c Q b (hh c Q ⬝ V) k (_ :: z₄ :: z₃ :: z :: z' :: r)
  exact ⟨r', ((((h1.apps r).trans (h2.apps (z :: z' :: r))).trans (h3.apps (z₃ :: z :: z' :: r))).trans h4).cast (by omega)⟩

/-- The step of the countdown inside the loop, which carries the new count `J q`. -/
theorem subL (c Q x q : Term) (j : Nat) (r : List Term) : ∃ r₁ r₂,
    Hd 6 (on (V c Q x (j+1) ⬝ (J c ⬝ q)) r) (on (hh c Q ⬝ V c Q x j ⬝ (J c ⬝ q)) r₁) ∧
    Hd 6 (on (hh c Q ⬝ V c Q x j ⬝ (J c ⬝ q)) r₁) (on (V c Q x j ⬝ (J c ⬝ q)) r₂) := by
  obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ V c Q x j) (J c ⬝ q)
  obtain ⟨z₂, h2⟩ := take c q (hh c Q ⬝ V c Q x j ⬝ (J c ⬝ q))
  obtain ⟨z₃, h3⟩ := hh_rule c Q (V c Q x j) (J c ⬝ q)
  obtain ⟨z₄, h4⟩ := take c q (V c Q x j ⬝ (J c ⬝ q))
  exact ⟨_ :: z₂ :: z₁ :: r, _ :: z₄ :: z₃ :: _ :: z₂ :: z₁ :: r, (h1.apps r).trans (h2.apps (z₁ :: r)),
   (h3.apps (_ :: z₂ :: z₁ :: r)).trans (h4.apps (z₃ :: _ :: z₂ :: z₁ :: r))⟩

/-! ## Counting down -/

/-- The reader's entry runs its first argument. -/
theorem reader (w y : Term) : ∃ z z', Hd 4 (K1 c Q ⬝ w ⬝ y) (y ⬝ (Q ⬝ y) ⬝ z ⬝ z') := ⟨_, _, .of_runH rfl⟩

/-- **One step of the countdown**: the handler is called with `V j` on top, and then `V j` is run on the same entry. -/
theorem sub (w : Term) (j : Nat) (r : List Term) : ∃ r₁ r₂,
    Hd 7 (on (V c Q x (j + 1) ⬝ (K1 c Q ⬝ w)) r) (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) ∧
    Hd 7 (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) (on (V c Q x j ⬝ (K1 c Q ⬝ w)) r₂) := by
  obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ V c Q x j) (K1 c Q ⬝ w)
  obtain ⟨z₂, z₂', h2⟩ := reader c Q w (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w))
  obtain ⟨z₃, h3⟩ := hh_rule c Q (V c Q x j) (K1 c Q ⬝ w)
  obtain ⟨z₄, z₄', h4⟩ := reader c Q w (V c Q x j ⬝ (K1 c Q ⬝ w))
  exact ⟨_ :: z₂ :: z₂' :: z₁ :: r, _ :: z₄ :: z₄' :: z₃ :: _ :: z₂ :: z₂' :: z₁ :: r, (h1.apps r).trans (h2.apps (z₁ :: r)),
    (h3.apps (_ :: z₂ :: z₂' :: z₁ :: r)).trans (h4.apps (z₃ :: _ :: z₂ :: z₂' :: z₁ :: r))⟩

/-- **Branch on zero**: the bottom calls `h0`, not the handler `hh`, and goes to the loop address.  In the second part the loop cell
calls `hh` once more, with the reader's entry on top, and the run goes on to `Q`, the cell after the reader. -/
theorem zero (w : Term) (r : List Term) : ∃ r₁ r₂,
    Hd 8 (on (V c Q x 0 ⬝ (K1 c Q ⬝ w)) r) (on (ee c Q ⬝ (K1 c Q ⬝ w) ⬝ (x ⬝ (K1 c Q ⬝ w))) r₁) ∧
    Hd 19 (on (ee c Q ⬝ (K1 c Q ⬝ w) ⬝ (x ⬝ (K1 c Q ⬝ w))) r₁) (on (Q ⬝ (J c ⬝ (hh c Q ⬝ (K1 c Q ⬝ w)))) r₂) := by
  generalize hu : K1 c Q ⬝ w = u
  obtain ⟨z₁, h1⟩ := take c (h0 c Q ⬝ x) u
  obtain ⟨z₂, z₂', h2⟩ := reader c Q w (h0 c Q ⬝ x ⬝ u)
  rw [hu] at h2
  obtain ⟨z, z', h3⟩ := write c (hh c Q) u
  generalize hv : J c ⬝ (hh c Q ⬝ u) = v at h3
  obtain ⟨z₃, h4⟩ := hh_rule c Q u v
  obtain ⟨z₄, h5⟩ := take c (hh c Q ⬝ u) (u ⬝ v)
  obtain ⟨z₅, z₅', h6⟩ := reader c Q w v
  obtain ⟨z₆, h7⟩ := take c (hh c Q ⬝ u) (Q ⬝ v)
  rw [hv] at h5 h7
  rw [hu] at h6
  let ρ := (Q ⬝ (h0 c Q ⬝ x ⬝ u)) :: z₂ :: z₂' :: z₁ :: r
  let σ := z :: z' :: (x ⬝ u) :: ρ
  let τ := (hh c Q ⬝ u ⬝ (u ⬝ v)) :: z₄ :: z₃ :: σ
  exact ⟨ρ, (hh c Q ⬝ u ⬝ (Q ⬝ v)) :: z₆ :: z₅ :: z₅' :: τ,
    ((h1.apps r).trans (h2.apps (z₁ :: r))).trans ((h0_rule c Q x u).apps ρ),
    ((((h3.apps ((x ⬝ u) :: ρ)).trans (h4.apps σ)).trans (h5.apps (z₃ :: σ))).trans (h6.apps τ)).trans
      (h7.apps (z₅ :: z₅' :: τ))⟩

/-- `Down w k t v`: from `t` to `v` the count goes `k, k - 1, …, 0`, one `sub` for each, run on the entry `K1 w`. -/
inductive Down (w : Term) : Nat → Term → Term → Prop
  | zero (r : List Term) : Down w 0 (on (V c Q x 0 ⬝ (K1 c Q ⬝ w)) r) (on (V c Q x 0 ⬝ (K1 c Q ⬝ w)) r)
  | sub {j : Nat} {r r₁ r₂ : List Term} {v : Term} :
      Hd 7 (on (V c Q x (j + 1) ⬝ (K1 c Q ⬝ w)) r) (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) →
      Hd 7 (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) (on (V c Q x j ⬝ (K1 c Q ⬝ w)) r₂) →
      Down w j (on (V c Q x j ⬝ (K1 c Q ⬝ w)) r₂) v → Down w (j + 1) (on (V c Q x (j + 1) ⬝ (K1 c Q ⬝ w)) r) v

theorem Down.hd {w : Term} {k : Nat} {t v : Term} (h : Down c Q x w k t v) : Hd (14 * k) t v := by
  induction h with
  | zero r => exact .refl _
  | sub h1 h2 _ ih => exact ((h1.trans h2).trans ih).cast (by omega)

theorem downs (w : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Down c Q x w k (on (V c Q x k ⬝ (K1 c Q ⬝ w)) r) (on (V c Q x 0 ⬝ (K1 c Q ⬝ w)) r')
  | 0, r => ⟨r, .zero r⟩
  | k + 1, r => by
    obtain ⟨r₁, r₂, h1, h2⟩ := sub c Q x w k r
    obtain ⟨r', h⟩ := downs w k r₂
    exact ⟨r', .sub h1 h2 h⟩

/-- **Counting down `V k`, for every `k`**: `k` steps `sub`, then the branch on zero, then the cell after the reader. -/
theorem down (k : Nat) (r : List Term) : ∃ r₁ r₂ r₃,
    Hd 3 (on (rd c Q ⬝ V c Q x k) r) (on (V c Q x k ⬝ (K1 c Q ⬝ V c Q x k)) r₁) ∧
    Down c Q x (V c Q x k) k (on (V c Q x k ⬝ (K1 c Q ⬝ V c Q x k)) r₁) (on (V c Q x 0 ⬝ (K1 c Q ⬝ V c Q x k)) r₂) ∧
    Hd 27 (on (V c Q x 0 ⬝ (K1 c Q ⬝ V c Q x k)) r₂) (on (Q ⬝ (J c ⬝ (hh c Q ⬝ (K1 c Q ⬝ V c Q x k)))) r₃) := by
  obtain ⟨z, h1⟩ := take c (K1 c Q) (V c Q x k)
  obtain ⟨r₂, h2⟩ := downs c Q x (V c Q x k) k (z :: r)
  obtain ⟨_, r₃, h3, h4⟩ := zero c Q x (V c Q x k) r₂
  exact ⟨z :: r, r₂, r₃, h1.apps r, h2, h3.trans h4⟩

theorem down_steps (k : Nat) (r : List Term) : ∃ r', Hd (14 * k + 30) (on (rd c Q ⬝ V c Q x k) r)
    (on (Q ⬝ (J c ⬝ (hh c Q ⬝ (K1 c Q ⬝ V c Q x k)))) r') := by
  obtain ⟨r₁, r₂, r₃, h1, h2, h3⟩ := down c Q x k r
  exact ⟨r₃, ((h1.trans h2.hd).trans h3).cast (by omega)⟩

/-- With the marker `K` after the reader: the time of its first arrival tells the count. -/
theorem down_K (k : Nat) (r : List Term) : FirstK (on (rd c K ⬝ V c K x k) r) (14 * k + 30) := by
  obtain ⟨r', h⟩ := down_steps c K x k r
  exact UnitNum.firstK_of_hd h (hdK_foldl (_ :: r') rfl)

/-! ## Any bottom, the stack of a round, a passenger -/

/-- The countdown of `k` letters over any bottom `J b` ends at `b`. -/
theorem downG (c Q b w : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (14 * k + 7) (on (letters c Q k (J c ⬝ b) ⬝ (K1 c Q ⬝ w)) r) (on (b ⬝ (K1 c Q ⬝ w)) r')
  | 0, r => by
    obtain ⟨z, h1⟩ := take c b (K1 c Q ⬝ w)
    obtain ⟨y, y', h2⟩ := reader c Q w (b ⬝ (K1 c Q ⬝ w))
    exact ⟨_ :: y :: y' :: z :: r, (h1.apps r).trans (h2.apps (z :: r))⟩
  | k + 1, r => by
    obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ letters c Q k (J c ⬝ b)) (K1 c Q ⬝ w)
    obtain ⟨y, y', h2⟩ := reader c Q w (hh c Q ⬝ letters c Q k (J c ⬝ b) ⬝ (K1 c Q ⬝ w))
    obtain ⟨z₃, h3⟩ := hh_rule c Q (letters c Q k (J c ⬝ b)) (K1 c Q ⬝ w)
    obtain ⟨u, u', h4⟩ := reader c Q w (letters c Q k (J c ⬝ b) ⬝ (K1 c Q ⬝ w))
    obtain ⟨r', h5⟩ := downG c Q b w k (_ :: u :: u' :: z₃ :: _ :: y :: y' :: z₁ :: r)
    exact ⟨r', ((((h1.apps r).trans (h2.apps (z₁ :: r))).trans (h3.apps (_ :: y :: y' :: z₁ :: r))).trans
      ((h4.apps (z₃ :: _ :: y :: y' :: z₁ :: r)).trans h5)).cast (by omega)⟩

/-- The two arms of the branch are different terms. -/
theorem hh_ne_h0 (c Q : Term) : hh c Q ≠ h0 c Q := by intro h; simp [hh, h0, ee, W] at h

/-- The reader put, from outside, on the true stack `r₁` of round `k`. -/
theorem at_round (c Q x : Term) (r : List Term) (k : Nat) : ∃ r₁ r₂,
    Hd (7 + k * (6 * k + 13)) (on (tp c Q ⬝ x) r) (on (ee c Q ⬝ V c Q x k) r₁) ∧
    Hd (14 * k + 30) (on (rd c Q ⬝ V c Q x k) r₁) (on (Q ⬝ (J c ⬝ (hh c Q ⬝ (K1 c Q ⬝ V c Q x k)))) r₂) := by
  obtain ⟨r', h⟩ := arrive c Q x r k
  obtain ⟨r₂, h2⟩ := down_steps c Q x k (_ :: r')
  exact ⟨_ :: r', r₂, h, h2⟩

/-- **A number of `Successor` as the entry `x`**, made by the tape `MARK, β`, `n` blocks, and then `tp`: it is the same term in every
round.  It is only a passenger: by `never_K`, which holds for `x = K`, the run from `tp` on never brings `x` to the head. -/
theorem passenger (c Q y : Term) (n k : Nat) (r : List Term) :
    ∃ r', Hd (15 + n * (9 * n + 26) + (7 + k * (6 * k + 13))) (on (Successor.cnt (tp c Q) n ⬝ y) r)
      (on (ee c Q ⬝ V c Q (Successor.made (tp c Q) n) k ⬝
        (Successor.made (tp c Q) n ⬝ V c Q (Successor.made (tp c Q) n) k)) r') := by
  obtain ⟨r₁, h1⟩ := Successor.count (tp c Q) y n r
  obtain ⟨r₂, h2⟩ := arrive c Q (Successor.made (tp c Q) n) r₁ k
  exact ⟨r₂, h1.trans h2⟩

/-! ## Purity -/

variable {c Q x}

theorem pure_J (hc : PureS c) : PureS (J c) := .app .S (.app (.app .S .S) hc)
theorem pure_W (hc : PureS c) : PureS (W c) := .app .S (.app .S (.app (.app .S (.app .S (.app .S .S))) (pure_J hc)))
theorem pure_hh (hc : PureS c) (hQ : PureS Q) : PureS (hh c Q) :=
  .app .S (.app (.app .S .S) (.app (pure_J hc) (.app .S (.app (pure_J hc) hQ))))
theorem pure_h0 (hc : PureS c) (hQ : PureS Q) : PureS (h0 c Q) := .app .S (.app (pure_W hc) (pure_hh hc hQ))
/-- The tape is pure S. -/
theorem pure_tp (hc : PureS c) (hQ : PureS Q) : PureS (tp c Q) := .app (pure_W hc) (pure_h0 hc hQ)
/-- The numbers are pure S. -/
theorem pure_V (hc : PureS c) (hQ : PureS Q) (hx : PureS x) : ∀ k, PureS (V c Q x k)
  | 0 => .app (pure_J hc) (.app (pure_h0 hc hQ) hx)
  | k + 1 => .app (pure_J hc) (.app (pure_hh hc hQ) (pure_V hc hQ hx k))

end SteeredLoop
