import Ski.AddrStack
open Term HnfS

/-!
# A steered loop in pure S: a count that grows for ever on one tape, and can be counted down (UNIV-P4-FEEDBACK §83)

Notes: `notes/UNIV-P4-FEEDBACK.md` §83, `notes/checks/univ/fb99_steer.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
A tape is a nested term, an address is a tail of it, and a cell is called as `c P x y ⋯` with `P` the address after it.

**Tape** `tp c Q`: the cells `W, S, | W, S, S S, | J, | S, J, |` and then `Q`, where `J = S (S S c)` for any term `c` and
`W = S (S (S (S (S S)) J))`.  The addresses at the bars are `ee` (the loop), `rd` (the reader), `K1` and `Q`; `h0` and `hh` are the
addresses after the two cells `W`.

**Numbers.**  `V 0 = J (h0 x)` and `V (k + 1) = J (hh (V k))`, with `x` the entry on top at the start.  A number hands the head
to its first argument (`take`).  `V 0` holds the address of the loop, and it steers: it is the bottom of every `V k`, unchanged
(`V_bottom`).

**The loop.**
* `round`: from `ee` with `V k` on top to `ee` with `V (k + 1)` on top, in exactly `12 k + 19` head steps, for every `k`.
* `arrive`: from the start of the tape on any entry `x`, `ee` is reached after `7 + k (6 k + 13)` steps with `V k` on top and
  `x (V k)` second, for every `k`.  So the one tape passes `ee` again and again for ever, and the count goes up by `1` each time.
* `V_inj`: the numbers for different `k` are different terms.

**Counting down.**  The reader is started at `rd` with `V k` on top (the loop does not go there by itself).
* `sub`: a nonzero number `V (j + 1)`, run on the reader's entry `K1 w`, calls the handler `hh` with `V j` on top after `7` steps,
  and `7` steps later `V j` is run on the same entry.
* `zero`: `V 0`, run on the same entry, goes to `h0` and to the loop address instead, and then to `Q`, the cell after the reader.
* `down`: so `V k` is counted down through `V (k - 1), …, V 0`, `14` steps each (`Down`), and then `Q` is reached, after exactly
  `14 k + 30` steps in all, with `J (hh (K1 (V k)))` on top; `V k` is still in it.
* `down_K`: with the marker `K` for `Q` this is the first arrival of `K`; so different counts are told apart by the run.
If the head of an address is `S`, the stated arrival need not be the first.

**What this is not.**  The loop does not stop by itself, and the reader is started from outside.  The popped number is run on the
reader's own entry, so it cannot be handed to another reader.  The steering number is the bottom of the count, not a separate
entry of the stack.  There is one count, no second one that can be changed independently, and no claim about universality.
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

/-- The count; its bottom `V 0` is the steering number. -/
def V : Nat → Term
  | 0 => J c ⬝ (h0 c Q ⬝ x)
  | k + 1 => J c ⬝ (hh c Q ⬝ V k)

/-- `k` letters `J (hh ·)` on `y`. -/
def letters : Nat → Term → Term
  | 0, y => y
  | k + 1, y => J c ⬝ (hh c Q ⬝ letters k y)

/-- **The steering number survives**: every count is `k` letters on the same `V 0`. -/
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

/-- The start of the tape makes the steering number `V 0` and enters the loop. -/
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

/-! ## Counting down -/

/-- The reader's entry runs its first argument. -/
theorem reader (w y : Term) : ∃ z z', Hd 4 (K1 c Q ⬝ w ⬝ y) (y ⬝ (Q ⬝ y) ⬝ z ⬝ z') := ⟨_, _, .of_runH rfl⟩

/-- **Subtract one**: the handler is called with `V j` on top, and then `V j` is run on the same entry. -/
theorem sub (w : Term) (j : Nat) (r : List Term) : ∃ r₁ r₂,
    Hd 7 (on (V c Q x (j + 1) ⬝ (K1 c Q ⬝ w)) r) (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) ∧
    Hd 7 (on (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w)) r₁) (on (V c Q x j ⬝ (K1 c Q ⬝ w)) r₂) := by
  obtain ⟨z₁, h1⟩ := take c (hh c Q ⬝ V c Q x j) (K1 c Q ⬝ w)
  obtain ⟨z₂, z₂', h2⟩ := reader c Q w (hh c Q ⬝ V c Q x j ⬝ (K1 c Q ⬝ w))
  obtain ⟨z₃, h3⟩ := hh_rule c Q (V c Q x j) (K1 c Q ⬝ w)
  obtain ⟨z₄, z₄', h4⟩ := reader c Q w (V c Q x j ⬝ (K1 c Q ⬝ w))
  exact ⟨_ :: z₂ :: z₂' :: z₁ :: r, _ :: z₄ :: z₄' :: z₃ :: _ :: z₂ :: z₂' :: z₁ :: r, (h1.apps r).trans (h2.apps (z₁ :: r)),
    (h3.apps (_ :: z₂ :: z₂' :: z₁ :: r)).trans (h4.apps (z₃ :: _ :: z₂ :: z₂' :: z₁ :: r))⟩

/-- **Branch on zero**: the bottom is called instead of the handler, and the run goes on to `Q`, the cell after the reader. -/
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

/-- **Counting down from any round**: `k` subtractions, then the branch on zero, then the cell after the reader. -/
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

/-- With the marker `K` after the reader: its first arrival tells the count. -/
theorem down_K (k : Nat) (r : List Term) : FirstK (on (rd c K ⬝ V c K x k) r) (14 * k + 30) := by
  obtain ⟨r', h⟩ := down_steps c K x k r
  exact UnitNum.firstK_of_hd h (hdK_foldl (_ :: r') rfl)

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
