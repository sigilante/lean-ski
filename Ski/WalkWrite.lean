import Ski.OrderLaw
open Term HnfS

/-!
# Walk and write: a loop that adds one mark-free layer to a literal tower in every round; the mark is at the tower's bottom

No script (designed by hand, checked here).  Notes: `notes/UNIV-P4-FEEDBACK.md`, the round after §249.

THE TERMS, for a name `σ` of the text and any `z`; the text is `sg = S S S` (`PausedCounter.sg`).
* layer head `dz z = S S z` (for `z` over `S`: mark-free; `z = S` gives `dz S = sg`, an unmarked copy of the text);
* tower `tw z M j`: `j` layers `S (dz z) ·` on the bottom `M`;
* bottom of the loop `bt σ z = σ (dz z)`: the name applied to the layer head.  THE MARK OF THE TOWER IS HERE.
THE RULES (all terms, exact steps).  `write_run`: the text on `[dz z, A]` comes in 4 steps to `A` with first argument
`S (dz z) A`: `sg d A → d A (S d A)` (the write; `S d (S d)` is the write unit, made at the head by the text, with the
mark-free receiver `d`), then `d A R → A R (z A R)`.  `layer_run`: a layer `S (dz z) A'` on a WRITTEN layer
`R = S (dz z) B` comes in 6 steps to `A'` with first argument `R` (the layer hands `R` on through `R`'s own top layer).
`walk`: so a tower of `j` layers on `M` with first argument `R` comes in `6 j` steps to `M` with first argument `R`.
`round`: for ANY bottom `M`, the text on `[dz z, tw z M k]` comes in `4 + 6 k` steps to `M` with first argument
`tw z M (k + 1)`.
THE LOOP (`loop`).  `K` marks the text; the start is `K (dz z) (K (dz z))` (the bottom `bt K z` is the start's second
argument).  For every `z`, every `n`, all further arguments: after exactly `n` calls and `st n = 3 n² + n` steps
(`st_eq'`) the mark is at the head on `[dz z, tw z (bt K z) n]`.  Round `k` (from call `k + 1` to call `k + 2`): one call,
`4 + 6 k` steps: the text writes the layer, the old tower is walked down by head steps (no calls) to its bottom, and the
bottom `K (dz z)` calls the text on `[dz z, new tower]`.  `loop_at`: every arrival of the mark is one of these (`q` calls,
exactly `st q` steps).  `loop_never`: no marked run from the start ends at a head other than `S` or the mark.
`loop_endless`: a marked run with `n + 1` calls for every `n`.  `loop_pure`, `pure_endless`: with the text for the mark
everywhere, the same steps, and that pure run is endless.
MARKS AND MADE TERMS (`marks`, `tw_not_start`), for `z` over `S`: the start holds the mark exactly twice; each layer
`S (dz z)` holds none; the tower of every height holds it EXACTLY ONCE, at its bottom; the first entry `dz z` of every
call holds none; for `n ≥ 1` the tower `tw z (bt K z) n` is not a subterm of the start (it is made in the run).

WHAT THIS IS NOT.
* THE REGISTER HOLDS THE MARK: its bottom is `K (dz z)`.  It is in the escape class "registers that hold the mark"
  of the order law (`OrderLaw`: the law assumes the written layer `B` mark-free, and here `B = S (dz z) A` holds the
  bottom's mark); it is not a mark-free register.  The layers are mark-free and carry no passengers; the bottom is the
  same term in every round (by the definition of `tw`; that its copies come from the start's by duplication is a
  description, not a theorem).
* What stands ahead of the tower at each call is the pure `dz z`; the mark-holder that receives the new tower after
  the write is `d A`, mark-holding only through `A`'s bottom (a description of `write_run`).  No unit with a marked
  receiver is made.
* The old tower is READ (walked) by head steps, one layer per 6 steps, with NO calls: not the "one call per layer"
  walk.  One call per round.
* The list behind the first two arguments is not described (it holds the walks' leftovers: copies of the towers
  applied to each other, and `z` applied to them).  Which copy of the mark each call uses is not stated.
* For the pure run only the head and the first two arguments are stated; that the marked run maps into it is not stated.
* No exit, no read of the count by the text, nothing about machines or universality.
-/

namespace WalkWrite
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open TransferLoop (sz)
open MonoRank (Occ)

/-- The layer head `S S z`. -/
def dz (z : Term) : Term := S ⬝ S ⬝ z
/-- The tower: `j` layers `S (dz z) ·` on the bottom `M`. -/
def tw (z M : Term) : Nat → Term
  | 0 => M
  | j + 1 => S ⬝ dz z ⬝ tw z M j
/-- The bottom: the name applied to the layer head. -/
def bt (σ z : Term) : Term := σ ⬝ dz z

/-- WRITE: the text on `[dz z, A]` writes the layer `S (dz z) A` and brings `A` to the head on it, in 4 steps. -/
theorem write_run (z A : Term) : Hd 4 (sg ⬝ dz z ⬝ A)
    (on A [S ⬝ dz z ⬝ A, z ⬝ A ⬝ (S ⬝ dz z ⬝ A)]) := .of_runH rfl
/-- WALK: a layer `S (dz z) A'` on a written layer `R = S (dz z) B` comes in 6 steps to `A'` on `R`. -/
theorem layer_run (z A' B : Term) : ∃ l, Hd 6 (S ⬝ dz z ⬝ A' ⬝ (S ⬝ dz z ⬝ B))
    (on A' ((S ⬝ dz z ⬝ B) :: l)) := ⟨[_, _, _], .of_runH rfl⟩

theorem walk (z M B : Term) : ∀ j l, ∃ l', Hd (6 * j) (on (tw z M j) ((S ⬝ dz z ⬝ B) :: l))
    (on M ((S ⬝ dz z ⬝ B) :: l'))
  | 0, l => ⟨l, .refl _⟩
  | j + 1, l => by
    obtain ⟨l1, h1⟩ := layer_run z (tw z M j) B
    obtain ⟨l2, h2⟩ := walk z M B j (l1 ++ l)
    refine ⟨l2, ?_⟩
    have a := over h1 l
    exact (a.trans h2).cast (by omega)

/-- Steps up to call `n + 1`. -/
def st : Nat → Nat
  | 0 => 0
  | k + 1 => st k + (4 + 6 * k)

theorem st_eq : ∀ n, st n + 3 * n = 3 * (n * n) + 4 * n
  | 0 => rfl
  | k + 1 => by
    have ih := st_eq k
    show st k + (4 + 6 * k) + 3 * (k + 1) = 3 * ((k + 1) * (k + 1)) + 4 * (k + 1)
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

theorem loop_gen {σ : Term} {R : Nat → Nat → Term → Term → Prop} (s : Sy σ sg R) (z : Term) :
    ∀ n, ∃ l, R n (st n) (σ ⬝ dz z ⬝ bt σ z) (on σ (dz z :: tw z (bt σ z) n :: l))
  | 0 => ⟨[], s.hd (.refl _)⟩
  | k + 1 => by
    obtain ⟨l, h0⟩ := loop_gen s z k
    have h1 := over (write_run z (tw z (bt σ z) k)) l
    obtain ⟨l2, h2⟩ := walk z (bt σ z) (tw z (bt σ z) k) k (z ⬝ tw z (bt σ z) k ⬝ tw z (bt σ z) (k + 1) :: l)
    have h3 := h1.trans h2
    refine ⟨l2, s.to (s.tr h0 (s.tr (s.call (dz z :: tw z (bt σ z) k :: l)) (s.hd h3))) rfl ?_⟩
    show st k + (0 + (4 + 6 * k)) = st k + (4 + 6 * k)
    omega


theorem st_eq' (n : Nat) : st n = 3 * (n * n) + n := by have := st_eq n; omega

/-- **ONE ROUND, FOR ANY BOTTOM.**  For every `z`, every bottom `M`, every `k` and all further arguments: the text on
`[dz z, tw z M k]` comes in exactly `4 + 6 k` steps to `M` with first argument `tw z M (k + 1)`: one layer written,
the old tower walked down to its bottom, the new tower handed to the bottom. -/
theorem round (z M : Term) (k : Nat) (r : List Term) : ∃ l, Hd (4 + 6 * k) (on (sg ⬝ dz z ⬝ tw z M k) r)
    (on M (tw z M (k + 1) :: l)) := by
  have h1 := over (write_run z (tw z M k)) r
  obtain ⟨l, h2⟩ := walk z M (tw z M k) k (z ⬝ tw z M k ⬝ tw z M (k + 1) :: r)
  exact ⟨l, h1.trans h2⟩

/-- **THE INCREMENT LOOP.**  `K` marks the text `sg = S S S`; the start is `K (dz z) (K (dz z))`: the mark on the layer
head and on the bottom `bt K z = K (dz z)`.  For every `z`, every `n` and all further arguments: after exactly `n`
calls and exactly `st n = 3 n² + n` steps the mark is at the head on `[dz z, tw z (bt K z) n]`: call `n + 1` is on the
layer head and the literal tower of `n` layers `S (dz z) ·` made in the run. -/
theorem loop (z : Term) (n : Nat) : ∃ l, ∀ r, Run sg n (st n) (on (K ⬝ dz z ⬝ bt K z) r)
    (on K (dz z :: tw z (bt K z) n :: (l ++ r))) :=
  let ⟨l, h⟩ := loop_gen (sy_marks sg) z n
  ⟨l, fun r => (sy_marks sg).over (l := dz z :: tw z (bt K z) n :: l) h r⟩

/-- The same run with the text itself for the mark everywhere (bottom `sg (dz z)`): the same steps. -/
theorem loop_pure (z : Term) (n : Nat) : ∃ l, ∀ r, Hd (st n) (on (sg ⬝ dz z ⬝ bt sg z) r)
    (on sg (dz z :: tw z (bt sg z) n :: (l ++ r))) :=
  let ⟨l, h⟩ := loop_gen (sy_pure sg) z n
  ⟨l, fun r => over (l := dz z :: tw z (bt sg z) n :: l) h r⟩

/-- **Every arrival of the mark is one of `loop`**: a marked run from the start with `q` calls that ends with the mark at
the head has exactly `st q` steps. -/
theorem loop_at (z : Term) {q m : Nat} {v : Term} (h : Run sg q m (K ⬝ dz z ⬝ bt K z) v) (hk : hdK v = true) :
    m = st q := by
  obtain ⟨l, h2⟩ := loop z q
  have h2' := h2 []
  simp only [List.append_nil] at h2'
  exact Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _))
    (h2'.le (h.next hk) (Nat.lt_succ_self _))

/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem loop_never (z : Term) {q m : Nat} {v : Term} (h : Run sg q m (K ⬝ dz z ⬝ bt K z) v) :
    hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨l, h1⟩ := loop z (q + 1)
      exact absurd (h.stuck hs hk (h1 [])).1 (Nat.not_succ_le_self q)

/-- A marked run with `n + 1` calls, for every `n`. -/
theorem loop_endless (z : Term) (n : Nat) : ∃ l, Run sg (n + 1) (st n) (K ⬝ dz z ⬝ bt K z)
    (on sg (dz z :: tw z (bt K z) n :: l)) := by
  obtain ⟨l, h⟩ := loop z n
  have h1 := (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)
  rw [SelfStop.unl_on, List.append_nil] at h1
  exact ⟨l, h1⟩

theorem st_gt (j : Nat) : j < st (j + 1) := by rw [st_eq']; simp only [Nat.add_mul, Nat.mul_add]; omega

/-- The pure run is endless. -/
theorem pure_endless (z : Term) : Race.Endless (sg ⬝ dz z ⬝ bt sg z) := fun j => by
  obtain ⟨l, h⟩ := loop_pure z (j + 1)
  exact (h []).iter.2 j (st_gt j)

/-! ## Marks, sizes, and the tower is made in the run -/

theorem dz_pure {z : Term} (hz : PureS z) : PureS (dz z) := .app (.app .S .S) hz

/-- **Where the marks are.**  For `z` over `S`: the start holds the mark exactly twice; every layer `S (dz z)` holds none;
the tower of every height holds it exactly once (at its bottom `K (dz z)`); the first entry `dz z` of every call holds
none. -/
theorem marks {z : Term} (hz : PureS z) (n : Nat) :
    Race.nK (K ⬝ dz z ⬝ bt K z) = 2 ∧ Race.nK (S ⬝ dz z) = 0 ∧ Race.nK (tw z (bt K z) n) = 1 ∧ Race.nK (dz z) = 0 := by
  have h0 : Race.nK (dz z) = 0 := StackTable.nK_pure (dz_pure hz)
  have hl : Race.nK (S ⬝ dz z) = 0 := StackTable.nK_pure (.app .S (dz_pure hz))
  refine ⟨?_, hl, ?_, h0⟩
  · show 1 + Race.nK (dz z) + (1 + Race.nK (dz z)) = 2
    rw [h0]
  · induction n with
    | zero => show 1 + Race.nK (dz z) = 1; rw [h0]
    | succ j ih => show Race.nK (S ⬝ dz z) + Race.nK (tw z (bt K z) j) = 1; rw [hl, ih]

theorem tw_size (z M : Term) : ∀ j, sz (tw z M j) = j * (1 + sz (dz z)) + sz M
  | 0 => by show sz M = 0 * _ + sz M; omega
  | j + 1 => by
    show 1 + sz (dz z) + sz (tw z M j) = _
    rw [tw_size z M j, Nat.succ_mul]; omega

/-- **The tower is made in the run**: for `n ≥ 1`, `tw z (bt K z) n` is not a subterm of the start. -/
theorem tw_not_start (z : Term) {n : Nat} (hn : 1 ≤ n) : ¬ Occ (tw z (bt K z) n) (K ⬝ dz z ⬝ bt K z) := by
  intro ho
  have hs := OrderLaw.sz_occ ho
  rw [tw_size] at hs
  have hstart : sz (K ⬝ dz z ⬝ bt K z) = 2 + 2 * sz (dz z) := by
    show 1 + sz (dz z) + (1 + sz (dz z)) = _; omega
  rw [hstart] at hs
  have hbt : sz (bt K z) = 1 + sz (dz z) := rfl
  rw [hbt] at hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases m with
  | zero =>
    rcases UpDown.occ_app_inv ho with e | h1 | h1
    · cases e
    · have := OrderLaw.sz_occ h1
      rw [tw_size] at this
      have e2 : sz (K ⬝ dz z) = 1 + sz (dz z) := rfl
      rw [e2, hbt] at this
      have := TransferLoop.sz_pos (dz z)
      omega
    · have := OrderLaw.sz_occ h1
      rw [tw_size, hbt] at this
      have := TransferLoop.sz_pos (dz z)
      omega
  | succ m =>
    have := TransferLoop.sz_pos (dz z)
    rw [Nat.succ_mul, Nat.succ_mul] at hs
    omega

end WalkWrite
