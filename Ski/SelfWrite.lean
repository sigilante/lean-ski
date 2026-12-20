import Ski.OpenLetter
open Term HnfS

/-!
# A code that is called in full on letters written around its own state (UNIV-P4-FEEDBACK §117)

Notes: `notes/UNIV-P4-FEEDBACK.md` §117; `notes/checks/univ/fb142_reopen.py`, `fb143_selfwrite.py`.

**Setting.**  As in `OpenLetter`: plain head reduction, `Hd n t t'` for `n` head steps, `on t r` for `t` on the list `r`, `J e = S (S S e)`, `l c N = J c (S N)`,
`U A M = S (S M) A`, the opener `g = S (S (S S)) S`, and `w₀ B = U g (U (S S) (U S B))`, which writes `J (g X)` on a visitor `X`.
The code is `c = w₀ (U S (S m))` with `m = S (S S) S` (this `m` is not `Successor.MARK`).

* **The joint** (`joint`): for *every* term `X`, `c X` leads in `23` steps to `g X (S s') (S M (S s')) ⋯` with `M = J (g X)` and `s' = l (g X) M`, all literally.
  So the code has written a letter `s'` whose code is `g X`, and has called that code on the whole new state.  `written`: after `9` steps `m` is at the head with `s'` as
  its first argument.
* **The states** (`s`): `s N 0 = l c N` and `s N (k + 1) = l (g (S (s N k))) (J (g (S (s N k))))`.  They are the states `OpenLetter.nest` for this `M` (`s_nest`).
* **The round** (`round`): for every `N`, `k` and every list below, from `c (S s_k) ⋯` to `c (S s_{k+1}) (S N (S s_{k+1})) ⋯` in `35 + 12 k` steps.
* **The loop** (`loop`): from `g (l c N) t`, the state `c (S s_k) (S N (S s_k)) ⋯` is reached at step `6 k² + 29 k + 11`, for every `k`.
* `loop_endless`: it runs for ever, for every `N`, `t` and every list below.  `rest_never`: so no constant `K` in `N`, `t` or the list ever comes to the head.
* `closed`: the start `g (l c S) S` is a pure S-term with `33` leaves.  `size_step`: `s N (k + 1)` has `19` leaves more than twice `s N k`; `grows`: the states are all different.

**Where the code comes from.**  In every round `c` is called in full on `S s_k`; for `k ≥ 1` the run has written `s_k`.  The code of each new letter, `g (S s_k)`, is new.  But `c` itself
is not built: it is copied from the first letter `s_0 = l c N`, which is given.  `s_0` is inside every state and comes to the head in each round, on the new state, after a walk
through `k` levels (`round_visit`: at step `28 + 12 k` of the round; that this is the only visit in the round is tested).  So `s_0` plays the part of a base.  `N` is never run: by
`rest_never` for `N = K`, for other `N` by substitution (by hand).  The second entry `S N (S s_k)` is an output only (`second_unused`); the next `N` comes from `s_0` again, so a
change to the second entry would not change the next round.  `c_normal`: `c` is closed and normal, so `OpenLetter.descend` applies to it.

**What this is not.**  This run has no verdict: it is endless for all `N`, `t` and every list below, and `N` is the same in every round.  The number `k` is in the state as `k` codes,
each in the next, and nothing in this run reads it.  With `N = K`, another program (`x S x`) tells `s_0` from every `s_{k+1}` (`seen`); for other `N` this is not shown; whether one can tell `s_1` from `s_2` is open.  What lies below
the third entry of an arrival is never used, whatever the code (by hand, from `third` and `Forget.three_bury`).  That a *named* code `c` comes to the head at no other step
follows by hand, since `joint` holds for an unknown `X` and `acts_as_old` for an unknown `c`; for the literal term `c` it is only tested (`k ≤ 40`, `fb143_selfwrite.py`).  Nothing is said about
universality.
-/

namespace SelfWrite
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter

/-- The part that gets the new state as its first argument (`written`); the step before, `S m x s'`, takes it from the second place. -/
def m : Term := S ⬝ (S ⬝ S) ⬝ S

/-- The code. -/
def c : Term := w₀ (U S (S ⬝ m))

/-- The state that `c` writes on the visitor `X`: a letter with the code `g X`. -/
def new (X : Term) : Term := l (g ⬝ X) (J (g ⬝ X))

/-- The new state is written after `9` steps. -/
theorem written (X : Term) : ∃ x y z w, Hd 9 (c ⬝ X) (m ⬝ new X ⬝ x ⬝ y ⬝ z ⬝ w) := ⟨_, _, _, _, .of_runH rfl⟩

/-- **The joint**: `c` on any `X` calls the new code `g X` on the new state. -/
theorem joint (X : Term) (r : List Term) : ∃ r',
    Hd 23 (on (c ⬝ X) r) (on (g ⬝ X ⬝ (S ⬝ new X) ⬝ (S ⬝ J (g ⬝ X) ⬝ (S ⬝ new X))) r') := by
  have h : ∃ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀, Hd 23 (c ⬝ X)
      (g ⬝ X ⬝ (S ⬝ new X) ⬝ (S ⬝ J (g ⬝ X) ⬝ (S ⬝ new X)) ⬝ x₁ ⬝ x₂ ⬝ x₃ ⬝ x₄ ⬝ x₅ ⬝ x₆ ⬝ x₇ ⬝ x₈ ⬝ x₉ ⬝ x₀) :=
    ⟨_, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀, h⟩ := h
  exact ⟨x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: x₉ :: x₀ :: r, h.apps r⟩

/-- The state of round `k`. -/
def s (N : Term) : Nat → Term
  | 0 => l c N
  | k + 1 => new (S ⬝ s N k)

theorem s_nest (N : Term) : ∀ k, s N k = nest c N (fun d => J (g ⬝ (S ⬝ s N d))) k
  | 0 => rfl
  | k + 1 => by
    show l (g ⬝ (S ⬝ s N k)) _ = l (g ⬝ (S ⬝ nest c N _ k)) _
    rw [← s_nest N k]

/-- **The round**, for every `N`, every `k` and whatever lies below. -/
theorem round (N : Term) (k : Nat) (r : List Term) : ∃ r', Hd (35 + 12 * k) (on (c ⬝ (S ⬝ s N k)) r)
    (on (c ⬝ (S ⬝ s N (k + 1)) ⬝ (S ⬝ N ⬝ (S ⬝ s N (k + 1)))) r') := by
  obtain ⟨r₁, h1⟩ := joint (S ⬝ s N k) r
  obtain ⟨r', h2⟩ := nest_acts c N (fun d => J (g ⬝ (S ⬝ s N d))) (g ⬝ (S ⬝ s N k)) (J (g ⬝ (S ⬝ s N k))) k
    (S ⬝ J (g ⬝ (S ⬝ s N k)) ⬝ (S ⬝ new (S ⬝ s N k))) r₁
  rw [← s_nest] at h2
  exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **The loop**: round `k` begins at step `6 k² + 29 k + 11`. -/
theorem loop (N t : Term) (r : List Term) : ∀ k : Nat, ∃ r', Hd (6 * (k * k) + 29 * k + 11) (on (g ⬝ l c N ⬝ t) r)
    (on (c ⬝ (S ⬝ s N k) ⬝ (S ⬝ N ⬝ (S ⬝ s N k))) r')
  | 0 => opens_lay (.zero (l c N)) t r
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := loop N t r k
    obtain ⟨r', h2⟩ := round N k ((S ⬝ N ⬝ (S ⬝ s N k)) :: r₁)
    refine ⟨r', (h1.trans h2).cast ?_⟩
    rw [Nat.mul_add (k + 1) k 1, Nat.add_mul k 1 k]
    omega

theorem loop_endless (N t : Term) (r : List Term) : Race.Endless (on (g ⬝ l c N ⬝ t) r) := by
  intro j
  obtain ⟨r', h⟩ := loop N t r j
  exact h.iter.2 j (by omega)

/-- `K` never comes to the head, wherever it stands in `N`, `t` or `r`. -/
theorem rest_never (N t : Term) (r : List Term) : ¬ HeadTypes.Hits (on (g ⬝ l c N ⬝ t) r) := fun h => (loop_endless N t r).not_stops h.stops

/-! ## Where the code comes from -/

/-- The second entry is not used: with any `y` there, the same `N` comes back. -/
theorem second_unused (N y : Term) (k : Nat) (r : List Term) : ∃ r', Hd (35 + 12 * k) (on (c ⬝ (S ⬝ s N k) ⬝ y) r)
    (on (c ⬝ (S ⬝ s N (k + 1)) ⬝ (S ⬝ N ⬝ (S ⬝ s N (k + 1)))) r') := round N k (y :: r)

/-- The code `g (S s)` runs the letter `s = l a N` itself on the new state. -/
theorem s0_visited (a N c' M G : Term) (r : List Term) : ∃ r', Hd 5 (on (g ⬝ (S ⬝ l a N) ⬝ (S ⬝ l c' M) ⬝ G) r) (on (l a N ⬝ (S ⬝ l c' M)) r') := by
  have h : ∃ x y z, Hd 5 (g ⬝ (S ⬝ l a N) ⬝ (S ⬝ l c' M) ⬝ G) (l a N ⬝ (S ⬝ l c' M) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨x :: y :: z :: r, h.apps r⟩

theorem nest_visit (a N : Term) (M : Nat → Term) (c' M' : Term) : ∀ (d : Nat) (G : Term) (r : List Term), ∃ r',
    Hd (5 + 12 * d) (on (g ⬝ (S ⬝ nest a N M d) ⬝ (S ⬝ l c' M') ⬝ G) r) (on (l a N ⬝ (S ⬝ l c' M')) r')
  | 0, G, r => s0_visited a N c' M' G r
  | d + 1, G, r => by
    obtain ⟨r₁, h1⟩ := acts_as_old (g ⬝ (S ⬝ nest a N M d)) (M d) c' M' G r
    obtain ⟨r', h2⟩ := nest_visit a N M c' M' d (S ⬝ M d ⬝ (S ⬝ l c' M')) r₁
    exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **The first letter is visited in every round**: `s_0` is at the head, on the new state, `7` steps before the round ends. -/
theorem round_visit (N : Term) (k : Nat) (r : List Term) : ∃ r', Hd (28 + 12 * k) (on (c ⬝ (S ⬝ s N k)) r) (on (s N 0 ⬝ (S ⬝ s N (k + 1))) r') := by
  obtain ⟨r₁, h1⟩ := joint (S ⬝ s N k) r
  obtain ⟨r', h2⟩ := nest_visit c N (fun d => J (g ⬝ (S ⬝ s N d))) (g ⬝ (S ⬝ s N k)) (J (g ⬝ (S ⬝ s N k))) k
    (S ⬝ J (g ⬝ (S ⬝ s N k)) ⬝ (S ⬝ new (S ⬝ s N k))) r₁
  rw [← s_nest] at h2
  exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- The third entry when a code is called through `g (S s)` is `S M v`. -/
theorem third (a N c' M G : Term) : ∃ v x₂ x₃ x₄ x₅ x₆, Hd 12 (g ⬝ (S ⬝ l a N) ⬝ (S ⬝ l c' M) ⬝ G)
    (a ⬝ (S ⬝ l c' M) ⬝ (S ⬝ N ⬝ (S ⬝ l c' M)) ⬝ (S ⬝ M ⬝ v) ⬝ x₂ ⬝ x₃ ⬝ x₄ ⬝ x₅ ⬝ x₆) := ⟨_, _, _, _, _, _, .of_runH rfl⟩

/-- `c` is closed and normal. -/
theorem c_normal : Cl (PureSBasics.Open.emb c) ∧ Normal (PureSBasics.Open.emb c) := by
  refine ⟨by simp [c, m, w₀, U, g, PureSBasics.Open.emb, Cl], fun u h => ?_⟩
  simp only [c, m, w₀, U, g, PureSBasics.Open.emb] at h
  repeat' cases ‹PureSBasics.Open.VStep _ _›

/-! ## Another program can see the first state -/

theorem endless_from (N : Term) (k : Nat) (r : List Term) : Race.Endless (on (c ⬝ (S ⬝ s N k)) r) := by
  have key : ∀ j, ∀ k r, ∃ n v, j < n ∧ Hd n (on (c ⬝ (S ⬝ s N k)) r) v := by
    intro j
    induction j with
    | zero => intro k r; obtain ⟨r', h⟩ := round N k r; exact ⟨_, _, by omega, h⟩
    | succ j ih =>
      intro k r
      obtain ⟨r', h⟩ := round N k r
      obtain ⟨n, v, hn, h2⟩ := ih (k + 1) ((S ⬝ N ⬝ (S ⬝ s N (k + 1))) :: r')
      exact ⟨_, v, by omega, h.trans h2⟩
  intro j
  obtain ⟨n, v, hn, h⟩ := key j k r
  exact h.iter.2 j hn

theorem zero_hits : HeadTypes.Hits (s K 0 ⬝ S ⬝ s K 0) := by
  have h : ∃ x y z, Hd 5 (s K 0 ⬝ S ⬝ s K 0) (K ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨5, _, h, rfl⟩

theorem to_code (e e' z : Term) : ∃ G r', Hd 12 (l e (J e') ⬝ S ⬝ l e z) (on (e' ⬝ (S ⬝ l e z) ⬝ G) r') := by
  have h : ∃ G x₁ x₂ x₃ x₄, Hd 12 (l e (J e') ⬝ S ⬝ l e z) (e' ⬝ (S ⬝ l e z) ⬝ G ⬝ x₁ ⬝ x₂ ⬝ x₃ ⬝ x₄) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨G, x₁, x₂, x₃, x₄, h⟩ := h
  exact ⟨G, [x₁, x₂, x₃, x₄], h⟩

theorem succ_endless (N : Term) (k : Nat) : Race.Endless (s N (k + 1) ⬝ S ⬝ s N (k + 1)) := by
  obtain ⟨G, r₁, h1⟩ := to_code (g ⬝ (S ⬝ s N k)) (g ⬝ (S ⬝ s N k)) (J (g ⬝ (S ⬝ s N k)))
  obtain ⟨r', h2⟩ := nest_acts c N (fun d => J (g ⬝ (S ⬝ s N d))) (g ⬝ (S ⬝ s N k)) (J (g ⬝ (S ⬝ s N k))) k G r₁
  rw [← s_nest] at h2
  exact .of_hd (h1.trans h2) (endless_from N (k + 1) ((S ⬝ N ⬝ (S ⬝ s N (k + 1))) :: r'))

/-- **Zero is seen**: with `N = K`, the term `x S x` brings `K` to the head for `x = s_0`, and for no other state. -/
theorem seen (k : Nat) : HeadTypes.Hits (s K 0 ⬝ S ⬝ s K 0) ∧ ¬ HeadTypes.Hits (s K (k + 1) ⬝ S ⬝ s K (k + 1)) :=
  ⟨zero_hits, fun h => (succ_endless K k).not_stops h.stops⟩

/-! ## Sizes and a closed start -/

theorem size_step (N : Term) (k : Nat) : TransferLoop.sz (s N (k + 1)) = 2 * TransferLoop.sz (s N k) + 19 := by
  show (1 + (1 + 1 + (5 + (1 + TransferLoop.sz (s N k))))) + (1 + (1 + (1 + 1 + (5 + (1 + TransferLoop.sz (s N k)))))) = _
  omega

theorem sz_s (N : Term) (k : Nat) : TransferLoop.sz (s N k) < TransferLoop.sz (s N (k + 1)) := by
  rw [size_step]; omega

/-- The states are all different. -/
theorem grows (N : Term) {i j : Nat} (h : i < j) : TransferLoop.sz (s N i) < TransferLoop.sz (s N j) := by
  induction h with
  | refl => exact sz_s N i
  | step _ ih => exact Nat.lt_trans ih (sz_s N _)

theorem pure_U {A M : Term} (hA : PureS A) (hM : PureS M) : PureS (U A M) := .app (.app .S (.app .S hM)) hA

theorem pure_c : PureS c :=
  pure_U pure_g (pure_U (.app .S .S) (pure_U .S (pure_U .S (.app .S (.app (.app .S (.app .S .S)) .S)))))

theorem c_size : TransferLoop.sz c = 22 := rfl

/-- **A closed start**: a pure S-term with `33` leaves, with no end, at `c (S s_k) ⋯` at step `6 k² + 29 k + 11` for every `k`. -/
theorem closed : PureS (g ⬝ l c S ⬝ S) ∧ TransferLoop.sz (g ⬝ l c S ⬝ S) = 33 ∧ Race.Endless (g ⬝ l c S ⬝ S) ∧
    ∀ k : Nat, ∃ r', Hd (6 * (k * k) + 29 * k + 11) (g ⬝ l c S ⬝ S) (on (c ⬝ (S ⬝ s S k) ⬝ (S ⬝ S ⬝ (S ⬝ s S k))) r') :=
  ⟨.app (.app pure_g (.app (.app .S (.app (.app .S .S) pure_c)) (.app .S .S))) .S, rfl, loop_endless S S [], loop S S []⟩

end SelfWrite
