import Ski.Race
open Term HnfS

/-!
# Two letters: one that runs the rest twice, one that carries two unknowns (UNIV-P4-FEEDBACK §108)

Notes: `notes/UNIV-P4-FEEDBACK.md` §108, `notes/checks/univ/fb130_compose.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.  `on t r` is `t` applied
to the list `r`.  All letters below are any terms unless said otherwise.

**The composing letter** `D N = S S S (S N)`.
* `D_rule`: `D N v → N T (v T)` in `3` steps, `T = th N v = S (S N) v`: the rest `N` goes whole into the visitor.
* `th_rule`: `T u → N (v u) (u (v u))` in `2` steps.
* `walk`: the number `dn e (k + 1)` (letters `D` on the base `S S e`) on `v` is at its base in `3 (k + 1)` steps, with the thunk `ft e (k + 1) v` on top
  and `pre e k v (ft e (k + 1) v)` second; `ft` and `pre` are explicit nests of `th`.
* `doubles`: `dn e k x s ⋯` has `x` at the head after exactly `7 · 2ᵏ - 5` steps, for every `k`; the first argument of `x` is `s` for `k = 0` and
  `pre e j x (ft e (j + 1) x)` for `k = j + 1`.  `doubles_K`: with `x = K` this is the first arrival of `K`.
* `visits`: this run is put together from the laws `D_rule`, `th_rule` and the base law `S S e X σ → X σ (e X σ)`, and the base law is used exactly
  `2ᵏ` times.

**The letter** `P N = S (S (S S)) N`.
* `P_rule`: `P N z s → z R s (R (z R) s)` in `4` steps, `R = N z`.
* `carry`: `Pᵏ(b) (S S D) s ⋯` is at `b (S S D) s ⋯` after `6 k` steps.  `D`, `s` and `b` are any terms, so `D` and `s` are never run: two sealed
  terms reach the base.
* `mark`: for the word `Pⁱ(S S N)` the run from `(S S D) s ⋯` is at `s (N z s) (D s (N z s)) ⋯`, `z = S S D`, after `6 i + 4` steps: the mark `S S` is found at
  any depth.
* `count`: from `P P (P P) S`, also a closed S-term with `17` leaves (`seventeen`), the state `P P (Pᵏ(P P)) ⋯` is reached at step `4 k²`, for every `k`.
  `endless`: this run never ends.

**What this is not.**  Nothing is decided here: `doubles` ends at `x` for every `k`, and `count` steers itself through its base, as in
`SelfCount`.  There is no round that uses a number and leaves another one that depends on it, no exit, and no law for changing `s` while `D` is
kept.  That other states of the form `S S e ⋯` do not occur is not claimed in `visits`.  Nothing here says anything about universality.
-/

namespace DoubleLetter
open S10 ParityReader ParityStack SteeredLoop

/-! ## The composing letter -/

/-- The composing letter. -/
def D (N : Term) : Term := S ⬝ S ⬝ S ⬝ (S ⬝ N)

/-- The thunk: the rest `N` and the visitor `v`. -/
def th (N v : Term) : Term := S ⬝ (S ⬝ N) ⬝ v

theorem D_rule (N v : Term) : Hd 3 (D N ⬝ v) (N ⬝ th N v ⬝ (v ⬝ th N v)) := .of_runH rfl
theorem th_rule (N v u : Term) : Hd 2 (th N v ⬝ u) (N ⬝ (v ⬝ u) ⬝ (u ⬝ (v ⬝ u))) := .of_runH rfl
theorem base_rule (e X σ : Term) : Hd 2 (S ⬝ S ⬝ e ⬝ X ⬝ σ) (X ⬝ σ ⬝ (e ⬝ X ⬝ σ)) := .of_runH rfl

/-- The number `k`: `k` letters `D` on the base `S S e`. -/
def dn (e : Term) : Nat → Term
  | 0 => S ⬝ S ⬝ e
  | k + 1 => D (dn e k)

/-- The thunk with which `dn e k` on `v` arrives at the base. -/
def ft (e : Term) : Nat → Term → Term
  | 0, v => v
  | k + 1, v => ft e k (th (dn e k) v)

/-- The thunk before the last one. -/
def pre (e : Term) : Nat → Term → Term
  | 0, v => v
  | k + 1, v => pre e k (th (dn e (k + 1)) v)

/-- Runs that use only the three laws; the first number counts the uses of the base law. -/
inductive Use (e : Term) : Nat → Nat → Term → Term → Prop
  | refl (t : Term) : Use e 0 0 t t
  | letter {b n : Nat} {N v t : Term} {r : List Term} : Use e b n (on (N ⬝ th N v ⬝ (v ⬝ th N v)) r) t → Use e b (n + 3) (on (D N ⬝ v) r) t
  | thunk {b n : Nat} {N v u t : Term} {r : List Term} : Use e b n (on (N ⬝ (v ⬝ u) ⬝ (u ⬝ (v ⬝ u))) r) t → Use e b (n + 2) (on (th N v ⬝ u) r) t
  | base {b n : Nat} {X σ t : Term} {r : List Term} : Use e b n (on (X ⬝ σ ⬝ (e ⬝ X ⬝ σ)) r) t → Use e (b + 1) (n + 2) (on (S ⬝ S ⬝ e ⬝ X ⬝ σ) r) t

theorem Use.hd {e : Term} {b n : Nat} {t t' : Term} (h : Use e b n t t') : Hd n t t' := by
  induction h with
  | refl t => exact .refl t
  | letter _ ih => exact (((D_rule _ _).apps _).trans ih).cast (Nat.add_comm ..)
  | thunk _ ih => exact (((th_rule _ _ _).apps _).trans ih).cast (Nat.add_comm ..)
  | base _ ih => exact (((base_rule _ _ _).apps _).trans ih).cast (Nat.add_comm ..)

theorem Use.trans {e : Term} {b n b' n' : Nat} {t t' t'' : Term} (h : Use e b n t t') (h' : Use e b' n' t' t'') :
    Use e (b' + b) (n' + n) t t'' := by
  induction h with
  | refl t => exact h'
  | letter _ ih => exact .letter (ih h')
  | thunk _ ih => exact .thunk (ih h')
  | base _ ih => exact .base (ih h')

theorem Use.cast {e : Term} {b n b' n' : Nat} {t t' : Term} (h : Use e b n t t') (hb : b = b') (hn : n = n') : Use e b' n' t t' := hb ▸ hn ▸ h

/-- **The walk to the base.** -/
theorem walk (e : Term) : ∀ (k : Nat) (v : Term) (r : List Term), ∃ r', Use e 0 (3 * (k + 1)) (on (dn e (k + 1) ⬝ v) r)
    (on (S ⬝ S ⬝ e ⬝ ft e (k + 1) v ⬝ (pre e k v ⬝ ft e (k + 1) v)) r')
  | 0, _, r => ⟨r, .letter (.refl _)⟩
  | k + 1, v, r => by
    obtain ⟨r', h⟩ := walk e k (th (dn e (k + 1)) v) ((v ⬝ th (dn e (k + 1)) v) :: r)
    exact ⟨r', (Use.letter h).cast rfl (by omega)⟩

/-- The first argument of `x` at the end. -/
def arg (e : Term) : Nat → Term → Term → Term
  | 0, _, s => s
  | k + 1, x, _ => pre e k x ⬝ ft e (k + 1) x

/-- From the base law on, if the thunk is known to come back. -/
theorem run_of (e : Term) {d w : Nat} (k : Nat) (back : ∀ (v u : Term) (r : List Term), ∃ r', Use e w d (on (ft e k v ⬝ u) r) (on (v ⬝ u) r'))
    (x s : Term) (r : List Term) : ∃ r', Use e (w + 1) (d + 2 + 3 * k) (on (dn e k ⬝ x ⬝ s) r) (on (x ⬝ arg e k x s) r') := by
  match k, back with
  | 0, back =>
    obtain ⟨r', h⟩ := back x s (_ :: r)
    exact ⟨r', .base h⟩
  | k + 1, back =>
    obtain ⟨r₁, h1⟩ := walk e k x (s :: r)
    obtain ⟨r', h2⟩ := back x (pre e k x ⬝ ft e (k + 1) x) (_ :: r₁)
    exact ⟨r', (h1.trans (.base h2)).cast rfl (by omega)⟩

/-- **The thunk comes back** to `v`, with its argument; the base law is used `2ᵏ - 1` times. -/
theorem back (e : Term) : ∀ k : Nat, ∃ w d, w + 1 = 2 ^ k ∧ d + 3 * k + 7 = 7 * 2 ^ k ∧
    ∀ (v u : Term) (r : List Term), ∃ r', Use e w d (on (ft e k v ⬝ u) r) (on (v ⬝ u) r')
  | 0 => ⟨0, 0, rfl, rfl, fun _ _ r => ⟨r, .refl _⟩⟩
  | k + 1 => by
    obtain ⟨w, d, hw, hd, h⟩ := back e k
    refine ⟨(w + 1) + w, (d + 2 + 3 * k) + 2 + d, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, fun v u r => ?_⟩
    obtain ⟨r₁, h1⟩ := h (th (dn e k) v) u r
    obtain ⟨r', h2⟩ := run_of e k h (v ⬝ u) (u ⬝ (v ⬝ u)) r₁
    exact ⟨_ :: r', h1.trans (.thunk h2)⟩

/-- **`2ᵏ` uses of the base law**, for a number written once. -/
theorem visits (e : Term) (k : Nat) (x s : Term) (r : List Term) :
    ∃ r', Use e (2 ^ k) (7 * 2 ^ k - 5) (on (dn e k ⬝ x ⬝ s) r) (on (x ⬝ arg e k x s) r') := by
  obtain ⟨w, d, hw, hd, h⟩ := back e k
  obtain ⟨r', h1⟩ := run_of e k h x s r
  exact ⟨r', h1.cast hw (by omega)⟩

theorem doubles (e : Term) (k : Nat) (x s : Term) (r : List Term) :
    ∃ r', Hd (7 * 2 ^ k - 5) (on (dn e k ⬝ x ⬝ s) r) (on (x ⬝ arg e k x s) r') :=
  let ⟨r', h⟩ := visits e k x s r
  ⟨r', h.hd⟩

/-- With the marker `K` for `x`: its first arrival. -/
theorem doubles_K (e : Term) (k : Nat) (s : Term) (r : List Term) : FirstK (on (dn e k ⬝ K ⬝ s) r) (7 * 2 ^ k - 5) := by
  obtain ⟨r', h⟩ := doubles e k K s r
  exact UnitNum.firstK_of_hd h (hdK_foldl (_ :: r') rfl)

/-! ## The letter that carries two unknowns -/

/-- The letter `P N = S (S (S S)) N`, as an operator. -/
def P : Term := S ⬝ (S ⬝ (S ⬝ S))

theorem P_rule (N z s : Term) : Hd 4 (P ⬝ N ⬝ z ⬝ s) (z ⬝ (N ⬝ z) ⬝ s ⬝ (N ⬝ z ⬝ (z ⬝ (N ⬝ z)) ⬝ s)) := .of_runH rfl

/-- `k` letters `P` on `b`. -/
def pn (b : Term) : Nat → Term
  | 0 => b
  | k + 1 => P ⬝ pn b k

/-- **Two unknowns to the base.** -/
theorem carry (b z' s : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (6 * k) (on (pn b k ⬝ (S ⬝ S ⬝ z') ⬝ s) r) (on (b ⬝ (S ⬝ S ⬝ z') ⬝ s) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r => by
    have h : ∃ x y, Hd 6 (P ⬝ pn b k ⬝ (S ⬝ S ⬝ z') ⬝ s) (pn b k ⬝ (S ⬝ S ⬝ z') ⬝ s ⬝ x ⬝ y) := ⟨_, _, .of_runH rfl⟩
    obtain ⟨x, y, h⟩ := h
    obtain ⟨r', h'⟩ := carry b z' s k (x :: y :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-- **A mark in the word** `Pⁱ(S S N)`. -/
theorem mark (N z' s : Term) (i : Nat) (r : List Term) : ∃ r', Hd (6 * i + 4) (on (pn (S ⬝ S ⬝ N) i ⬝ (S ⬝ S ⬝ z') ⬝ s) r)
    (on (s ⬝ (N ⬝ (S ⬝ S ⬝ z') ⬝ s) ⬝ (z' ⬝ s ⬝ (N ⬝ (S ⬝ S ⬝ z') ⬝ s))) r') := by
  obtain ⟨r', h⟩ := carry (S ⬝ S ⬝ N) z' s i r
  have h' : Hd 4 (S ⬝ S ⬝ N ⬝ (S ⬝ S ⬝ z') ⬝ s) (s ⬝ (N ⬝ (S ⬝ S ⬝ z') ⬝ s) ⬝ (z' ⬝ s ⬝ (N ⬝ (S ⬝ S ⬝ z') ⬝ s))) := .of_runH rfl
  exact ⟨r', h.trans (h'.apps r')⟩

/-- A visitor that is itself a letter `P E`. -/
theorem pass (b E : Term) : ∀ (k : Nat) (s : Term) (r : List Term),
    ∃ s' r', Hd (8 * k) (on (pn b k ⬝ (P ⬝ E)) (s :: r)) (on (b ⬝ (P ⬝ E)) (s' :: r'))
  | 0, s, r => ⟨s, r, .refl _⟩
  | k + 1, s, r => by
    have h : ∃ s' x y w, Hd 8 (P ⬝ pn b k ⬝ (P ⬝ E) ⬝ s) (pn b k ⬝ (P ⬝ E) ⬝ s' ⬝ x ⬝ y ⬝ w) := ⟨_, _, _, _, .of_runH rfl⟩
    obtain ⟨s₁, x, y, w, h⟩ := h
    obtain ⟨s', r', h'⟩ := pass b E k s₁ (x :: y :: w :: r)
    exact ⟨s', r', ((h.apps r).trans h').cast (by omega)⟩

/-- The base `P P`. -/
def q : Term := P ⬝ P

/-- One round: the number is run on its own successor. -/
theorem round (k : Nat) (s : Term) (r : List Term) :
    ∃ s' r', Hd (8 * k + 4) (on (q ⬝ pn q k) (s :: r)) (on (q ⬝ pn q (k + 1)) (s' :: r')) := by
  have h1 := (P_rule P (pn q k) s).apps r
  obtain ⟨s', r', h2⟩ := pass q (pn q k) k s (_ :: r)
  exact ⟨s', r', (h1.trans h2).cast (by omega)⟩

/-- **The count**: from `P P (P P) S`, the number `k` at step `4 k²`. -/
theorem count : ∀ k : Nat, ∃ s r, Hd (4 * (k * k)) (q ⬝ q ⬝ S) (on (q ⬝ pn q k) (s :: r))
  | 0 => ⟨S, [], .refl _⟩
  | k + 1 => by
    obtain ⟨s₁, r₁, h1⟩ := count k
    obtain ⟨s, r, h2⟩ := round k s₁ r₁
    refine ⟨s, r, (h1.trans h2).cast ?_⟩
    have : (k + 1) * (k + 1) = k * k + k + (k + 1) := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

theorem endless : Race.Endless (q ⬝ q ⬝ S) := by
  intro j
  obtain ⟨s, r, h⟩ := count (j + 1)
  refine h.iter.2 j ?_
  have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
  omega

theorem pure_P : PureS P := .app .S (.app .S (.app .S .S))
theorem pure_start : PureS (q ⬝ q ⬝ S) := .app (.app (.app pure_P pure_P) (.app pure_P pure_P)) .S
theorem seventeen : TransferLoop.sz (q ⬝ q ⬝ S) = 17 := rfl

end DoubleLetter
