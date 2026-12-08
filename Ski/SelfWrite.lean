import Ski.OpenLetter
open Term HnfS

/-!
# A code that writes its own next letter and opens it (UNIV-P4-FEEDBACK §117)

Notes: `notes/UNIV-P4-FEEDBACK.md` §117; `notes/checks/univ/fb142_reopen.py`, `fb143_selfwrite.py`.

**Setting.**  As in `OpenLetter`: plain head reduction, `Hd n t t'` for `n` head steps, `on t r` for `t` on the list `r`, `J e = S (S S e)`, `l c N = J c (S N)`,
`U A M = S (S M) A`, the opener `g = S (S (S S)) S`, and `w₀ B = U g (U (S S) (U S B))`, which writes `J (g X)` on a visitor `X`.
The code is `c = w₀ (U S (S m))` with `m = S (S S) S` (this `m` is not `Successor.MARK`).

* **The joint** (`joint`): for *every* term `X`, `c X` leads in `23` steps to `g X (S s') (S M (S s')) ⋯` with `M = J (g X)` and `s' = l (g X) M`, all literally.
  So the code has written a letter `s'` whose code is `g X`, and has called that code on the whole new state.  `written`: after `9` steps `s'` is the second argument of `m`.
* **The states** (`s`): `s N 0 = l c N` and `s N (k + 1) = l (g (S (s N k))) (J (g (S (s N k))))`.  They are the states `OpenLetter.nest` for this `M` (`s_nest`).
* **The round** (`round`): for every `N`, `k` and every list below, from `c (S s_k) ⋯` to `c (S s_{k+1}) (S N (S s_{k+1})) ⋯` in `35 + 12 k` steps.
* **The loop** (`loop`): from `g (l c N) t`, the state `c (S s_k) (S N (S s_k)) ⋯` is reached at step `6 k² + 29 k + 11`, for every `k`.
* `loop_endless`: it runs for ever, for every `N`, `t` and every list below.  `rest_never`: for `N = K` the constant `K` never comes to the head.
* `closed`: the start `g (l c S) S` is a pure S-term with `33` leaves.  `grows`: `s N (k + 1)` has more leaves than `s N k`, so the states are all different.

Each round the code is called in full on a state it has written itself; no base is visited, and the second entry holds the same `N` each time.

**What this is not.**  No verdict depends on `k` or on `N`: the rounds differ only in their length and in the term that they carry.  `N` is the same in every round and is never
run; that it could be read and kept by another code is not shown.  The number `k` is in the state as `k` codes, each in the next, and nothing here reads it.  That `c` comes to the
head at no other step is tested for a named code (`k ≤ 40`), not proved.  Nothing is said about universality.
-/

namespace SelfWrite
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter

/-- The part that takes the new state from the second place. -/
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

/-- With `K` as the rest, `K` never comes to the head. -/
theorem rest_never (t : Term) (r : List Term) : ¬ HeadTypes.Hits (on (g ⬝ l c K ⬝ t) r) := fun h => (loop_endless K t r).not_stops h.stops

theorem sz_s (N : Term) (k : Nat) : TransferLoop.sz (s N k) < TransferLoop.sz (s N (k + 1)) := by
  show _ < (1 + (1 + 1 + (5 + (1 + TransferLoop.sz (s N k))))) + _
  omega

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
