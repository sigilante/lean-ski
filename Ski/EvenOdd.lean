import Ski.Register
open Term HnfS

/-!
# Even or odd in the machine, with the number kept; the machine as `S` with one further rule (UNIV-P4-FEEDBACK §124)

Notes: `notes/UNIV-P4-FEEDBACK.md` §123, §124; `notes/checks/univ/fb149_parity.py`, `fb151_branch.py`.

**Setting.**  As in `Travel` and `Register`: the state `g (J cc M) ⋯` runs its tape `M` after 13 steps (`runs`), and `vh x Y ⋯` goes to the state with the tape `Y` in 3 steps (`drop`).
Parts written as variables are arbitrary terms.  **`K` is an inert marker, as in `Race`: its rule is not used.**  `Hits` means that `K` comes to the head.

* **The number** is a tower on `vh`: `T 0 = vh`, `T (n + 1) = S (T n)`.  Each `S` takes the pair `(u, w)` to `(w, u w)` (`tower_step`).
* **`tower_run`**: `T n u w ⋯` goes to the state with the tape `y u w n` in `n + 3` steps, where `y 0 = w`, `y 1 = u w`, `y (k + 2) = y k (y (k + 1))`.
  **The head of `y n` is that of `w` for even `n` and that of `u` for odd `n`** (`y_even`, `y_odd`), with the first argument literal; `y_even_two`, `y_odd_two`: the first two, where they exist.
* **BRANCH**: `B f h = S (S (S (S S)) f) h`, 5 leaves and `f`, `h`.  `branch_rule`: `B f h E` goes to `E (f E) (h E) ⋯` in 5 steps, for every `E`.  From the state with the tape `B f h (T n)`, at step `n + 34`:
  - `branch_odd`: `n` odd: `f (T n) (h (T n)) ⋯`;
  - `branch_even`: `n ≥ 2` even: `h (T n) (f (T n) (h (T n))) ⋯`;
  - `branch_zero`: `n = 0`: `h (T 0) X ⋯`, with `X = S (J cc (h (T 0)))` the whole state.

  So one copy of the number is used up, and the side that is called gets the number `T n` itself, literally, as its first argument.  The second argument differs: an `h` that uses it can treat `0` differently.
* **Back to a state** (`back_odd`, `back_even`): with the sides `S vh M` and `S vh M'` the run goes to the state with the tape `M (T n)` for odd `n` and `M' (T n)` for even `n`, `0` included, in `n + 38` steps,
  for all `M`, `M'`.  This does not close a loop: `M` and `M'` are parts of the branch that calls them, so neither contains it.
* **A verdict** (`parity_hits`, `parity_stops`): with `f = K` and the pure S term `h = lp` (35 leaves), whose run is endless on every argument, the terms `Fam n` over `S` and exactly one `K` (`fam_SK`, `fam_oneK`)
  bring `K` to the head if and only if `n` is odd; for even `n` the run is endless.

**What is new here.**  Not parity as a stopping set: `Divide.divides_stops` with `k = 1` already has it (`old_parity`).  Nor does the choice need `vh` or a state: the plain towers `Pt k = S (S (⋯ S))` call
`f` for even `k ≥ 2` and `h` for odd `k ≥ 3`, on the number itself, in `k + 6` steps (`plain_even`, `plain_odd`).  New are: the number is kept, the sides are arbitrary programs, and `vh` as base gives a clean state.

**The machine as a rewriting system** (`A`, `Go`, `Gos`).  Terms over `S`, `O`, atoms and `X`, with the head rules `S a b c r → a c (b c) r` (cost 1) and `O x Y r → Y (ξ Y)` (cost 16; all of `r` is forgotten).
The system is deterministic (`go_det`).  There are two versions, by the choice of the further argument `ξ Y`.
* **`lit`: the argument that pure S really supplies**, `S (J cc Y)`.  `run_lit`: what the system does from `M (lit M)`, the pure S state with the tape `M` does, 13 steps later and with the same cost; the term reached is
  the reading of the abstract term, literally, with further entries below.  `O` is read as `vh` and the atom `i` as any term `ρ i`.  `atom_lit`: an atom at the head, with its literal arguments.
  `endless_lit`: an endless run gives an endless run.
  **`atom_iff`: if the abstract run never gets stuck (`Free`: every term it reaches has an atom at the head or a next step), then with all atoms read as `K`, `K` comes to the head in pure S if and only if an atom
  comes to the head in the system.**  Which atom it is, and when, is then given by `atom_lit` and `go_det`.
* **`hole`: an unknown `X` without a rule**, as in the scripts.  `simulate`, `simulate_atom`: the same for a run that does not need to know `X`; each `X` is read as some term, and two of them may differ.
  `abs_tower`: `tower_run` in both versions.

**The end of an abstract run is not an answer.**  The system knows one further argument, pure S has more.  On the tape `S a` the system is stuck at once, with no atom at the head (`stuck`), but pure S brings
`a` to the head at step 14 (`but_hits`).  The same can happen when `X` comes to the head in the version `hole`.  For an equivalence without `Free` the system would need all further arguments of a state.

**What this is not.**  This is a branch, not a round: no program here goes back to the branch, so there is no second decision; no new number is made or halved.  The number is given at the start.  There is no stop signal
in pure S: `K` is a marker that was planted.  If atoms are read as terms with `K` or `I`, the run is one of those terms, not of pure S.  Nothing is said about universality.
-/

namespace EvenOdd
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter Travel Register
open HeadTypes (Hits)

/-! ## The number -/

/-- A tower on `vh`. -/
def T : Nat → Term
  | 0 => vh
  | n + 1 => S ⬝ T n

/-- What `T n u w` writes. -/
def y (u w : Term) : Nat → Term
  | 0 => w
  | 1 => u ⬝ w
  | k + 2 => y u w k ⬝ y u w (k + 1)

/-- One `S` takes the pair `(u, w)` to `(w, u w)`. -/
theorem tower_step (n : Nat) (u w : Term) : Hd 1 (T (n + 1) ⬝ u ⬝ w) (T n ⬝ w ⬝ (u ⬝ w)) := half_rule (T n) u w

theorem y_shift (u w : Term) : ∀ n, y w (u ⬝ w) n = y u w (n + 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show y w (u ⬝ w) k ⬝ y w (u ⬝ w) (k + 1) = y u w (k + 1) ⬝ y u w (k + 2)
    rw [y_shift u w k, y_shift u w (k + 1)]

/-- **The tower writes `y n`**, in `n + 3` steps. -/
theorem tower_run : ∀ (n : Nat) (u w : Term) (r : List Term), ∃ t' r',
    Hd (n + 3) (on (T n ⬝ u ⬝ w) r) (on (g ⬝ (J cc ⬝ y u w n) ⬝ t') r')
  | 0, u, w, r => let ⟨t', r', h⟩ := drop u w r; ⟨t', r', h.cast (by omega)⟩
  | n + 1, u, w, r => by
    obtain ⟨t', r', h⟩ := tower_run n w (u ⬝ w) r
    rw [y_shift] at h
    exact ⟨t', r', (((tower_step n u w).apps r).trans h).cast (by omega)⟩

theorem on_snoc (t : Term) (l : List Term) (a : Term) : on t l ⬝ a = on t (l ++ [a]) := by
  rw [on, on, List.foldl_append]; rfl

/-- Two steps of `y` add arguments on the right, so the front stays. -/
theorem y_front (u w : Term) (n : Nat) : ∀ k, ∃ l, y u w (n + 2 * k) = on (y u w n) l
  | 0 => ⟨[], rfl⟩
  | k + 1 =>
    let ⟨l, h⟩ := y_front u w n k
    ⟨l ++ [y u w (n + 2 * k + 1)], by
      show y u w (n + 2 * k) ⬝ y u w (n + 2 * k + 1) = _
      rw [h, on_snoc]⟩

/-- **Odd**: `u` is at the head, on `w`. -/
theorem y_odd (u w : Term) (k : Nat) : ∃ l, y u w (2 * k + 1) = on (u ⬝ w) l := by
  rw [Nat.add_comm]; exact y_front u w 1 k
/-- **Even, not zero**: `w` is at the head, on `u w`. -/
theorem y_even (u w : Term) (k : Nat) : ∃ l, y u w (2 * k + 2) = on (w ⬝ (u ⬝ w)) l := by
  rw [Nat.add_comm]; exact y_front u w 2 k
theorem y_odd_two (u w : Term) (k : Nat) : ∃ l, y u w (2 * k + 3) = on (u ⬝ w ⬝ (w ⬝ (u ⬝ w))) l := by
  rw [Nat.add_comm]; exact y_front u w 3 k
theorem y_even_two (u w : Term) (k : Nat) : ∃ l, y u w (2 * k + 4) = on (w ⬝ (u ⬝ w) ⬝ (u ⬝ w ⬝ (w ⬝ (u ⬝ w)))) l := by
  rw [Nat.add_comm]; exact y_front u w 4 k

/-! ## The branch -/

/-- Call `f` or `h` on the number. -/
def B (f h : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ f) ⬝ h

/-- `E` is run on `f E` and `h E`, for every `E`. -/
theorem branch_rule (f h E : Term) : ∃ x, Hd 5 (B f h ⬝ E) (E ⬝ (f ⬝ E) ⬝ (h ⬝ E) ⬝ x) := ⟨_, .of_runH rfl⟩

/-- The state with the tape `B f h (T n)` goes to the state with the tape `y n`. -/
theorem branch_state (f h : Term) (n : Nat) : Rd (n + 21) (B f h ⬝ T n) (y (f ⬝ T n) (h ⬝ T n) n) :=
  Rd.cast (.of (n := 5 + (n + 3)) fun x₁ x₂ r =>
    let ⟨x, h1⟩ := branch_rule f h (T n)
    let ⟨t', r', h2⟩ := tower_run n (f ⬝ T n) (h ⬝ T n) (x :: x₁ :: x₂ :: r)
    ⟨t', r', (h1.apps (x₁ :: x₂ :: r)).trans h2⟩) (by omega)

/-- Then `y n` is run on the whole state. -/
theorem branch_run (f h : Term) (n : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (n + 34) (on (g ⬝ (J cc ⬝ (B f h ⬝ T n)) ⬝ t) r) (on (y (f ⬝ T n) (h ⬝ T n) n ⬝ (S ⬝ (J cc ⬝ y (f ⬝ T n) (h ⬝ T n) n))) r') :=
  let ⟨t₁, r₁, h1⟩ := branch_state f h n t r
  let ⟨r', h2⟩ := runs (y (f ⬝ T n) (h ⬝ T n) n) t₁ r₁
  ⟨_ :: r', (h1.trans h2).cast (by omega)⟩

theorem on_on (t : Term) (l : List Term) (a : Term) (r : List Term) : on (on t l ⬝ a) r = on t (l ++ a :: r) := by
  rw [on, on, on, List.foldl_append]; rfl

/-- **Odd: `f` is called on the number itself.** -/
theorem branch_odd (f h : Term) (k : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (2 * k + 1 + 34) (on (g ⬝ (J cc ⬝ (B f h ⬝ T (2 * k + 1))) ⬝ t) r) (on (f ⬝ T (2 * k + 1) ⬝ (h ⬝ T (2 * k + 1))) r') := by
  obtain ⟨r₁, h1⟩ := branch_run f h (2 * k + 1) t r
  obtain ⟨l, hl⟩ := y_odd (f ⬝ T (2 * k + 1)) (h ⬝ T (2 * k + 1)) k
  rw [hl, on_on] at h1
  exact ⟨_, h1⟩

/-- **Even, not zero: `h` is called on the number itself.** -/
theorem branch_even (f h : Term) (k : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (2 * k + 2 + 34) (on (g ⬝ (J cc ⬝ (B f h ⬝ T (2 * k + 2))) ⬝ t) r)
      (on (h ⬝ T (2 * k + 2) ⬝ (f ⬝ T (2 * k + 2) ⬝ (h ⬝ T (2 * k + 2)))) r') := by
  obtain ⟨r₁, h1⟩ := branch_run f h (2 * k + 2) t r
  obtain ⟨l, hl⟩ := y_even (f ⬝ T (2 * k + 2)) (h ⬝ T (2 * k + 2)) k
  rw [hl, on_on] at h1
  exact ⟨_, h1⟩

/-- **Zero**: `h` is called on the number and the whole state. -/
theorem branch_zero (f h t : Term) (r : List Term) : ∃ r',
    Hd 34 (on (g ⬝ (J cc ⬝ (B f h ⬝ T 0)) ⬝ t) r) (on (h ⬝ T 0 ⬝ (S ⬝ (J cc ⬝ (h ⬝ T 0)))) r') := branch_run f h 0 t r

/-- For every even number: `h` on the number and one further entry. -/
theorem branch_even_any (f h : Term) (k : Nat) (t : Term) (r : List Term) : ∃ x r',
    Hd (2 * k + 34) (on (g ⬝ (J cc ⬝ (B f h ⬝ T (2 * k))) ⬝ t) r) (on (h ⬝ T (2 * k) ⬝ x) r') := by
  cases k with
  | zero => exact ⟨_, branch_zero f h t r⟩
  | succ k => exact ⟨_, branch_even f h k t r⟩

/-! ## Sides that go back to a state -/

/-- The side `S vh M` goes to the state with the tape `M E`, if it has a second argument. -/
theorem side (M E z : Term) (r : List Term) : ∃ t' r', Hd 4 (on (S ⬝ vh ⬝ M ⬝ E ⬝ z) r) (on (g ⬝ (J cc ⬝ (M ⬝ E)) ⬝ t') r') :=
  let ⟨t', r', h⟩ := drop E (M ⬝ E) (z :: r)
  ⟨t', r', ((half_rule vh M E).apps (z :: r)).trans h⟩

/-- **Odd: the next tape is `M` on the number.** -/
theorem back_odd (M M' : Term) (k : Nat) : Rd (2 * k + 1 + 38) (B (S ⬝ vh ⬝ M) (S ⬝ vh ⬝ M') ⬝ T (2 * k + 1)) (M ⬝ T (2 * k + 1)) := fun t r =>
  let ⟨r₁, h1⟩ := branch_odd (S ⬝ vh ⬝ M) (S ⬝ vh ⬝ M') k t r
  let ⟨t', r', h2⟩ := side M _ _ r₁
  ⟨t', r', h1.trans h2⟩

/-- **Even, zero included: the next tape is `M'` on the number.** -/
theorem back_even (M M' : Term) (k : Nat) : Rd (2 * k + 38) (B (S ⬝ vh ⬝ M) (S ⬝ vh ⬝ M') ⬝ T (2 * k)) (M' ⬝ T (2 * k)) := fun t r =>
  let ⟨x, r₁, h1⟩ := branch_even_any (S ⬝ vh ⬝ M) (S ⬝ vh ⬝ M') k t r
  let ⟨t', r', h2⟩ := side M' _ x r₁
  ⟨t', r', h1.trans h2⟩

/-! ## Plain towers choose as well -/

/-- A tower on `S`: no `vh`. -/
def Pt : Nat → Term
  | 0 => S
  | n + 1 => S ⬝ Pt n

theorem plain : ∀ (n : Nat) (u w z : Term), ∃ x, Hd (n + 2) (Pt (n + 1) ⬝ u ⬝ w ⬝ z) (y u w n ⬝ z ⬝ x)
  | 0, u, w, z => ⟨_, ((half_rule S u w).apps [z]).trans (half_rule w (u ⬝ w) z)⟩
  | n + 1, u, w, z => by
    obtain ⟨x, h⟩ := plain n w (u ⬝ w) z
    rw [y_shift] at h
    exact ⟨x, (((half_rule (Pt (n + 1)) u w).apps [z]).trans h).cast (by omega)⟩

theorem plain_run (f h z : Term) (n : Nat) (r : List Term) : ∃ x q,
    Hd (n + 7) (on (B f h ⬝ Pt (n + 1) ⬝ z) r) (on (y (f ⬝ Pt (n + 1)) (h ⬝ Pt (n + 1)) n ⬝ x) (q :: z :: r)) :=
  let ⟨x, h1⟩ := branch_rule f h (Pt (n + 1))
  let ⟨q, h2⟩ := plain n (f ⬝ Pt (n + 1)) (h ⬝ Pt (n + 1)) x
  ⟨x, q, ((h1.trans h2).apps (z :: r)).cast (by omega)⟩

/-- For `k ≥ 2` even, `f` is called on the plain tower itself. -/
theorem plain_even (f h z : Term) (k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 2 + 6) (on (B f h ⬝ Pt (2 * k + 2) ⬝ z) r) (on (f ⬝ Pt (2 * k + 2)) r') := by
  obtain ⟨x, q, e⟩ := plain_run f h z (2 * k + 1) r
  obtain ⟨l, hl⟩ := y_odd (f ⬝ Pt (2 * k + 2)) (h ⬝ Pt (2 * k + 2)) k
  rw [hl, on_on] at e
  exact ⟨_ :: _, e⟩

/-- For `k ≥ 3` odd, `h` is. -/
theorem plain_odd (f h z : Term) (k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 3 + 6) (on (B f h ⬝ Pt (2 * k + 3) ⬝ z) r) (on (h ⬝ Pt (2 * k + 3)) r') := by
  obtain ⟨x, q, e⟩ := plain_run f h z (2 * k + 2) r
  obtain ⟨l, hl⟩ := y_even (f ⬝ Pt (2 * k + 3)) (h ⬝ Pt (2 * k + 3)) k
  rw [hl, on_on] at e
  exact ⟨_ :: _, e⟩

/-! ## A verdict -/

/-- A pure S term whose run is endless on every argument: it starts the loop of `SelfWrite`. -/
def lp : Term := U S (U (J SelfWrite.c) g)

theorem lp_endless (E : Term) (r : List Term) : Race.Endless (on (lp ⬝ E) r) := by
  have h : ∃ a b, Hd 4 (lp ⬝ E) (g ⬝ l SelfWrite.c E ⬝ a ⬝ b) :=
    ⟨_, _, (U_rule S (U (J SelfWrite.c) g) E).trans ((U_rule (J SelfWrite.c) g (S ⬝ E)).apps [_])⟩
  obtain ⟨a, b, h⟩ := h
  exact .of_hd (h.apps r) (SelfWrite.loop_endless E a (b :: r))

theorem hdK_on : ∀ (l : List Term) (t : Term), hdK t = true → hdK (on t l) = true
  | [], _, h => h
  | a :: l, t, h => hdK_on l (t ⬝ a) h

/-- The family: `K` is called if `n` is odd, the endless `lp` if it is even. -/
def Fam (n : Nat) : Term := g ⬝ (J cc ⬝ (B K lp ⬝ T n)) ⬝ S

theorem fam_odd (k : Nat) : Hits (Fam (2 * k + 1)) := by
  obtain ⟨r', h⟩ := branch_odd K lp k S []
  exact ⟨_, _, h, hdK_on r' _ rfl⟩

theorem fam_even (k : Nat) : Race.Endless (Fam (2 * k)) := by
  obtain ⟨x, r', h⟩ := branch_even_any K lp k S []
  exact .of_hd h (lp_endless _ (x :: r'))

/-- **`K` comes to the head if and only if `n` is odd.** -/
theorem parity_hits (n : Nat) : Hits (Fam n) ↔ n % 2 = 1 := by
  rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with e | e
  · rw [e]; exact ⟨fun h => absurd h.stops (fam_even _).not_stops, fun h => absurd h (by omega)⟩
  · rw [e]; exact ⟨fun _ => by omega, fun _ => fam_odd _⟩

/-- The same for stopping, with `K` inert. -/
theorem parity_stops (n : Nat) : Race.Stops (Fam n) ↔ n % 2 = 1 := by
  rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with e | e
  · rw [e]; exact ⟨fun h => absurd h (fam_even _).not_stops, fun h => absurd h (by omega)⟩
  · rw [e]; exact ⟨fun _ => by omega, fun _ => (fam_odd _).stops⟩

theorem pure_T : ∀ n, PureS (T n)
  | 0 => pure_vh
  | n + 1 => .app .S (pure_T n)
theorem pure_lp : PureS lp := SelfWrite.pure_U .S (SelfWrite.pure_U (.app .S (.app (.app .S .S) SelfWrite.pure_c)) pure_g)

/-- The terms of the family are over `S` and `K`. -/
theorem fam_SK (n : Nat) : Race.SK (Fam n) :=
  .app (.app (.of_pure pure_g) (.app (.of_pure (Travel.pure_J (.app .S .S)))
    (.app (.app (.app .S (.app (.app .S (.app .S (.app .S .S))) .K)) (.of_pure pure_lp)) (.of_pure (pure_T n))))) .S

theorem nK_pure {t : Term} (h : PureS t) : Race.nK t = 0 := by
  induction h with
  | S => rfl
  | app _ _ a b => show _ + _ = 0; rw [a, b]

/-- There is exactly one `K`. -/
theorem fam_oneK (n : Nat) : Race.nK (Fam n) = 1 := by
  have h := nK_pure (pure_T n)
  show 0 + (0 + (0 + 1 + 0 + Race.nK (T n))) + 0 = 1
  rw [h]

/-- Parity as a stopping set is in `Divide`. -/
theorem old_parity (l : Nat) : Race.Stops (Divide.T 1 l) ↔ l % 2 = 1 := (Divide.divides_stops 1 l).trans (Divide.dvd_iff 1 l)

theorem sz_T : ∀ n, TransferLoop.sz (T n) = n + 13
  | 0 => rfl
  | n + 1 => by
    have h := sz_T n
    show 1 + TransferLoop.sz (T n) = _
    omega

theorem sz_lp : TransferLoop.sz lp = 35 := rfl
/-- `Fam n` has `n + 65` leaves. -/
theorem sz_Fam (n : Nat) : TransferLoop.sz (Fam n) = n + 65 := by
  have h := sz_T n
  show 5 + (5 + (41 + TransferLoop.sz (T n))) + 1 = _
  omega

/-! ## The machine as `S` with one further rule -/

/-- Terms over `S`, `O`, atoms, and an entry `X` without a rule. -/
inductive A
  | s | o | X
  | at (i : Nat)
  | app (f x : A)

abbrev aon (t : A) (r : List A) : A := r.foldl A.app t

/-- The further argument that pure S supplies: `S (J cc Y)`. -/
def lit (Y : A) : A := .app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) Y)
/-- An unknown in its place. -/
def hole (_ : A) : A := .X

/-- One head step, with its cost in pure S.  `O x Y` goes on with `Y`, on the further argument `ξ Y`, and forgets everything below. -/
inductive Go (ξ : A → A) : Nat → A → A → Prop
  | s (a b c : A) (r : List A) : Go ξ 1 (aon (.app (.app (.app .s a) b) c) r) (aon (.app (.app a c) (.app b c)) r)
  | o (x Y : A) (r : List A) : Go ξ 16 (aon (.app (.app .o x) Y) r) (.app Y (ξ Y))

inductive Gos (ξ : A → A) : Nat → A → A → Prop
  | refl (M : A) : Gos ξ 0 M M
  | step {n m : Nat} {M M' M'' : A} : Go ξ n M M' → Gos ξ m M' M'' → Gos ξ (n + m) M M''

theorem Gos.snoc {ξ : A → A} {n m : Nat} {M M' M'' : A} (h : Gos ξ n M M') (h' : Go ξ m M' M'') : Gos ξ (n + m) M M'' := by
  induction h with
  | refl _ => rw [Nat.add_comm]; exact .step h' (.refl _)
  | step h1 _ ih => rw [Nat.add_assoc]; exact .step h1 (ih h')

theorem Go.pos {ξ : A → A} {n : Nat} {M M' : A} (h : Go ξ n M M') : 1 ≤ n := by
  cases h with
  | s => exact Nat.le_refl 1
  | o => decide

/-! ### The system is deterministic -/

def hA : A → A
  | .app f _ => hA f
  | M => M
def args : A → List A
  | .app f x => args f ++ [x]
  | _ => []
theorem hA_on : ∀ (r : List A) (M : A), hA (aon M r) = hA M
  | [], _ => rfl
  | N :: r, M => hA_on r (.app M N)
theorem args_on : ∀ (r : List A) (M : A), args (aon M r) = args M ++ r
  | [], _ => (List.append_nil _).symm
  | N :: r, M => by
    rw [show aon M (N :: r) = aon (.app M N) r from rfl, args_on r]
    show (args M ++ [N]) ++ r = _
    rw [List.append_assoc]; rfl

/-- There is at most one step. -/
theorem go_det {ξ : A → A} {n m : Nat} {M M₁ M₂ : A} (h : Go ξ n M M₁) (h' : Go ξ m M M₂) : n = m ∧ M₁ = M₂ := by
  generalize e : M = Q at h'
  cases h with
  | s a b c r =>
    cases h' with
    | s a' b' c' r' =>
      have := congrArg args e
      rw [args_on, args_on] at this
      injection this with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
      subst h1; subst h2; subst h3; subst h4; exact ⟨rfl, rfl⟩
    | o x Y r' => have := congrArg hA e; rw [hA_on, hA_on] at this; cases this
  | o x Y r =>
    cases h' with
    | s a' b' c' r' => have := congrArg hA e; rw [hA_on, hA_on] at this; cases this
    | o x' Y' r' =>
      have := congrArg args e
      rw [args_on, args_on] at this
      injection this with h1 h2; injection h2 with h2 h3
      subst h2; exact ⟨rfl, rfl⟩

/-! ### The literal version -/

/-- The reading: `O` as `vh`, the atom `i` as `ρ i`.  (`X` does not occur in the literal version; it is read as `S`.) -/
def tr (ρ : Nat → Term) : A → Term
  | .s => S
  | .o => vh
  | .X => S
  | .at i => ρ i
  | .app M N => tr ρ M ⬝ tr ρ N

theorem tr_on (ρ : Nat → Term) : ∀ (r : List A) (M : A), tr ρ (aon M r) = on (tr ρ M) (r.map (tr ρ))
  | [], _ => rfl
  | N :: r, M => tr_on ρ r (.app M N)

/-- One step of the system is a run of pure S between the readings. -/
theorem Go.lit {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Go lit n M M') (r : List Term) : ∃ r', Hd n (on (tr ρ M) r) (on (tr ρ M') r') := by
  cases h with
  | s a b c q => rw [tr_on, tr_on]; exact ⟨r, ((half_rule _ _ _).apps _).apps r⟩
  | o x Y q =>
    rw [tr_on]
    obtain ⟨t₁, r₁, e1⟩ := drop (tr ρ x) (tr ρ Y) (q.map (tr ρ) ++ r)
    obtain ⟨r₂, e2⟩ := runs (tr ρ Y) t₁ r₁
    refine ⟨(tr ρ Y ⬝ uu cc (tr ρ Y)) :: r₂, ?_⟩
    have e := e1.trans e2
    rwa [on, List.foldl_append] at e

theorem Gos.lit {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Gos lit n M M') : ∀ r, ∃ r', Hd n (on (tr ρ M) r) (on (tr ρ M') r') := by
  induction h with
  | refl _ => exact fun r => ⟨r, .refl _⟩
  | step h1 _ ih =>
    intro r
    obtain ⟨r₁, e1⟩ := h1.lit r
    obtain ⟨r₂, e2⟩ := ih r₁
    exact ⟨r₂, e1.trans e2⟩

/-- **What the system does from `M (lit M)`, the pure S state with the tape `M` does**, 13 steps later, with the same cost, and literally. -/
theorem run_lit (ρ : Nat → Term) {n : Nat} {M M' : A} (h : Gos lit n (.app M (lit M)) M') (t : Term) (r : List Term) :
    ∃ r', Hd (13 + n) (on (g ⬝ (J cc ⬝ tr ρ M) ⬝ t) r) (on (tr ρ M') r') :=
  let ⟨r₁, e1⟩ := runs (tr ρ M) t r
  let ⟨r', e2⟩ := h.lit (_ :: r₁)
  ⟨r', e1.trans e2⟩

/-- **An atom at the head** of the system is at the head of the pure S run, with the same arguments. -/
theorem atom_lit (ρ : Nat → Term) {n i : Nat} {M : A} {q : List A} (h : Gos lit n (.app M (lit M)) (aon (.at i) q)) (t : Term) (r : List Term) :
    ∃ r', Hd (13 + n) (on (g ⬝ (J cc ⬝ tr ρ M) ⬝ t) r) (on (on (ρ i) (q.map (tr ρ))) r') :=
  let ⟨r', e⟩ := run_lit ρ h t r
  ⟨r', by rw [tr_on] at e; exact e⟩

/-- **An endless run of the system is an endless run of pure S.** -/
theorem endless_lit (ρ : Nat → Term) {M : A} (h : ∀ k, ∃ n M', k ≤ n ∧ Gos lit n (.app M (lit M)) M') (t : Term) (r : List Term) :
    Race.Endless (on (g ⬝ (J cc ⬝ tr ρ M) ⬝ t) r) := fun j =>
  let ⟨_, _, hn, h⟩ := h (j + 1)
  let ⟨_, e⟩ := run_lit ρ h t r
  e.iter.2 j (by omega)

/-- The run from `M` never gets stuck: each term it reaches has an atom at the head or a next step. -/
def Free (ξ : A → A) (M : A) : Prop := ∀ n M', Gos ξ n M M' → (∃ i q, M' = aon (.at i) q) ∨ ∃ m M'', Go ξ m M' M''

/-- Such a run comes to an atom or goes on as long as we like. -/
theorem Free.far {ξ : A → A} {M : A} (h : Free ξ M) : ∀ k, (∃ n i q, Gos ξ n M (aon (.at i) q)) ∨ ∃ n M', k ≤ n ∧ Gos ξ n M M'
  | 0 => .inr ⟨0, M, Nat.le_refl 0, .refl M⟩
  | k + 1 => by
    rcases h.far k with h1 | ⟨n, M', hn, h1⟩
    · exact .inl h1
    · rcases h n M' h1 with ⟨i, q, rfl⟩ | ⟨m, M'', h2⟩
      · exact .inl ⟨n, i, q, h1⟩
      · have := h2.pos
        exact .inr ⟨n + m, M'', by omega, h1.snoc h2⟩

theorem not_both : ∀ {t : Term}, hdK t = true → hdS t = true → False
  | .app f _, h, h' => not_both (t := f) h h'

/-- **If the abstract run never gets stuck, an atom comes to the head in the system if and only if `K`, put for the atoms, comes to the head in pure S.** -/
theorem atom_iff {M : A} (h : Free lit (.app M (lit M))) (t : Term) (r : List Term) :
    Hits (on (g ⬝ (J cc ⬝ tr (fun _ => K) M) ⬝ t) r) ↔ ∃ n i q, Gos lit n (.app M (lit M)) (aon (.at i) q) := by
  constructor
  · rintro ⟨N, v, h1, h2⟩
    rcases h.far (N + 1) with h3 | ⟨n, M', hn, h3⟩
    · exact h3
    · obtain ⟨r', e⟩ := run_lit (fun _ => K) h3 t r
      obtain ⟨w, hw, hs⟩ := e.iter.2 N (by omega)
      rw [h1.iter.1] at hw
      injection hw with hw
      exact (not_both h2 (hw ▸ hs)).elim
  · rintro ⟨n, i, q, h1⟩
    obtain ⟨r', e⟩ := atom_lit (fun _ => K) h1 t r
    exact ⟨_, _, e, hdK_on _ _ (hdK_on _ _ rfl)⟩

/-! ### Where the system is stuck, pure S need not be -/

/-- On the tape `S a` there is no step, in either version, and no atom at the head. -/
theorem stuck {ξ : A → A} {n : Nat} {a x M' : A} (h : Gos ξ n (.app (.app .s a) x) M') : M' = .app (.app .s a) x := by
  generalize e : A.app (.app .s a) x = Q at h
  cases h with
  | refl => rfl
  | step h1 _ =>
    cases h1 with
    | s a' b c r => have := congrArg args e; rw [args_on] at this; injection this with _ h; injection h with _ h; cases h
    | o x' Y r => have := congrArg hA e; rw [hA_on] at this; cases this

/-- Pure S brings `a` to the head, at step 14. -/
theorem but_hits : Hits (g ⬝ (J cc ⬝ tr (fun _ => K) (.app .s (.at 0))) ⬝ S) := ⟨14, _, .of_runH rfl, rfl⟩

/-! ### The version with an unknown `X` -/

/-- `Re ρ M t`: the pure S term `t` reads `M`: `O` as `vh`, the atom `i` as `ρ i`, and each `X` as some term; two of them may differ. -/
inductive Re (ρ : Nat → Term) : A → Term → Prop
  | s : Re ρ .s S
  | o : Re ρ .o vh
  | X (t : Term) : Re ρ .X t
  | at (i : Nat) : Re ρ (.at i) (ρ i)
  | app {M N : A} {t u : Term} : Re ρ M t → Re ρ N u → Re ρ (.app M N) (t ⬝ u)

theorem Re.tr (ρ : Nat → Term) : ∀ M, Re ρ M (tr ρ M)
  | .s => .s
  | .o => .o
  | .X => .X _
  | .at i => .at i
  | .app M N => .app (Re.tr ρ M) (Re.tr ρ N)

/-- No `X`. -/
def noX : A → Bool
  | .X => false
  | .app M N => noX M && noX N
  | _ => true

/-- Without `X` there is only one reading. -/
theorem Re.uniq {ρ : Nat → Term} {M : A} {t : Term} (h : Re ρ M t) : noX M = true → t = EvenOdd.tr ρ M := by
  induction h with
  | s => exact fun _ => rfl
  | o => exact fun _ => rfl
  | X => exact fun h => nomatch h
  | «at» => exact fun _ => rfl
  | app _ _ ih1 ih2 =>
    intro h
    rw [noX, Bool.and_eq_true] at h
    rw [ih1 h.1, ih2 h.2]; rfl

/-- The same for lists of arguments. -/
inductive Rl (ρ : Nat → Term) : List A → List Term → Prop
  | nil : Rl ρ [] []
  | cons {M : A} {t : Term} {r : List A} {ts : List Term} : Re ρ M t → Rl ρ r ts → Rl ρ (M :: r) (t :: ts)

theorem Re.on {ρ : Nat → Term} {r : List A} {ts : List Term} (h : Rl ρ r ts) : ∀ {M : A} {t : Term}, Re ρ M t → Re ρ (aon M r) (on t ts) := by
  induction h with
  | nil => exact id
  | cons h1 _ ih => exact fun h => ih (.app h h1)

theorem Re.on_inv {ρ : Nat → Term} : ∀ {r : List A} {M : A} {t : Term}, Re ρ (aon M r) t → ∃ t₀ ts, t = SteeredLoop.on t₀ ts ∧ Re ρ M t₀ ∧ Rl ρ r ts
  | [], _, t, h => ⟨t, [], rfl, h, .nil⟩
  | N :: r, M, _, h => by
    obtain ⟨t₁, ts, rfl, h1, h2⟩ := Re.on_inv (r := r) (M := .app M N) h
    cases h1 with
    | @app _ _ t u a b => exact ⟨t, u :: ts, rfl, a, .cons b h2⟩

/-- One step of the system is a run of pure S. -/
theorem Go.sim {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Go hole n M M') {t : Term} (ht : Re ρ M t) (r : List Term) :
    ∃ t' r', Hd n (on t r) (on t' r') ∧ Re ρ M' t' := by
  cases h with
  | s a b c q =>
    obtain ⟨_, ts, rfl, h1, h2⟩ := Re.on_inv ht
    cases h1 with | app h1 hc => cases h1 with | app h1 hb => cases h1 with | app h1 ha => cases h1 with | s =>
      exact ⟨_, r, ((half_rule _ _ _).apps ts).apps r, .on h2 (.app (.app ha hc) (.app hb hc))⟩
  | o x Y q =>
    obtain ⟨_, ts, rfl, h1, h2⟩ := Re.on_inv ht
    cases h1 with | @app _ _ _ z h1 hY => cases h1 with | @app _ _ _ w h1 hx => cases h1 with | o =>
      obtain ⟨t₁, r₁, e1⟩ := drop w z (ts ++ r)
      obtain ⟨r₂, e2⟩ := runs z t₁ r₁
      refine ⟨z ⬝ (S ⬝ (J cc ⬝ z)), (z ⬝ uu cc z) :: r₂, ?_, .app hY (.X _)⟩
      have e := e1.trans e2
      rwa [on, List.foldl_append] at e

theorem Gos.sim {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Gos hole n M M') : ∀ {t : Term}, Re ρ M t → ∀ r : List Term,
    ∃ t' r', Hd n (on t r) (on t' r') ∧ Re ρ M' t' := by
  induction h with
  | refl _ => exact fun ht r => ⟨_, r, .refl _, ht⟩
  | step h1 _ ih =>
    intro t ht r
    obtain ⟨t₁, r₁, e1, g1⟩ := h1.sim ht r
    obtain ⟨t₂, r₂, e2, g2⟩ := ih g1 r₁
    exact ⟨t₂, r₂, e1.trans e2, g2⟩

/-- What the system does from `M X`, without a rule for `X`, the pure S state with the tape `M` does, 13 steps later and with the same cost, for every reading of the atoms. -/
theorem simulate (ρ : Nat → Term) {n : Nat} {M M' : A} (h : Gos hole n (.app M .X) M') {m : Term} (hm : Re ρ M m) (t : Term) (r : List Term) :
    ∃ t' r', Hd (13 + n) (on (g ⬝ (J cc ⬝ m) ⬝ t) r) (on t' r') ∧ Re ρ M' t' :=
  let ⟨r₁, e1⟩ := runs m t r
  let ⟨t', r', e2, h2⟩ := h.sim (.app hm (.X (S ⬝ (J cc ⬝ m)))) (_ :: r₁)
  ⟨t', r', e1.trans e2, h2⟩

/-- An atom at the head, with the same arguments: literally, where they have no `X`. -/
theorem simulate_atom (ρ : Nat → Term) {n i : Nat} {M : A} {q : List A} (h : Gos hole n (.app M .X) (aon (.at i) q)) (t : Term) (r : List Term) :
    ∃ ts r', Hd (13 + n) (on (g ⬝ (J cc ⬝ tr ρ M) ⬝ t) r) (on (on (ρ i) ts) r') ∧ Rl ρ q ts := by
  obtain ⟨_, r', e, h1⟩ := simulate ρ h (Re.tr ρ M) t r
  obtain ⟨_, ts, rfl, h2, h3⟩ := Re.on_inv h1
  cases h2
  exact ⟨ts, r', e, h3⟩

/-! ### The tower in the system -/

def aT : Nat → A
  | 0 => .o
  | n + 1 => .app .s (aT n)
def ay (u w : A) : Nat → A
  | 0 => w
  | 1 => .app u w
  | k + 2 => .app (ay u w k) (ay u w (k + 1))

theorem ay_shift (u w : A) : ∀ n, ay w (.app u w) n = ay u w (n + 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show A.app (ay w (.app u w) k) (ay w (.app u w) (k + 1)) = .app (ay u w (k + 1)) (ay u w (k + 2))
    rw [ay_shift u w k, ay_shift u w (k + 1)]

/-- `tower_run`, seen in the system: `n` steps and one use of `O`. -/
theorem abs_tower {ξ : A → A} : ∀ (n : Nat) (u w : A) (q : List A), Gos ξ (n + 16) (aon (.app (.app (aT n) u) w) q) (.app (ay u w n) (ξ (ay u w n)))
  | 0, u, w, q => Gos.step (ξ := ξ) (n := 16) (m := 0) (.o u w q) (.refl _)
  | n + 1, u, w, q => by
    have h := abs_tower (ξ := ξ) n w (.app u w) q
    rw [ay_shift] at h
    have := Gos.step (Go.s (ξ := ξ) (aT n) u w q) h
    rwa [show 1 + (n + 16) = n + 1 + 16 from by omega] at this

end EvenOdd
