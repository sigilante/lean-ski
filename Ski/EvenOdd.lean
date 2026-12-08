import Ski.Register
open Term HnfS

/-!
# Even or odd in the machine, with the number kept; the machine as `S` with one further rule (UNIV-P4-FEEDBACK §124)

Notes: `notes/UNIV-P4-FEEDBACK.md` §123, §124; `notes/checks/univ/fb149_parity.py`, `fb151_branch.py`.

**Setting.**  As in `Travel` and `Register`: the state `g (J cc M) ⋯` runs its tape `M` after 13 steps (`runs`), and `vh x Y ⋯` goes to the state with the tape `Y` in 3 steps; `x` is dropped (`drop`).
Parts written as variables are arbitrary terms.

* **The number** is a tower on `vh`: `T 0 = vh`, `T (n + 1) = S (T n)`.  Each `S` takes the pair `(u, w)` to `(w, u w)` (`tower_step`).
* **`tower_run`**: `T n u w ⋯` goes to the state with the tape `y u w n` in `n + 3` steps, where `y 0 = w`, `y 1 = u w`, `y (k + 2) = y k (y (k + 1))`.
  **The head of `y n` is that of `w` for even `n` and that of `u` for odd `n`** (`y_even`, `y_odd`), with the first argument literal; `y_even_two`, `y_odd_two`: the first two, where they exist.
* **BRANCH**: `B f h = S (S (S (S S)) f) h`, 5 leaves and `f`, `h`.  `branch_rule`: `B f h E` goes to `E (f E) (h E) ⋯` in 5 steps, for every `E`.  From the state with the tape `B f h (T n)`, at step `n + 34`:
  - `branch_odd`: `n` odd: `f (T n) (h (T n)) ⋯`;
  - `branch_even`: `n ≥ 2` even: `h (T n) (f (T n) (h (T n))) ⋯`;
  - `branch_zero`: `n = 0`: `h (T 0) X ⋯`, with `X = S (J cc (h (T 0)))` the whole state.
  So the side that is called gets the number `T n` itself, literally, as its first argument.
* **A verdict** (`parity_hits`, `parity_stops`): with `f = K` and the pure S term `h = lp` (35 leaves), whose run is endless on every argument, the terms `Fam n` over `S` and one `K` bring `K` to the head
  if and only if `n` is odd; for even `n` the run is endless.
* **The machine as a rewriting system** (`A`, `Go`, `Gos`): terms over `S`, `O`, unknown atoms, and `X`, with head rules `S a b c r → a c (b c) r` (cost 1) and `O x Y r → Y X` (cost 16; all of `r` is forgotten).
  `X` has no rule.  It stands for an entry that is different each time.  **`simulate`: a run of this system from `M X` is, step cost for step cost, a run of the pure S state with the tape `M`, with `O` read
  as `vh`, each atom as any term we like, and each `X` as some term.**  `simulate_atom`: if the system brings an atom to the head, so does the pure S run, with the same arguments on top.
  `abs_tower`: `tower_run` in the system.

**What this is not.**  The number is given at the start.  The branch calls one of two programs and that is all: no program here goes back to the branch, makes a new number or halves one, and there
is no stop signal.  `simulate` goes in one direction: what the system does, pure S does; a run of the system that comes to `X`, or to too few arguments, says nothing about the pure S run from there on.
The notes have a system with the same two rules in which `X` is one fixed atom; here two `X` may stand for different terms.  Nothing is said about universality.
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

/-! ## A verdict -/

/-- A pure S term whose run is endless on every argument: it starts the loop of `SelfWrite`. -/
def lp : Term := U S (U (J SelfWrite.c) g)

theorem lp_endless (E x : Term) (r : List Term) : Race.Endless (on (lp ⬝ E ⬝ x) r) := by
  have h : ∃ a b, Hd 4 (lp ⬝ E) (g ⬝ l SelfWrite.c E ⬝ a ⬝ b) :=
    ⟨_, _, (U_rule S (U (J SelfWrite.c) g) E).trans ((U_rule (J SelfWrite.c) g (S ⬝ E)).apps [_])⟩
  obtain ⟨a, b, h⟩ := h
  exact .of_hd (h.apps (x :: r)) (SelfWrite.loop_endless E a (b :: x :: r))

/-- The family: `K` is called if `n` is odd, the endless `lp` if it is even. -/
def Fam (n : Nat) : Term := g ⬝ (J cc ⬝ (B K lp ⬝ T n)) ⬝ S

theorem fam_odd (k : Nat) : Hits (Fam (2 * k + 1)) := by
  obtain ⟨r', h⟩ := branch_odd K lp k S []
  refine ⟨_, _, h, ?_⟩
  suffices ∀ (l : List Term) (t : Term), hdK t = true → hdK (on t l) = true from this r' _ rfl
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun t h => ih (t ⬝ a) h

theorem fam_even (k : Nat) : Race.Endless (Fam (2 * k)) := by
  obtain ⟨x, r', h⟩ := branch_even_any K lp k S []
  exact .of_hd h (lp_endless _ x r')

/-- **`K` comes to the head if and only if `n` is odd.** -/
theorem parity_hits (n : Nat) : Hits (Fam n) ↔ n % 2 = 1 := by
  rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with e | e
  · rw [e]; exact ⟨fun h => absurd h.stops (fam_even _).not_stops, fun h => absurd h (by omega)⟩
  · rw [e]; exact ⟨fun _ => by omega, fun _ => fam_odd _⟩

/-- The same for stopping. -/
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

/-- Terms over `S`, `O`, unknown atoms, and the entry `X` that nobody planned. -/
inductive A
  | s | o | X
  | at (i : Nat)
  | app (f x : A)

abbrev aon (t : A) (r : List A) : A := r.foldl A.app t

/-- One head step, with its cost in pure S.  `O x Y` goes on with `Y` and forgets everything below. -/
inductive Go : Nat → A → A → Prop
  | s (a b c : A) (r : List A) : Go 1 (aon (.app (.app (.app .s a) b) c) r) (aon (.app (.app a c) (.app b c)) r)
  | o (x Y : A) (r : List A) : Go 16 (aon (.app (.app .o x) Y) r) (.app Y .X)

inductive Gos : Nat → A → A → Prop
  | refl (M : A) : Gos 0 M M
  | step {n m : Nat} {M M' M'' : A} : Go n M M' → Gos m M' M'' → Gos (n + m) M M''

/-- `Re ρ M t`: the pure S term `t` reads `M`: `O` as `vh`, the atom `i` as `ρ i`, and each `X` as some term, not always the same. -/
inductive Re (ρ : Nat → Term) : A → Term → Prop
  | s : Re ρ .s S
  | o : Re ρ .o vh
  | X (t : Term) : Re ρ .X t
  | at (i : Nat) : Re ρ (.at i) (ρ i)
  | app {M N : A} {t u : Term} : Re ρ M t → Re ρ N u → Re ρ (.app M N) (t ⬝ u)

/-- The reading of a term without `X`. -/
def tr (ρ : Nat → Term) : A → Term
  | .s => S
  | .o => vh
  | .X => S
  | .at i => ρ i
  | .app M N => tr ρ M ⬝ tr ρ N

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
theorem Go.sim {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Go n M M') {t : Term} (ht : Re ρ M t) (r : List Term) :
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

theorem Gos.sim {ρ : Nat → Term} {n : Nat} {M M' : A} (h : Gos n M M') : ∀ {t : Term}, Re ρ M t → ∀ r : List Term,
    ∃ t' r', Hd n (on t r) (on t' r') ∧ Re ρ M' t' := by
  induction h with
  | refl _ => exact fun ht r => ⟨_, r, .refl _, ht⟩
  | step h1 _ ih =>
    intro t ht r
    obtain ⟨t₁, r₁, e1, g1⟩ := h1.sim ht r
    obtain ⟨t₂, r₂, e2, g2⟩ := ih g1 r₁
    exact ⟨t₂, r₂, e1.trans e2, g2⟩

/-- **What the system does from `M X`, the pure S state with the tape `M` does**, 13 steps later and with the same cost, for every reading of the atoms. -/
theorem simulate (ρ : Nat → Term) {n : Nat} {M M' : A} (h : Gos n (.app M .X) M') {m : Term} (hm : Re ρ M m) (t : Term) (r : List Term) :
    ∃ t' r', Hd (13 + n) (on (g ⬝ (J cc ⬝ m) ⬝ t) r) (on t' r') ∧ Re ρ M' t' :=
  let ⟨r₁, e1⟩ := runs m t r
  let ⟨t', r', e2, h2⟩ := h.sim (.app hm (.X (S ⬝ (J cc ⬝ m)))) (_ :: r₁)
  ⟨t', r', e1.trans e2, h2⟩

/-- **An atom at the head** of the system is at the head of the pure S run, with the same arguments on top: literally, where they have no `X`. -/
theorem simulate_atom (ρ : Nat → Term) {n i : Nat} {M : A} {q : List A} (h : Gos n (.app M .X) (aon (.at i) q)) (t : Term) (r : List Term) :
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
theorem abs_tower : ∀ (n : Nat) (u w : A) (q : List A), Gos (n + 16) (aon (.app (.app (aT n) u) w) q) (.app (ay u w n) .X)
  | 0, u, w, q => Gos.step (n := 16) (m := 0) (.o u w q) (.refl _)
  | n + 1, u, w, q => by
    have h := abs_tower n w (.app u w) q
    rw [ay_shift] at h
    have := Gos.step (Go.s (aT n) u w q) h
    rwa [show 1 + (n + 16) = n + 1 + 16 from by omega] at this

end EvenOdd
