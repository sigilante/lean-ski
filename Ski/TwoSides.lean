import Ski.BranchReturn
open Term HnfS

/-!
# A loop that calls one of two programs by the parity of its number, in every round (UNIV-P4-FEEDBACK §127)

Notes: `notes/UNIV-P4-FEEDBACK.md` §127.  The loop is that of `BranchReturn`; only the number object changes.  `od n` says that `n` is odd.

* **The loop works for every object `E` that comes to its first argument** (`round_any`): if `E t w ⋯` goes to `t ⋯` in `c` steps for all `t`, `w` (`Back c E`), then `A (x j) E` goes to `A (x (j + 1)) E` in
  `5 + c + j (c + 4)` steps, with `E` literal.  `endless_any`: so the run is endless.
* **The number with two programs**: `E2 n P Q = S (S (S (T n) Q)) (S (T (n + 1)) P)`.  `odd_P`: for odd `n`, `E2 n P Q t w` comes to `P t` in `2 n + 37` steps, for every `Q`.  `even_Q`: for even `n` it comes to
  `Q (S (T (n + 1)) P t)` in `n + 19` steps, for every `P`; when `Q` returns, the run goes on to `t`.
* **The loop** (`round_odd`, `round_even`): a program returns (`Ret k P`) if `P t ⋯` goes to `t ⋯` in `k` steps for every `t`.  If the program that is called returns, `E2 n P Q` comes back literally in every round.
* **Only one of the two is called** (`P_called`, `Q_waits`, `Q_called`, `P_waits`): with the mark `K` in its place, the program of the right parity comes to the head in the round, whatever the other is; the program of the wrong
  parity never does, in this round or a later one.
* **A closed pure S instance** (`two_closed`): `v` for odd and `S (T 1) v` for even numbers, `2 n + 80` leaves, endless.  `ret_T`: the programs `S (T m) v` all return.

**What this is not.**  The programs come back to the same state, so what they do is forgotten, and the number never changes: no round depends on an earlier choice.  Missing is a program that changes what the next round gets.
That the program is called `j + 1` times in round `j` was tested in review and is not stated here.  Nothing is said about universality.
-/

namespace TwoSides
open S10 ParityStack SteeredLoop RaceRound OpenLetter Travel Register BranchReturn
open EvenOdd (T)
open HeadTypes (Hits)

/-- `E` comes to its first argument in `c` steps, whatever the second is. -/
def Back (c : Nat) (E : Term) : Prop := ∀ t w r, ∃ r', Hd c (on (E ⬝ t ⬝ w) r) (on t r')
/-- The return convention of a side. -/
def Ret (c : Nat) (P : Term) : Prop := ∀ t r, ∃ r', Hd c (on (P ⬝ t) r) (on t r')

theorem half_down {c : Nat} {E : Term} (h : Back c E) (j : Nat) : ∀ (i : Nat) (r : List Term), ∃ r', Hd (i * (c + 4)) (on (x i ⬝ x (j + 1) ⬝ E) r) (on (A ⬝ x (j + 1) ⬝ E) r')
  | 0, r => ⟨r, (Hd.refl _).cast (by omega)⟩
  | i + 1, r =>
    have h0 := (fold A (x (j + 1)) E i).trans (fold A E (x i ⬝ x (j + 1) ⬝ E) j)
    let ⟨r₁, h1⟩ := h (x i ⬝ x (j + 1) ⬝ E) (x j ⬝ E ⬝ (x i ⬝ x (j + 1) ⬝ E)) r
    let ⟨r', h2⟩ := half_down h j i r₁
    ⟨r', (((h0.apps r).trans h1).trans h2).cast (by rw [Nat.succ_mul]; omega)⟩

/-- The loop of `BranchReturn` for EVERY such `E`, literal. -/
theorem round_any {c : Nat} {E : Term} (h : Back c E) (j : Nat) (r : List Term) : ∃ r', Hd (5 + c + j * (c + 4)) (on (A ⬝ x j ⬝ E) r) (on (A ⬝ x (j + 1) ⬝ E) r') :=
  let ⟨r₁, h1⟩ := h (x j ⬝ x (j + 1) ⬝ E) (x j ⬝ E ⬝ (x j ⬝ x (j + 1) ⬝ E)) r
  let ⟨r', h2⟩ := half_down h j j r₁
  ⟨r', (((A_rule (x j) E).apps r).trans h1).trans h2⟩

/-- Several rounds, with at least as many steps. -/
theorem rounds {c : Nat} {E : Term} (h : Back c E) (j : Nat) (r : List Term) : ∀ i, ∃ m r', i ≤ m ∧ Hd m (on (A ⬝ x j ⬝ E) r) (on (A ⬝ x (j + i) ⬝ E) r')
  | 0 => ⟨0, r, Nat.le_refl 0, .refl _⟩
  | i + 1 =>
    let ⟨m, r₁, hm, h1⟩ := rounds h j r i
    let ⟨r', h2⟩ := round_any h (j + i) r₁
    ⟨m + (5 + c + (j + i) * (c + 4)), r', by omega, h1.trans h2⟩

theorem endless_any {c : Nat} {E : Term} (h : Back c E) (j : Nat) (r : List Term) : Race.Endless (on (A ⬝ x j ⬝ E) r) := fun k =>
  let ⟨_, _, hm, e⟩ := rounds h j r (k + 1)
  e.iter.2 k (by omega)

/-- An endless run does not bring `K` to the head. -/
theorem not_hits {t : Term} (h : Race.Endless t) : ¬ Hits t := by
  rintro ⟨N, v, h1, h2⟩
  obtain ⟨w, hw, hs⟩ := h N
  rw [h1.iter.1] at hw
  injection hw with hw
  exact EvenOdd.not_both h2 (hw ▸ hs)

/-- The number runs its first argument if it is odd, its second if it is even. -/
theorem pick (n : Nat) (u w : Term) (r : List Term) : ∃ r', Hd (n + 16) (on (T n ⬝ u ⬝ w) r) (on (bif od n then u else w) r') := by
  obtain ⟨q, h⟩ := lpick n (.c u) (.c w) (r.map .c)
  have h := h.er
  rw [er_ons, er_ons, er_c, show er (.ap (.ap (lE n) (.c u)) (.c w)) = T n ⬝ u ⬝ w from by show er (lE n) ⬝ u ⬝ w = _; rw [er_E]] at h
  refine ⟨q.map er, ?_⟩
  cases e : od n <;> rw [e] at h <;> exact h

/-- The number with two programs: `P` for odd, `Q` for even. -/
def E2 (n : Nat) (P Q : Term) : Term := S ⬝ (S ⬝ (S ⬝ T n ⬝ Q)) ⬝ (S ⬝ T (n + 1) ⬝ P)

theorem open2 (n : Nat) (P Q t w : Term) (r : List Term) : ∃ r', Hd 3 (on (E2 n P Q ⬝ t ⬝ w) r) (on (T n ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t) ⬝ (Q ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t))) r') := by
  have a1 := (half_rule (S ⬝ (S ⬝ T n ⬝ Q)) (S ⬝ T (n + 1) ⬝ P) t).apps (w :: r)
  have a2 := (half_rule (S ⬝ T n ⬝ Q) t (S ⬝ T (n + 1) ⬝ P ⬝ t)).apps (w :: r)
  have a3 := (half_rule (T n) Q (S ⬝ T (n + 1) ⬝ P ⬝ t)).apps ((t ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t)) :: w :: r)
  exact ⟨_, (a1.trans a2).trans a3⟩

/-- Odd: `P` is called, on the continuation; `Q` is ANY term, so it is never run. -/
theorem odd_P {n : Nat} (hn : od n = true) (P Q t w : Term) (r : List Term) : ∃ r', Hd (2 * n + 37) (on (E2 n P Q ⬝ t ⬝ w) r) (on (P ⬝ t) r') := by
  obtain ⟨r₁, h1⟩ := open2 n P Q t w r
  obtain ⟨r₂, h2⟩ := pick n (S ⬝ T (n + 1) ⬝ P ⬝ t) (Q ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t)) r₁
  rw [hn] at h2
  obtain ⟨r₃, h3⟩ := pick (n + 1) t (P ⬝ t) r₂
  rw [show od (n + 1) = false from by show (!od n) = _; rw [hn]; rfl] at h3
  exact ⟨r₃, (((h1.trans h2).trans ((half_rule (T (n + 1)) P t).apps r₂)).trans h3).cast (by omega)⟩

/-- Even: `Q` is called; `P` is ANY term, so it is never run. -/
theorem even_Q {n : Nat} (hn : od n = false) (P Q t w : Term) (r : List Term) : ∃ r', Hd (n + 19) (on (E2 n P Q ⬝ t ⬝ w) r) (on (Q ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t)) r') := by
  obtain ⟨r₁, h1⟩ := open2 n P Q t w r
  obtain ⟨r₂, h2⟩ := pick n (S ⬝ T (n + 1) ⬝ P ⬝ t) (Q ⬝ (S ⬝ T (n + 1) ⬝ P ⬝ t)) r₁
  rw [hn] at h2
  exact ⟨r₂, (h1.trans h2).cast (by omega)⟩

theorem back_odd {n k : Nat} (hn : od n = true) {P : Term} (hP : Ret k P) (Q : Term) : Back (2 * n + 37 + k) (E2 n P Q) := fun t w r =>
  let ⟨r₁, h1⟩ := odd_P hn P Q t w r
  let ⟨r₂, h2⟩ := hP t r₁
  ⟨r₂, h1.trans h2⟩
theorem back_even {n k : Nat} (hn : od n = false) {Q : Term} (hQ : Ret k Q) (P : Term) : Back (2 * n + 37 + k) (E2 n P Q) := fun t w r => by
  obtain ⟨r₁, h1⟩ := even_Q hn P Q t w r
  obtain ⟨r₂, h2⟩ := hQ (S ⬝ T (n + 1) ⬝ P ⬝ t) r₁
  obtain ⟨r₃, h3⟩ := pick (n + 1) t (P ⬝ t) r₂
  rw [show od (n + 1) = true from by show (!od n) = _; rw [hn]; rfl] at h3
  exact ⟨r₃, (((h1.trans h2).trans ((half_rule (T (n + 1)) P t).apps r₂)).trans h3).cast (by omega)⟩

/-- **The loop with two different programs.** -/
theorem round_odd {n k : Nat} (hn : od n = true) {P : Term} (hP : Ret k P) (Q : Term) (j : Nat) (r : List Term) :
    ∃ r', Hd (5 + (2 * n + 37 + k) + j * (2 * n + 37 + k + 4)) (on (A ⬝ x j ⬝ E2 n P Q) r) (on (A ⬝ x (j + 1) ⬝ E2 n P Q) r') := round_any (back_odd hn hP Q) j r
theorem round_even {n k : Nat} (hn : od n = false) {Q : Term} (hQ : Ret k Q) (P : Term) (j : Nat) (r : List Term) :
    ∃ r', Hd (5 + (2 * n + 37 + k) + j * (2 * n + 37 + k + 4)) (on (A ⬝ x j ⬝ E2 n P Q) r) (on (A ⬝ x (j + 1) ⬝ E2 n P Q) r') := round_any (back_even hn hQ P) j r

/-! ## Only one of the two programs is called

With the mark `K` for a program: it comes to the head if the number has its parity, and never otherwise. -/

/-- Odd: `P` is called, whatever `Q` is. -/
theorem P_called {n : Nat} (hn : od n = true) (Q : Term) (j : Nat) (r : List Term) : Hits (on (A ⬝ x j ⬝ E2 n K Q) r) :=
  let ⟨r', h⟩ := odd_P hn K Q (x j ⬝ x (j + 1) ⬝ E2 n K Q) (x j ⬝ E2 n K Q ⬝ (x j ⬝ x (j + 1) ⬝ E2 n K Q)) r
  ⟨_, _, ((A_rule (x j) (E2 n K Q)).apps r).trans h, ReturnBase.hdK_eq r' (K ⬝ _)⟩
/-- Odd: `Q` is never called, in no later round either. -/
theorem Q_waits {n k : Nat} (hn : od n = true) {P : Term} (hP : Ret k P) (j : Nat) (r : List Term) : ¬ Hits (on (A ⬝ x j ⬝ E2 n P K) r) := not_hits (endless_any (back_odd hn hP K) j r)
/-- Even: `Q` is called, whatever `P` is. -/
theorem Q_called {n : Nat} (hn : od n = false) (P : Term) (j : Nat) (r : List Term) : Hits (on (A ⬝ x j ⬝ E2 n P K) r) :=
  let ⟨r', h⟩ := even_Q hn P K (x j ⬝ x (j + 1) ⬝ E2 n P K) (x j ⬝ E2 n P K ⬝ (x j ⬝ x (j + 1) ⬝ E2 n P K)) r
  ⟨_, _, ((A_rule (x j) (E2 n P K)).apps r).trans h, ReturnBase.hdK_eq r' (K ⬝ _)⟩
/-- Even: `P` is never called. -/
theorem P_waits {n k : Nat} (hn : od n = false) {Q : Term} (hQ : Ret k Q) (j : Nat) (r : List Term) : ¬ Hits (on (A ⬝ x j ⬝ E2 n K Q) r) := not_hits (endless_any (back_even hn hQ K) j r)

/-! ## A closed instance -/

/-- `v` returns. -/
theorem ret_v : Ret 15 v := fun t r =>
  let ⟨r', h⟩ := runs t (t ⬝ (J cc ⬝ t)) r
  ⟨_ :: _ :: r', ((Travel.write cc t).apps r).trans h⟩
/-- So do the programs `S (T m) v`. -/
theorem ret_T (m : Nat) : Ret (bif od m then m + 17 else m + 32) (S ⬝ T m ⬝ v) := fun t r => by
  obtain ⟨r₁, h⟩ := pick m t (v ⬝ t) r
  cases e : od m with
  | true => rw [e] at h; exact ⟨r₁, (((half_rule (T m) v t).apps r).trans h).cast (by show 1 + (m + 16) = m + 17; omega)⟩
  | false =>
    rw [e] at h
    obtain ⟨r₂, h2⟩ := ret_v t r₁
    exact ⟨r₂, ((((half_rule (T m) v t).apps r).trans h).trans h2).cast (by show 1 + (m + 16) + 15 = m + 32; omega)⟩

/-- A second program: 27 leaves, 18 steps. -/
def sideQ : Term := S ⬝ T 1 ⬝ v

/-- **A closed pure S loop with the programs `v` for odd and `S (T 1) v` for even numbers**, `2 n + 80` leaves. -/
theorem two_closed (n : Nat) : PureS (A ⬝ A ⬝ E2 n v sideQ) ∧ TransferLoop.sz (A ⬝ A ⬝ E2 n v sideQ) = 2 * n + 80 ∧ Race.Endless (A ⬝ A ⬝ E2 n v sideQ) ∧ v ≠ sideQ := by
  have hc : PureS cc := .app .S .S
  have hA : PureS A := .app (.app .S hc) hc
  have hv : PureS v := by repeat constructor
  have hT := EvenOdd.pure_T
  refine ⟨.app (.app hA hA) (.app (.app .S (.app .S (.app (.app .S (hT n)) (.app (.app .S (hT 1)) hv)))) (.app (.app .S (hT (n + 1))) hv)), ?_, ?_, fun h => nomatch h⟩
  · have h1 := EvenOdd.sz_T n
    have h2 := EvenOdd.sz_T (n + 1)
    show 5 + 5 + (1 + (1 + (1 + TransferLoop.sz (T n) + 27)) + (1 + TransferLoop.sz (T (n + 1)) + 12)) = _
    omega
  · cases e : od n with
    | true => exact endless_any (back_odd e ret_v sideQ) 0 []
    | false => exact endless_any (back_even e (ret_T 1) v) 0 []

end TwoSides
