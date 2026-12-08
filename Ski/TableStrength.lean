import Ski.StackTable
open Term HnfS

/-!
# How strong the stack tables of `StackTable` are (UNIV-P4-FEEDBACK §147, review)

Notes: `notes/UNIV-P4-FEEDBACK.md` §147.  Most of these results come from the independent review of `StackTable` and `StackStop`.  `K` is an inert mark throughout: "stops" means that `K` comes to the head.

* **The stopping sets are nearly trivial** (`go_split`, `halts_all`, `crit`, `decH`, `four`, `halts_supp`).  What lies below a word is not touched before the word is used up, so a table halts on a stack iff it halts on each of its symbols alone.
  On one symbol `i` it halts iff its word is empty, or the other word is empty and `i` is not in its own word.  So halting is decidable, and **for each table the stacks on which it halts are one of four sets**: the empty stack, the words without `1`, the words without `0`, all words.
  Only which symbols occur matters, in the start and in the table, not how often or in which order.
* **On a number in unary** (`unary`, `three`, `no_parity`).  For start stacks `a bⁿ c` the machine stops for no `n`, only for `n = 0`, or for every `n`.  No table tells even from odd, which `EvenOdd` and `Divide` do by other means.  With powers `n ≥ 1` in the table and the start at once the answer still does not depend on `n`.
* **On a number in binary, the lowest bit on top** (`val`, `step_val`, `halve_table`, `halve_round'`, `halve_round`, `halve_run`, `halve_stops`).  A step of any table looks whether the number `N` is even or odd, and makes `c_i + 2 ^ |t_i| * (N / 2)`.
  **With the table `[]`, `[0]` a round of the machine on a nonempty stack takes `N` to `N / 2` if `N` is even and to `N - 1` if `N` is odd, and comes back to the same program with the new number** (`halve_round`).  The new stack is `cs` after a top `0` and `0 :: cs` after a top `1` (`halve_round'`); `val` does not see zeros at the bottom, so the number alone does not name the stack.  It stops for every start, after as many rounds as there are bits and ones.
* **A second exit that gets a stack** (`two_exits`, `none_left`).  With any program `X` in the place of `A1`, zeros are taken off and `X` is called at the first `1` on a stack with the symbols below it; if there is no `1`, `E` is called.
* **The calls in the machine itself** (`run_erD`, `er_pg`, `mach_run`, `mach_calls`, `er_rx`, `down_run`, `down_calls`).  `halts_calls` and `StackStop.stops` count calls in a labelled run whose exit is the atom `I`, and `SelfStop.Run.er` needs a pure S program.  Here such a run is carried over, step for step, to the machine with any exit `u`, `K` included.

**The milestone "a round that branches on even or odd"** is, in the reviewer's words, met for a binary number, lowest bit on top, and not for a unary number.  In `BranchReturn` and `TwoSides` a decision is taken in every round, but the number never changes.  Here the choice changes the number, and the new number decides the next round.
Weak about it: the parity is simply the top symbol, the run stops for every start, and by `go_split` a choice has an effect only until what it has written is used up.

**What this is not.**  By `step_val`, with a remark by hand on the factor `2 ^ |t_1|`, no table makes `3 N + 1` or `(3 N + 1) / 2` from an odd `N` in one step; whether several steps could is not treated.  Nothing here is about the Collatz map or about universality, and these families say nothing about stopping sets that are not eventually periodic.
-/

namespace TableStrength
open S10 ParityReader ParityStack RaceRound
open SteeredLoop hiding hh
open SelfStop PushPop
open SameCopy hiding pr
open Launch hiding push_rule read_top decides wd er hh
open TruePop StackTable

/-! ## One step does not see what lies below -/

theorem put_app (is cs ds : List Bool) : put is (cs ++ ds) = put is cs ++ ds := by rw [put_eq, put_eq, List.append_assoc]
theorem go_below {t0 t1 : List Bool} {k cs cs'} (h : Go t0 t1 k cs cs') (ds : List Bool) : Go t0 t1 k (cs ++ ds) (cs' ++ ds) := by
  induction h with
  | zero => exact .zero _
  | succ _ ih => exact .succ (by have := ih; rw [← put_app] at this; exact this)
theorem go_trans {t0 t1 : List Bool} {k j cs ds es} (h : Go t0 t1 k cs ds) (h' : Go t0 t1 j ds es) : Go t0 t1 (j + k) cs es := by
  induction h with
  | zero => exact h'
  | succ _ ih => exact .succ (ih h')
theorem go_split {t0 t1 : List Bool} : ∀ k cs ds, Go t0 t1 k (cs ++ ds) [] → ∃ a b, a + b = k ∧ Go t0 t1 a cs [] ∧ Go t0 t1 b ds []
  | k, [], ds, h => ⟨0, k, Nat.zero_add _, .zero _, h⟩
  | 0, _ :: _, _, h => nomatch h
  | k + 1, i :: cs, ds, h => by
    cases h with
    | succ h =>
      replace h := (put_app _ cs ds) ▸ (show Go t0 t1 k (put _ (cs ++ ds)) [] from h)
      obtain ⟨a, b, e, h1, h2⟩ := go_split k _ ds h
      exact ⟨a + 1, b, by omega, .succ h1, h2⟩
theorem halts_app (t0 t1 cs ds : List Bool) : Halts t0 t1 (cs ++ ds) ↔ Halts t0 t1 cs ∧ Halts t0 t1 ds :=
  ⟨fun ⟨k, h⟩ => let ⟨a, b, _, h1, h2⟩ := go_split k cs ds h; ⟨⟨a, h1⟩, ⟨b, h2⟩⟩, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨_, go_trans (go_below h1 ds) h2⟩⟩
/-- **The table halts iff it halts on each symbol alone.** -/
theorem halts_all (t0 t1 : List Bool) : ∀ cs, Halts t0 t1 cs ↔ ∀ i ∈ cs, Halts t0 t1 [i]
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => ⟨0, .zero _⟩⟩
  | i :: cs => by
    rw [show i :: cs = [i] ++ cs from rfl, halts_app, halts_all t0 t1 cs]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      cases hj with
      | head => exact h1
      | tail _ hj => exact h2 j hj
    · exact fun h => ⟨h i (.head _), fun j hj => h j (.tail _ hj)⟩

/-- The word of the symbol `i`. -/
def rule (t0 t1 : List Bool) (i : Bool) : List Bool := if i then t1 else t0
theorem halts_one (t0 t1 : List Bool) (i : Bool) : Halts t0 t1 [i] ↔ ∀ j ∈ rule t0 t1 i, Halts t0 t1 [j] := by
  have e : Halts t0 t1 [i] ↔ Halts t0 t1 (rule t0 t1 i).reverse := by
    constructor
    · rintro ⟨k, h⟩
      cases h with | succ h => rw [put_eq, List.append_nil] at h; exact ⟨_, h⟩
    · rintro ⟨k, h⟩
      exact ⟨k + 1, .succ (by rw [put_eq, List.append_nil]; exact h)⟩
  rw [e, halts_all]
  exact ⟨fun h j hj => h j (List.mem_reverse.2 hj), fun h j hj => h j (List.mem_reverse.1 hj)⟩
theorem go_mem {t0 t1 : List Bool} : ∀ {cs k j}, Go t0 t1 k cs [] → j ∈ cs → ∃ k', k' ≤ k ∧ Go t0 t1 k' [j] []
  | i :: cs, k, j, h, hj => by
    obtain ⟨a, b, e, h1, h2⟩ := go_split k [i] cs h
    cases hj with
    | head => exact ⟨a, by omega, h1⟩
    | tail _ hj => obtain ⟨k', h3, h4⟩ := go_mem h2 hj; exact ⟨k', by omega, h4⟩
theorem less {t0 t1 : List Bool} {k i j} (h : Go t0 t1 k [i] []) (hj : j ∈ rule t0 t1 i) : ∃ k', k' < k ∧ Go t0 t1 k' [j] [] := by
  cases h with
  | succ h =>
    rw [put_eq, List.append_nil] at h
    obtain ⟨k', h1, h2⟩ := go_mem h (List.mem_reverse.2 hj)
    exact ⟨k', by omega, h2⟩
theorem no_self {t0 t1 : List Bool} {i} (hi : i ∈ rule t0 t1 i) : ∀ n k, k < n → ¬ Go t0 t1 k [i] []
  | 0, _, h, _ => by omega
  | n + 1, k, h, g => let ⟨k', h1, h2⟩ := less g hi; no_self hi n k' (by omega) h2
theorem no_two {t0 t1 : List Bool} {i j} (hi : j ∈ rule t0 t1 i) (hj : i ∈ rule t0 t1 j) : ∀ n k, k < n → ¬ Go t0 t1 k [i] []
  | 0, _, h, _ => by omega
  | n + 1, k, h, g =>
    let ⟨k', h1, h2⟩ := less g hi
    let ⟨k'', h3, h4⟩ := less h2 hj
    no_two hi hj n k'' (by omega) h4
/-- **Halting is read off the table.** -/
theorem crit (t0 t1 : List Bool) (i : Bool) : Halts t0 t1 [i] ↔ rule t0 t1 i = [] ∨ (rule t0 t1 (!i) = [] ∧ i ∉ rule t0 t1 i) := by
  constructor
  · rintro ⟨k, h⟩
    have h1 : i ∉ rule t0 t1 i := fun hi => no_self hi (k + 1) k (by omega) h
    cases e : rule t0 t1 i with
    | nil => exact .inl rfl
    | cons x l =>
      refine .inr ⟨?_, e ▸ h1⟩
      have hx : x ∈ rule t0 t1 i := e ▸ .head _
      have hx' : x = !i := by cases x <;> cases i <;> first | rfl | exact absurd hx h1
      subst hx'
      obtain ⟨k', _, h2⟩ := less h hx
      cases e2 : rule t0 t1 (!i) with
      | nil => rfl
      | cons z l2 =>
        have hz : z ∈ rule t0 t1 (!i) := e2 ▸ .head _
        by_cases hzi : z = i
        · subst hzi; exact (no_two hx hz (k + 1) k (by omega) h).elim
        · have : z = !i := by cases z <;> cases i <;> first | rfl | exact absurd rfl hzi
          rw [this] at hz
          exact (no_self hz (k' + 1) k' (by omega) h2).elim
  · rintro (h | ⟨h1, h2⟩)
    · rw [halts_one, h]; exact fun _ h => nomatch h
    · rw [halts_one]
      intro j hj
      have : j = !i := by cases j <;> cases i <;> first | rfl | exact absurd hj h2
      subst this
      rw [halts_one, h1]; exact fun _ h => nomatch h
instance decH (t0 t1 cs : List Bool) : Decidable (Halts t0 t1 cs) :=
  decidable_of_iff (∀ i ∈ cs, rule t0 t1 i = [] ∨ (rule t0 t1 (!i) = [] ∧ i ∉ rule t0 t1 i))
    ⟨fun h => (halts_all t0 t1 cs).2 fun i hi => (crit t0 t1 i).2 (h i hi), fun h i hi => (crit t0 t1 i).1 ((halts_all t0 t1 cs).1 h i hi)⟩

/-- **Four halting sets**: for each table one of these holds for all stacks. -/
theorem four (t0 t1 : List Bool) : (∀ ws, Halts t0 t1 ws ↔ ws = []) ∨ (∀ ws, Halts t0 t1 ws ↔ true ∉ ws) ∨ (∀ ws, Halts t0 t1 ws ↔ false ∉ ws) ∨ ∀ ws, Halts t0 t1 ws := by
  rcases decH t0 t1 [false] with h0 | h0 <;> rcases decH t0 t1 [true] with h1 | h1
  · refine .inl fun ws => ⟨fun h => ?_, fun h => h ▸ ⟨0, .zero _⟩⟩
    cases ws with
    | nil => rfl
    | cons i ws => have := (halts_all t0 t1 _).1 h i (.head _); cases i; exact (h0 this).elim; exact (h1 this).elim
  · refine .inr (.inr (.inl fun ws => ⟨fun h hw => h0 ((halts_all t0 t1 _).1 h _ hw), fun h => (halts_all t0 t1 _).2 fun i hi => ?_⟩))
    cases i; exact (h hi).elim; exact h1
  · refine .inr (.inl fun ws => ⟨fun h hw => h1 ((halts_all t0 t1 _).1 h _ hw), fun h => (halts_all t0 t1 _).2 fun i hi => ?_⟩)
    cases i; exact h0; exact (h hi).elim
  · refine .inr (.inr (.inr fun ws => (halts_all t0 t1 _).2 fun i _ => ?_))
    cases i; exact h0; exact h1
/-- Only which symbols occur matters: in the table and in the start. -/
theorem halts_supp {t0 t1 cs t0' t1' cs' : List Bool} (h0 : ∀ i, i ∈ t0 ↔ i ∈ t0') (h1 : ∀ i, i ∈ t1 ↔ i ∈ t1') (h : ∀ i, i ∈ cs ↔ i ∈ cs') :
    Halts t0 t1 cs ↔ Halts t0' t1' cs' := by
  have nil : ∀ l : List Bool, l = [] ↔ ∀ i, i ∉ l := fun l => ⟨fun h => by subst h; exact fun _ h => (nomatch h), fun h => by cases l with | nil => rfl | cons x l => exact (h x (.head _)).elim⟩
  have hT : ∀ i j, j ∈ rule t0 t1 i ↔ j ∈ rule t0' t1' i := fun i j => by cases i; exact h0 j; exact h1 j
  have hN : ∀ i, rule t0 t1 i = [] ↔ rule t0' t1' i = [] := fun i => by rw [nil, nil]; exact ⟨fun h j hj => h j ((hT i j).2 hj), fun h j hj => h j ((hT i j).1 hj)⟩
  rw [halts_all, halts_all t0']
  have key : ∀ i, Halts t0 t1 [i] ↔ Halts t0' t1' [i] := fun i => by rw [crit, crit, hN i, hN (!i), hT i i]
  exact ⟨fun H i hi => (key i).1 (H i ((h i).2 hi)), fun H i hi => (key i).2 (H i ((h i).1 hi))⟩

/-- `n` copies of the word `x`. -/
def pow (x : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => x ++ pow x n
theorem mem_pow {x : List Bool} {i} : ∀ n, i ∈ pow x (n + 1) ↔ i ∈ x
  | 0 => by show i ∈ x ++ [] ↔ _; rw [List.append_nil]
  | n + 1 => by show i ∈ x ++ pow x (n + 1) ↔ _; rw [List.mem_append, mem_pow n, or_self]
/-- **A number `n ≥ 1` in unary, in the start stack and in the table at once, never matters.** -/
theorem unary (a0 b0 c0 a1 b1 c1 a b c : List Bool) (n m : Nat) :
    Race.Stops (Mach (a0 ++ pow b0 (n + 1) ++ c0) (a1 ++ pow b1 (n + 1) ++ c1) K (a ++ pow b (n + 1) ++ c)) ↔
    Race.Stops (Mach (a0 ++ pow b0 (m + 1) ++ c0) (a1 ++ pow b1 (m + 1) ++ c1) K (a ++ pow b (m + 1) ++ c)) := by
  rw [table_stops, table_stops]
  have e : ∀ (a b c : List Bool) i, i ∈ a ++ pow b (n + 1) ++ c ↔ i ∈ a ++ pow b (m + 1) ++ c := fun a b c i => by simp only [List.mem_append, mem_pow]
  exact halts_supp (e _ _ _) (e _ _ _) (e _ _ _)
/-- In the start stack alone the stopping set is empty, `{0}` or everything. -/
theorem three (t0 t1 a b c : List Bool) : (∀ n, ¬ Race.Stops (Mach t0 t1 K (a ++ pow b n ++ c))) ∨
    (∀ n, Race.Stops (Mach t0 t1 K (a ++ pow b n ++ c)) ↔ n = 0) ∨ ∀ n, Race.Stops (Mach t0 t1 K (a ++ pow b n ++ c)) := by
  have hp : ∀ n, Halts t0 t1 b → Halts t0 t1 (pow b n) := fun n h => by
    induction n with
    | zero => exact ⟨0, .zero _⟩
    | succ n ih => exact (halts_app _ _ _ _).2 ⟨h, ih⟩
  have hq : ∀ n, Halts t0 t1 (pow b (n + 1)) → Halts t0 t1 b := fun n h => ((halts_app _ _ _ _).1 h).1
  simp only [table_stops, halts_app]
  rcases (inferInstance : Decidable (Halts t0 t1 a ∧ Halts t0 t1 c)) with h | h
  · exact .inl fun n x => h ⟨x.1.1, x.2⟩
  · rcases (inferInstance : Decidable (Halts t0 t1 b)) with hb | hb
    · refine .inr (.inl fun n => ?_)
      cases n with
      | zero => exact ⟨fun _ => rfl, fun _ => ⟨⟨h.1, ⟨0, .zero _⟩⟩, h.2⟩⟩
      | succ n => exact ⟨fun x => (hb (hq n x.1.2)).elim, fun x => nomatch x⟩
    · exact .inr (.inr fun n => ⟨⟨h.1, hp n hb⟩, h.2⟩)
/-- **No table tells even from odd on a unary number.** -/
theorem no_parity (t0 t1 a b c : List Bool) : ¬ (∀ n, Race.Stops (Mach t0 t1 K (a ++ pow b n ++ c)) ↔ n % 2 = 0) ∧ ¬ ∀ n, Race.Stops (Mach t0 t1 K (a ++ pow b n ++ c)) ↔ n % 2 = 1 := by
  have e : Race.Stops (Mach t0 t1 K (a ++ pow b 1 ++ c)) ↔ Race.Stops (Mach t0 t1 K (a ++ pow b 2 ++ c)) := by
    rw [table_stops, table_stops]
    exact halts_supp (fun _ => .rfl) (fun _ => .rfl) fun i => by simp only [List.mem_append, mem_pow]
  exact ⟨fun h => absurd ((h 1).1 (e.2 ((h 2).2 rfl))) (by decide), fun h => absurd ((h 2).1 (e.1 ((h 1).2 rfl))) (by decide)⟩

/-! ## A number in binary, the lowest bit on top -/

/-- The number on a stack. -/
def val : List Bool → Nat
  | [] => 0
  | i :: cs => (if i then 1 else 0) + 2 * val cs
theorem val_app : ∀ l cs, val (l ++ cs) = val l + 2 ^ l.length * val cs
  | [], cs => by simp [val]
  | i :: l, cs => by
    show (if i then 1 else 0) + 2 * val (l ++ cs) = (if i then 1 else 0) + 2 * val l + 2 ^ (l.length + 1) * val cs
    rw [val_app l cs, Nat.pow_succ, Nat.mul_add, Nat.mul_comm (2 ^ l.length) 2, Nat.mul_assoc]; omega
/-- What a step of any table does to the number: it looks at even or odd. -/
theorem step_val {t0 t1 cs ds : List Bool} (h : Go t0 t1 1 cs ds) : cs ≠ [] ∧
    val ds = if val cs % 2 = 0 then val t0.reverse + 2 ^ t0.length * (val cs / 2) else val t1.reverse + 2 ^ t1.length * (val cs / 2) := by
  cases h with
  | @succ _ i cs _ h =>
    cases h
    refine ⟨fun h => (nomatch h), ?_⟩
    rw [put_eq, val_app, List.length_reverse]
    cases i
    · have e1 : val (false :: cs) = 2 * val cs := by show 0 + 2 * val cs = _; omega
      show val t0.reverse + 2 ^ t0.length * val cs = _
      rw [e1, if_pos (by omega), show 2 * val cs / 2 = val cs by omega]
    · have e1 : val (true :: cs) = 1 + 2 * val cs := rfl
      show val t1.reverse + 2 ^ t1.length * val cs = _
      rw [e1, if_neg (by omega), show (1 + 2 * val cs) / 2 = val cs by omega]
/-- **The table `[]`, `[0]`**: halve an even number, take one off an odd one. -/
theorem halve_table {cs ds : List Bool} (h : Go [] [false] 1 cs ds) : val ds = if val cs % 2 = 0 then val cs / 2 else val cs - 1 := by
  rw [(step_val h).2]
  split
  · show 0 + 1 * _ = _; omega
  · show 0 + 2 * 0 + 2 ^ 1 * _ = _; omega
theorem halve_run : ∀ ws : List Bool, Go [] [false] (ws.length + ws.count true) ws []
  | [] => .zero _
  | false :: ws => by
    have := Go.succ (t0 := []) (t1 := [false]) (i := false) (cs := ws) (halve_run ws)
    rwa [show ws.length + ws.count true + 1 = (false :: ws).length + (false :: ws).count true by simp; omega] at this
  | true :: ws => by
    have := Go.succ (t0 := []) (t1 := [false]) (i := true) (cs := ws) (.succ (i := false) (halve_run ws))
    rwa [show ws.length + ws.count true + 1 + 1 = (true :: ws).length + (true :: ws).count true by simp; omega] at this
theorem halve_stops (ws : List Bool) : Race.Stops (Mach [] [false] K ws) := (table_stops _ _ _).2 ⟨_, halve_run ws⟩

/-- **One round of the machine with this table**, on a nonempty stack: a `0` on top is taken off, a `1` on top becomes a `0`, and the same visitor comes back. -/
theorem halve_round' (e E : Term) {i : Bool} {cs : List Bool} {h : Term} (hh : St (ba e (pg [] [false] E)) ((i :: cs).map cd) h) (r : List Term) : ∃ m h' r',
    0 < m ∧ St (ba e (pg [] [false] E)) ((if i then false :: cs else cs).map cd) h' ∧ Hd m (on (Rr ⬝ h) r) (on (Rr ⬝ h') r') := by
  obtain ⟨m, h', r', hm, hs, h1⟩ := simulates e E [] [false] (.succ (.zero _) : Go [] [false] 1 (i :: cs) _) h r hh
  refine ⟨m, h', r', hm, ?_, h1⟩
  cases i <;> exact hs
/-- The same for the number: `N` becomes `N / 2` if it is even, `N - 1` if it is odd.  The stack must not be empty. -/
theorem halve_round (e E : Term) {cs : List Bool} {h : Term} (hne : cs ≠ []) (hh : St (ba e (pg [] [false] E)) (cs.map cd) h) (r : List Term) : ∃ ds m h' r',
    0 < m ∧ St (ba e (pg [] [false] E)) (ds.map cd) h' ∧ Hd m (on (Rr ⬝ h) r) (on (Rr ⬝ h') r') ∧ val ds = if val cs % 2 = 0 then val cs / 2 else val cs - 1 := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons i cs =>
    obtain ⟨m, h', r', hm, hs, h1⟩ := halve_round' e E hh r
    exact ⟨_, m, h', r', hm, hs, h1, halve_table (by cases i <;> exact .succ (.zero _))⟩

/-! ## The calls in the run of the machine itself, also for the exit `K` -/

theorem er_on (C u : Term) : ∀ (r : List Term) (t : Term), er C u (on t r) = on (er C u t) (r.map (er C u))
  | [], _ => rfl
  | x :: r, t => er_on C u r (t ⬝ x)
theorem er_unlD {C D : Term} (u : Term) (hC : er D u C = D) : ∀ {v : Term}, hdK v = true → er D u (unl C v) = er D u v
  | .K, _ => hC
  | .app f x, h => congrArg (· ⬝ er D u x) (er_unlD u hC (v := f) h)
theorem run_erD {C D : Term} (u : Term) (hC : er D u C = D) {q n t v} (h : Run C q n t v) : Hd n (er D u t) (er D u v) := by
  induction h with
  | hd h => exact er_hd u h
  | call h hk _ ih => rw [er_unlD u hC hk] at ih; exact (er_hd u h).trans ih
theorem er_pg (t0 t1 : List Bool) (D u : Term) : er D u (pg t0 t1 I) = pg t0 t1 u := by
  have h : ∀ is, er D u (pr is) = pr is := fun is => er_pure u (pr_pure is)
  show tb (er D u (pr t0)) (er D u (pr t1)) u = _
  rw [h, h]; rfl
theorem mach_run {t0 t1 ws : List Bool} {q n : Nat} {v : Term} (u : Term) (h : Run (pg t0 t1 I) q n (Rr ⬝ st (ba S K) (ws.map cd)) v) :
    Hd n (Mach t0 t1 u ws) (er (pg t0 t1 u) u v) := by
  have := run_erD u (er_pg t0 t1 _ u) h
  rwa [er_mach] at this

/-- **The calls and the exit, with the same number of steps**: if the table halts after `k` steps, the labelled run makes `k + 1` calls and comes to its exit `I` in `m` steps, and the machine with the exit `u` comes to `u` in the same `m` steps.
The statement gives the two ends only; that the runs agree step for step is `mach_run`.  If `u` is headed by `S`, this need not be the first time that `u` comes to the head; for `u = K` it is. -/
theorem mach_calls (t0 t1 : List Bool) (u : Term) {k : Nat} {ws : List Bool} (g : Go t0 t1 k ws []) : ∃ m v r,
    Run (pg t0 t1 I) (k + 1) m (Rr ⬝ st (ba S K) (ws.map cd)) (on (I ⬝ nn v) r) ∧ ∃ v' r', Hd m (Mach t0 t1 u ws) (on (u ⬝ nn v') r') := by
  obtain ⟨m, ⟨v, r, h⟩, _⟩ := halts_calls S t0 t1 g
  have h1 := mach_run u h
  rw [er_on] at h1
  exact ⟨m, v, r, h, _, _, h1⟩
theorem er_rx (D u : Term) : er D u (StackStop.rx I) = StackStop.rx u := rfl
theorem er_down (k : Nat) (D u : Term) : er D u (F2 ⬝ st (ba S K) (List.replicate k d0)) = F2 ⬝ st (ba S D) (List.replicate k d0) := by
  have h : ∀ k, er D u (st (ba S K) (List.replicate k d0)) = st (ba S D) (List.replicate k d0) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => show lam (er D u d0) (er D u (st (ba S K) (List.replicate k d0))) = _; rw [ih]; rfl
  show F2 ⬝ er D u (st (ba S K) (List.replicate k d0)) = _
  rw [h]
/-- The same for the countdown of `StackStop`. -/
theorem down_run {k q n : Nat} {v : Term} (u : Term) (h : Run (StackStop.rx I) q n (F2 ⬝ st (ba S K) (List.replicate k d0)) v) :
    Hd n (F2 ⬝ st (ba S (StackStop.rx u)) (List.replicate k d0)) (er (StackStop.rx u) u v) := by
  have := run_erD u (er_rx _ u) h
  rwa [er_down] at this
/-- **`StackStop.Down k`**: its run up to `K` is the labelled run with `k + 2` calls. -/
theorem down_calls (k : Nat) : ∃ v r, Run (StackStop.rx I) (k + 2) (StackStop.stx k) (F2 ⬝ st (ba S K) (List.replicate k d0)) (on (I ⬝ nn v) r) ∧
    ∃ v' r', Hd (StackStop.stx k) (StackStop.Down k) (on (K ⬝ nn v') r') := by
  obtain ⟨⟨v, r, h⟩, _⟩ := StackStop.stops S k
  have h1 := down_run K h
  rw [er_on] at h1
  exact ⟨v, r, h, _, _, h1⟩

/-! ## A second exit, which gets a stack -/

/-- Zeros are taken off; at the first `1` the program `X` gets a stack with the symbols below it; if there is none, `E` is called. -/
theorem two_exits (e X E : Term) : ∀ (k : Nat) (cs : List Bool) (h : Term) (r : List Term), St (ba e (tb (pr []) X E)) ((List.replicate k false ++ true :: cs).map cd) h →
    ∃ m h' r', St (ba e (tb (pr []) X E)) (cs.map cd) h' ∧ Hd m (on (Rr ⬝ h) r) (on (X ⬝ h') r')
  | 0, cs, h, r, hh => let ⟨m, h', r', _, h1, h2⟩ := step e (pr []) X E true hh r; ⟨m, h', r', h1, h2⟩
  | k + 1, cs, h, r, hh => by
    obtain ⟨m, h1, r1, _, h2, h3⟩ := step e (pr []) X E false hh r
    obtain ⟨m', h', r', h4, h5⟩ := two_exits e X E k cs h1 r1 h2
    exact ⟨_, h', r', h4, h3.trans h5⟩
theorem none_left (e X E : Term) : ∀ (k : Nat) (h : Term) (r : List Term), St (ba e (tb (pr []) X E)) ((List.replicate k false).map cd) h →
    ∃ m v r', Hd m (on (Rr ⬝ h) r) (on (E ⬝ nn v) r')
  | 0, h, r, hh => step_empty e (pr []) X E hh r
  | k + 1, h, r, hh => by
    obtain ⟨m, h1, r1, _, h2, h3⟩ := step e (pr []) X E false hh r
    obtain ⟨m', v, r', h5⟩ := none_left e X E k h1 r1 h2
    exact ⟨_, v, r', h3.trans h5⟩
end TableStrength
