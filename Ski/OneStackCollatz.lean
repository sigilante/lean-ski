import Ski.TableStrength

/-!
# One stack cannot run the Collatz map on binary digits (UNIV-P4-FEEDBACK §151)

Notes: `notes/UNIV-P4-FEEDBACK.md` §151.  The theorem is about stack machines and numbers, not about `S`.  The form that lets the machine stop at `1`, and the other starts, come from the independent review.

`T N = N / 2` for even `N` and `(3 N + 1) / 2` for odd `N`; `it j N` is `T` applied `j` times, and the `j`-th parity of `N` is that of `it j N`.

**The machines** (`Mac`).  Finitely many states `Fin s` and one stack, deterministic.  In one step a machine takes the top symbol off, puts a word on, changes its state and writes at most one bit; steps that write nothing are allowed.
There is no input besides the stack.  The empty stack is visible: there the machine goes on in a way that depends on the state (`bot`), and it may write there too.  A machine that halts is one that stays as it is and writes nothing.
**The alphabet is any type, also an infinite one**, for steps that see one symbol: when the next raw digit is read, everything that was above it is gone, and only the state goes on.

**The task** (`Mac.Until`).  The start stack holds the binary digits of `N ≥ 1`, the lowest on top and the highest one, a `1`, at the bottom, each digit as one symbol (`dg`); every `N ≥ 1` has such digits (`digits`).
The machine has to write the parities of `N, T N, T (T N), …` in this order, up to the time when the orbit comes to `1`.  What it does from then on is free: it may halt, go on, or write anything.

**The theorems.**
* `no_until_one`: no machine does this for all `N ≥ 1`.  No case of the Collatz conjecture is used.
* `no_early`: already the bits `j` with `2 ^ j < N` are impossible.  As `N ≤ 2 ^ j * it j N` (`it_big`), the orbit is not at `1` before that (`not_one`), so this is the stronger statement.
* `no_one_stack`, `no_one_stack'`: the corollary in which all parities are asked for, also those after `1` (`Mac.Does`).
* `no_table`: in particular no table of `StackTable`, whatever bit it writes for each symbol; `tab_go` ties the machine `tab` to the steps `Go` there.

**The proof** (the Poet's, §151; with larger numbers above `r` in the review).
* `affine`: `it j (2 ^ n * R + r) = 3 ^ od j r * 2 ^ (n - j) * R + it j r` for `j ≤ n`, where `od j r` counts the odd numbers among the first `j`.  So the first `n` parities do not depend on `R`, and the next one does.
* `falls`: on the `n` low digits `r` the machine must therefore come to the digits of `R`, in some state, before it has written more than `n` bits.  Here `R` is `2` or `3`.
* `same`: if `r` and `r'` come there in the same state, they have equally many odd numbers among the first `n`.  Here `R` is `2 ^ p + 1` or `2 ^ p + 2` with `p` large: the next `p` parities determine a number modulo `2 ^ p` (`mod_of_par`), and that gives two linear equations (`lin`).
* `some_od`: that count takes all values `0, …, n`; with `n = s` states this contradicts the pigeonhole (`pigeon`).
* "Has `r` been used up?" is decided only up to the time when the needed bits are written (`Mac.split`); so no case distinction on an endless run is used.

**Other starts.**  "Lean" is proved in this file, "by hand" is not.

| start | | |
|---|---|---|
| binary, lowest digit on top | excluded | Lean, `no_early`, `no_until_one` |
| binary, highest digit on top | excluded | Lean, `no_high` |
| unary, `N` equal symbols | excluded | Lean, `no_unary` |
| base `2 ^ k`, lowest digit on top | excluded | by hand, by reduction to binary |
| other even bases, lowest digit on top | excluded | by hand, the same proof with `b ^ n`; the affine law was tested for `b = 2, 4, …, 12` |
| odd bases from `3` on, in either order; even bases, highest digit on top | excluded | by hand, from `late`: the last symbol decides the first parity |
| the parity word of `N` itself | possible for the `N` that reach `1` | by hand: pop the word, then write `1, 0, 1, 0, …` with two states |
| padding, or an encoding chosen freely | not excluded | |

`no_high` and `no_unary` ask only for the bits with `2 ^ j < N`; by `Mac.Until.early` they also hold for machines that may stop at `1`.
Machines that write several bits in a step, or whose digits are coded as words, reduce to `Mac` (by hand).

**What this is not.**
* **Halting alone stays open here.**  The parities are asked for as output.  A `Mac` that only has to halt exactly on the `N` that reach `1` is not excluded; if the conjecture holds, that is trivial.
* Not covered: nondeterministic machines; `N` on an input tape of its own; infinitely many states, or a register; steps that see the two top symbols over an infinite alphabet; a symbol that hands a value to what lies below it when it is taken off, or a visitor that carries data down.
* So something beyond `Mac` is necessary for this task.  It need not be a second stack: a queue, access to the bottom, an unbounded visitor, or a separate input are other ways.
* Inside `Mac` are the tables of `StackTable`, the round `TableStrength.halve_round`, and what one gets from them with finitely many more states and symbols.  Outside, so not excluded, and not thereby shown to be able: the reader lists `StateRead.rs n X`, the pairs of `MuPair`, programs that reach the oldest letter, and arbitrary programs in the place of `A0` and `A1`.  No machine in pure `S` with states is built here.
* **No novelty is claimed for the mathematics.**  On the raw digits such a machine acts as a transducer with finitely many states, and the rest is a count in the manner of Myhill and Nerode, which is folklore.  The affine law and the parity bijection are classical (Terras, Everett; Lagarias 1985; cited from memory).  Only the mechanization is ours.
-/

namespace OneStackCollatz

/-! ## The map -/

/-- One step: `N / 2` or `(3 N + 1) / 2`. -/
def T (N : Nat) : Nat := if N % 2 = 0 then N / 2 else (3 * N + 1) / 2
/-- `j` steps. -/
def it : Nat → Nat → Nat
  | 0, N => N
  | j + 1, N => T (it j N)
/-- The number of odd numbers among the first `j`. -/
def od : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, N => od j N + it j N % 2
theorem T_add (e t : Nat) : T (2 * e + t) = (if t % 2 = 0 then e else 3 * e) + T t := by
  unfold T
  by_cases h : t % 2 = 0
  · rw [if_pos (by omega), if_pos h, if_pos h]; omega
  · rw [if_neg (by omega), if_neg h, if_neg h]; omega
theorem it_add (i j N : Nat) : it (j + i) N = it i (it j N) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg T ih
theorem od_add (i j N : Nat) : od (j + i) N = od j N + od i (it j N) := by
  induction i with
  | zero => rfl
  | succ i ih => show od (j + i) N + it (j + i) N % 2 = od j N + (od i (it j N) + it i (it j N) % 2); rw [ih, it_add, Nat.add_assoc]
/-- **The affine law.** -/
theorem affine (n R r : Nat) : ∀ j, j ≤ n → it j (2 ^ n * R + r) = 3 ^ od j r * 2 ^ (n - j) * R + it j r
  | 0, _ => by show 2 ^ n * R + r = 3 ^ 0 * 2 ^ n * R + r; rw [Nat.pow_zero, Nat.one_mul]
  | j + 1, h => by
    have ih := affine n R r j (Nat.le_of_succ_le h)
    show T (it j (2 ^ n * R + r)) = 3 ^ (od j r + it j r % 2) * 2 ^ (n - (j + 1)) * R + T (it j r)
    have e : n - j = (n - (j + 1)) + 1 := by omega
    have e2 : 3 ^ od j r * 2 ^ (n - j) * R = 2 * (3 ^ od j r * 2 ^ (n - (j + 1)) * R) := by
      rw [e, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 ^ od j r * 2 ^ (n - (j + 1))) 2, Nat.mul_assoc 2]
    rw [ih, e2, T_add]
    congr 1
    by_cases hp : it j r % 2 = 0
    · rw [if_pos hp, hp, Nat.add_zero (od j r)]
    · have : it j r % 2 = 1 := by omega
      rw [if_neg hp, this, Nat.pow_succ, Nat.mul_comm (3 ^ od j r) 3, Nat.mul_assoc 3, Nat.mul_assoc 3]
theorem three_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega
theorem affine_top (n R r : Nat) : it n (2 ^ n * R + r) = 3 ^ od n r * R + it n r := by
  rw [affine n R r n (Nat.le_refl n), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
theorem od_low (n R r : Nat) : ∀ j, j ≤ n → od j (2 ^ n * R + r) = od j r
  | 0, _ => rfl
  | j + 1, h => by
    show od j (2 ^ n * R + r) + it j (2 ^ n * R + r) % 2 = od j r + it j r % 2
    rw [od_low n R r j (Nat.le_of_succ_le h), affine n R r j (Nat.le_of_succ_le h)]
    have e : n - j = (n - (j + 1)) + 1 := by omega
    have e2 : 3 ^ od j r * 2 ^ (n - j) * R = 2 * (3 ^ od j r * 2 ^ (n - (j + 1)) * R) := by
      rw [e, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (3 ^ od j r * 2 ^ (n - (j + 1))) 2, Nat.mul_assoc 2]
    rw [e2]; omega
theorem odd_mul (a R : Nat) (h : a % 2 = 1) : (a * R) % 2 = R % 2 := by rw [Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]
theorem mod_two_mul {m : Nat} (hm : 0 < m) (x : Nat) : x % (m * 2) = x % m + m * (x / m % 2) := by
  have h1 : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have h2 : 2 * (x / m / 2) + x / m % 2 = x / m := Nat.div_add_mod _ 2
  have h3 : x = m * 2 * (x / m / 2) + (x % m + m * (x / m % 2)) := by
    have : m * (2 * (x / m / 2) + x / m % 2) = m * 2 * (x / m / 2) + m * (x / m % 2) := by rw [Nat.mul_add, Nat.mul_assoc]
    rw [h2] at this; omega
  have h4 : x % m < m := Nat.mod_lt x hm
  have h5 : m * (x / m % 2) ≤ m * 1 := Nat.mul_le_mul_left m (Nat.le_of_lt_succ (Nat.mod_lt _ Nat.two_pos))
  exact (congrArg (· % (m * 2)) h3).trans ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt (by omega)))
theorem plt {i j : Nat} (h : i < j) : 2 ^ i < 2 ^ j := by
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have h2 := Nat.two_pow_pos i
  rw [Nat.pow_succ] at h1; omega
theorem par_beq {a b : Nat} (e : (a % 2 == 1) = (b % 2 == 1)) : a % 2 = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] at e ⊢ <;> exact absurd e (by decide)
/-- The first `n` parities determine the number modulo `2 ^ n`. -/
theorem mod_of_par (a b : Nat) : ∀ n, (∀ i, i < n → it i a % 2 = it i b % 2) → a % 2 ^ n = b % 2 ^ n
  | 0, _ => by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | n + 1, h => by
    have ih := mod_of_par a b n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have ha : 2 ^ n * (a / 2 ^ n) + a % 2 ^ n = a := Nat.div_add_mod a _
    have hb : 2 ^ n * (b / 2 ^ n) + a % 2 ^ n = b := by rw [ih]; exact Nat.div_add_mod b _
    have hp := h n (Nat.lt_succ_self n)
    rw [← ha, ← hb, affine_top, affine_top] at hp
    have h1 := odd_mul (3 ^ od n (a % 2 ^ n)) (a / 2 ^ n) (three_odd _)
    have h2 := odd_mul (3 ^ od n (a % 2 ^ n)) (b / 2 ^ n) (three_odd _)
    have hq : a / 2 ^ n % 2 = b / 2 ^ n % 2 := by omega
    rw [Nat.pow_succ, mod_two_mul (Nat.two_pow_pos n), mod_two_mul (Nat.two_pow_pos n), hq, ih]
/-- **The parities determine the number.** -/
theorem par_inj {a b : Nat} (h : ∀ i, it i a % 2 = it i b % 2) : a = b := by
  have e := mod_of_par a b (a + b) fun i _ => h i
  have h1 : a < 2 ^ (a + b) := Nat.lt_of_le_of_lt (Nat.le_add_right a b) Nat.lt_two_pow_self
  have h2 : b < 2 ^ (a + b) := Nat.lt_of_le_of_lt (Nat.le_add_left b a) Nat.lt_two_pow_self
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
theorem it_zero : ∀ j, it j 0 = 0
  | 0 => rfl
  | j + 1 => by show T (it j 0) = 0; rw [it_zero j]; rfl
theorem od_zero : ∀ j, od j 0 = 0
  | 0 => rfl
  | j + 1 => by show od j 0 + it j 0 % 2 = 0; rw [od_zero j, it_zero j]
/-- **Every count of odd numbers among the first `n` occurs** below `2 ^ n`. -/
theorem some_od : ∀ n i, i ≤ n → ∃ r, r < 2 ^ n ∧ od n r = i
  | 0, i, h => ⟨0, Nat.one_pos, (Nat.le_zero.mp h).symm⟩
  | n + 1, 0, _ => ⟨0, Nat.two_pow_pos _, od_zero _⟩
  | n + 1, i + 1, h => by
    obtain ⟨r, h1, h2⟩ := some_od n i (Nat.le_of_succ_le_succ h)
    have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ ..
    by_cases ho : it n r % 2 = 1
    · exact ⟨r, by omega, by show od n r + it n r % 2 = i + 1; rw [h2, ho]⟩
    · refine ⟨2 ^ n * 1 + r, by omega, ?_⟩
      show od n (2 ^ n * 1 + r) + it n (2 ^ n * 1 + r) % 2 = i + 1
      have h3 := three_odd (od n r)
      rw [od_low n 1 r n (Nat.le_refl n), affine_top, Nat.mul_one]; omega
theorem three_inj : ∀ a c : Nat, 3 ^ a = 3 ^ c → a = c
  | 0, 0, _ => rfl
  | 0, c + 1, h => by have := Nat.pow_pos (n := c) (show 0 < 3 by decide); rw [Nat.pow_succ, Nat.pow_zero] at h; exact absurd h (by omega)
  | a + 1, 0, h => by have := Nat.pow_pos (n := a) (show 0 < 3 by decide); rw [Nat.pow_succ, Nat.pow_zero] at h; exact absurd h (by omega)
  | a + 1, c + 1, h => by rw [Nat.pow_succ, Nat.pow_succ] at h; exact congrArg (· + 1) (three_inj a c (by omega))
theorem pow_split : ∀ b d a c : Nat, 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d → a = c ∧ b = d
  | 0, 0, a, c, h => by
    rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one] at h
    exact ⟨three_inj a c h, rfl⟩
  | 0, d + 1, a, c, h => by
    have := three_odd a
    rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ, ← Nat.mul_assoc] at h; exact absurd h (by omega)
  | b + 1, 0, a, c, h => by
    have := three_odd c
    rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ, ← Nat.mul_assoc] at h; exact absurd h (by omega)
  | b + 1, d + 1, a, c, h => by
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    obtain ⟨h1, h2⟩ := pow_split b d a c (Nat.eq_of_mul_eq_mul_right Nat.two_pos h)
    exact ⟨h1, congrArg (· + 1) h2⟩
/-- The map at most halves. -/
theorem T_half (N : Nat) : N ≤ 2 * T N := by unfold T; split <;> omega
theorem it_big (N : Nat) : ∀ j, N ≤ 2 ^ j * it j N
  | 0 => by show N ≤ 2 ^ 0 * N; rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  | j + 1 => by
    have h1 := it_big N j
    have h2 := Nat.mul_le_mul_left (2 ^ j) (T_half (it j N))
    show N ≤ 2 ^ (j + 1) * T (it j N)
    rw [Nat.pow_succ, Nat.mul_assoc]; omega
/-- Before time `log₂ N` the orbit is not at `1`. -/
theorem not_one {N i j : Nat} (h : 2 ^ j < N) (hi : i ≤ j) : it i N ≠ 1 := fun e => by
  have h1 := it_big N i
  rw [e, Nat.mul_one] at h1
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hi
  omega

/-! ## Digits -/

/-- The value of a list of binary digits, lowest first. -/
def vl : List Bool → Nat
  | [] => 0
  | i :: l => (if i then 1 else 0) + 2 * vl l
theorem bit_val (x : Nat) : (if (x % 2 == 1) = true then 1 else 0) = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl
/-- The `n` lowest digits. -/
def low : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, r => (r % 2 == 1) :: low n (r / 2)
theorem vl_low : ∀ n r w, r < 2 ^ n → vl (low n r ++ w) = 2 ^ n * vl w + r
  | 0, r, w, h => by
    have : r = 0 := Nat.lt_one_iff.mp h
    rw [this]; show vl w = 2 ^ 0 * vl w + 0; rw [Nat.pow_zero, Nat.one_mul]; rfl
  | n + 1, r, w, h => by
    have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ ..
    show (if (r % 2 == 1) = true then 1 else 0) + 2 * vl (low n (r / 2) ++ w) = _
    rw [vl_low n (r / 2) w (by omega), hp, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc, bit_val]; omega
/-- `l` is the list of digits of a number `≥ 1`: its highest digit is a `1`. -/
def Dig (l : List Bool) : Prop := ∃ u, l = u ++ [true]
theorem dig_pos {l : List Bool} (h : Dig l) : 1 ≤ vl l := by
  obtain ⟨u, rfl⟩ := h
  induction u with
  | nil => exact Nat.le_refl 1
  | cons i u ih => show 1 ≤ (if i then 1 else 0) + 2 * vl (u ++ [true]); omega
/-- **Every number `≥ 1` has digits.** -/
theorem digits : ∀ m N, N ≤ m → 1 ≤ N → ∃ l, Dig l ∧ vl l = N
  | 0, N, h, h1 => absurd h (by omega)
  | m + 1, N, h, h1 => by
    by_cases h2 : N = 1
    · exact ⟨[true], ⟨[], rfl⟩, h2.symm⟩
    · obtain ⟨l, ⟨u, hu⟩, h4⟩ := digits m (N / 2) (by omega) (by omega)
      refine ⟨(N % 2 == 1) :: l, ⟨(N % 2 == 1) :: u, by rw [hu]; rfl⟩, ?_⟩
      show (if (N % 2 == 1) = true then 1 else 0) + 2 * vl l = N
      rw [h4, bit_val]; omega

/-! ## Machines with one stack -/

/-- A deterministic machine with the states `Fin s` and one stack over `A`.  A step gives the new state, the word that replaces the top symbol (its first symbol on top), and at most one bit. -/
structure Mac (s : Nat) (A : Type) where
  /-- The step on a top symbol. -/
  step : Fin s → A → Fin s × List A × Option Bool
  /-- The step on the empty stack. -/
  bot : Fin s → Fin s × List A × Option Bool
  /-- The symbols for the two digits. -/
  dg : Bool → A
  /-- The state at the start. -/
  ini : Fin s

variable {s : Nat} {A : Type}

/-- The state and the stack after `k` steps, and the bits written. -/
def Mac.run (M : Mac s A) : Nat → Fin s → List A → Fin s × List A × List Bool
  | 0, q, l => (q, l, [])
  | k + 1, q, [] => let x := M.bot q; let y := M.run k x.1 x.2.1; (y.1, y.2.1, x.2.2.toList ++ y.2.2)
  | k + 1, q, a :: l => let x := M.step q a; let y := M.run k x.1 (x.2.1 ++ l); (y.1, y.2.1, x.2.2.toList ++ y.2.2)
/-- **From `(q, l)` the machine writes the parities of `N`**, one after the other, all of them. -/
def Mac.Tells (M : Mac s A) (q : Fin s) (l : List A) (N : Nat) : Prop := ∀ j, ∃ k, (M.run k q l).2.2[j]? = some (it j N % 2 == 1)

theorem Mac.run_add (M : Mac s A) : ∀ i k q l, M.run (i + k) q l =
    ((M.run k (M.run i q l).1 (M.run i q l).2.1).1, (M.run k (M.run i q l).1 (M.run i q l).2.1).2.1, (M.run i q l).2.2 ++ (M.run k (M.run i q l).1 (M.run i q l).2.1).2.2)
  | 0, k, q, l => by rw [Nat.zero_add]; rfl
  | i + 1, k, q, [] => by
    rw [Nat.succ_add]
    show (_, _, _) = _
    rw [M.run_add i k]
    show (_, _, _ ++ (_ ++ _)) = (_, _, (_ ++ _) ++ _)
    rw [List.append_assoc]; rfl
  | i + 1, k, q, a :: l => by
    rw [Nat.succ_add]
    show (_, _, _) = _
    rw [M.run_add i k]
    show (_, _, _ ++ (_ ++ _)) = (_, _, (_ ++ _) ++ _)
    rw [List.append_assoc]; rfl
/-- What is written stays written. -/
theorem Mac.keeps (M : Mac s A) {k k' j : Nat} {q l b} (h : (M.run k q l).2.2[j]? = some b) (hk : k ≤ k') : (M.run k' q l).2.2[j]? = some b := by
  obtain ⟨i, rfl⟩ := Nat.le.dest hk
  rw [M.run_add]
  have hj : j < (M.run k q l).2.2.length := (List.getElem?_eq_some_iff.mp h).1
  exact (List.getElem?_append_left hj).trans h

/-- **In `K` steps what stands above either is used up, with the same state and bits for everything below, or not, and then nothing below has been seen.** -/
theorem Mac.split (M : Mac s A) : ∀ K q u, (∃ k q' os, k ≤ K ∧ ∀ w, M.run k q (u ++ w) = (q', w, os)) ∨ ∃ q' u' os, ∀ w, M.run K q (u ++ w) = (q', u' ++ w, os)
  | _, q, [] => .inl ⟨0, q, [], Nat.zero_le _, fun _ => rfl⟩
  | 0, q, a :: u => .inr ⟨q, a :: u, [], fun _ => rfl⟩
  | K + 1, q, a :: u => by
    rcases M.split K (M.step q a).1 ((M.step q a).2.1 ++ u) with ⟨k, q', os, hk, h⟩ | ⟨q', u', os, h⟩
    · refine .inl ⟨k + 1, q', (M.step q a).2.2.toList ++ os, Nat.succ_le_succ hk, fun w => ?_⟩
      show ((M.run k _ (_ ++ (u ++ w))).1, (M.run k _ (_ ++ (u ++ w))).2.1, _ ++ (M.run k _ (_ ++ (u ++ w))).2.2) = _
      rw [← List.append_assoc, h w]
    · refine .inr ⟨q', u', (M.step q a).2.2.toList ++ os, fun w => ?_⟩
      show ((M.run K _ (_ ++ (u ++ w))).1, (M.run K _ (_ ++ (u ++ w))).2.1, _ ++ (M.run K _ (_ ++ (u ++ w))).2.2) = _
      rw [← List.append_assoc, h w]

/-- **Only the bits `j` with `2 ^ j < N`** are asked for, from the start state; what else is written after them, or not, is free. -/
def Mac.Early (M : Mac s A) (l : List A) (N : Nat) : Prop := ∀ j, 2 ^ j < N → ∃ k, (M.run k M.ini l).2.2[j]? = some (it j N % 2 == 1)
/-- **Only the bits before the orbit comes to `1`** are asked for; what is written from then on, or not, is free. -/
def Mac.Until (M : Mac s A) (l : List A) (N : Nat) : Prop := ∀ j, (∀ i, i ≤ j → it i N ≠ 1) → ∃ k, (M.run k M.ini l).2.2[j]? = some (it j N % 2 == 1)
theorem Mac.Until.early {M : Mac s A} {l : List A} {N : Nat} (h : M.Until l N) : M.Early l N := fun j hj => h j fun _ hi => not_one hj hi
/-- The machine writes all parities of every number `≥ 1`. -/
def Mac.Does (M : Mac s A) : Prop := ∀ l, Dig l → M.Tells M.ini (l.map M.dg) (vl l)
/-- The `p` low digits of `c`, then a `1`: the number `2 ^ p + c`. -/
def R (p c : Nat) : List Bool := low p c ++ [true]
theorem R_val {p c : Nat} (h : c < 2 ^ p) : vl (R p c) = 2 ^ p + c := by
  show vl (low p c ++ [true]) = _
  rw [vl_low p c _ h]; show 2 ^ p * 1 + c = _; rw [Nat.mul_one]
theorem dig_app (u : List Bool) (p c : Nat) : Dig (u ++ R p c) := ⟨u ++ low p c, (List.append_assoc ..).symm⟩

/-- The state in which the machine has used up the `n` digits `r`, and the number of bits written by then. -/
def Mac.At (M : Mac s A) (n r : Nat) (q : Fin s) (j : Nat) : Prop := ∃ k os, os.length = j ∧ ∀ w, M.run k M.ini ((low n r).map M.dg ++ w) = (q, w, os)
/-- **The machine must come to the digits above `r`**, with at most `n` bits written: the bit `n` differs for `2` and `3` above. -/
theorem falls {M : Mac s A} (h : ∀ l, Dig l → M.Early (l.map M.dg) (vl l)) {n r : Nat} (hr : r < 2 ^ n) : ∃ q j, j ≤ n ∧ M.At n r q j := by
  have t : ∀ c, c < 2 → ∃ k, (M.run k M.ini ((low n r).map M.dg ++ (R 1 c).map M.dg)).2.2[n]? = some (it n (2 ^ n * (2 + c) + r) % 2 == 1) := fun c hc => by
    have hv : vl (low n r ++ R 1 c) = 2 ^ n * (2 + c) + r := by rw [vl_low n r _ hr, R_val hc]
    have := Nat.two_pow_pos n
    obtain ⟨k, hk⟩ := h _ (dig_app (low n r) 1 c) n (by rw [hv, Nat.mul_add]; omega)
    rw [hv, List.map_append] at hk
    exact ⟨k, hk⟩
  have nb : ∀ os : List Bool, os[n]? = some (it n (2 ^ n * (2 + 0) + r) % 2 == 1) → os[n]? = some (it n (2 ^ n * (2 + 1) + r) % 2 == 1) → False := fun os h1 h2 => by
    have e := par_beq (Option.some.inj (h1.symm.trans h2))
    rw [affine_top, affine_top] at e
    have h3 := three_odd (od n r)
    omega
  obtain ⟨k1, h1⟩ := t 0 (by decide)
  obtain ⟨k2, h2⟩ := t 1 (by decide)
  have h1' := M.keeps h1 (Nat.le_add_right k1 k2)
  have h2' := M.keeps h2 (Nat.le_add_left k2 k1)
  rcases M.split (k1 + k2) M.ini ((low n r).map M.dg) with ⟨k, q, os, hk, hs⟩ | ⟨q, u, os, hs⟩
  · refine ⟨q, os.length, Nat.le_of_not_lt fun hl => ?_, k, os, rfl, hs⟩
    have g : ∀ w x, (M.run (k1 + k2) M.ini ((low n r).map M.dg ++ w)).2.2[n]? = some x → os[n]? = some x := fun w x hx => by
      obtain ⟨i, hi⟩ := Nat.le.dest hk
      rw [← hi, M.run_add, hs] at hx
      exact (List.getElem?_append_left hl).symm.trans hx
    exact nb os (g _ _ h1') (g _ _ h2')
  · rw [hs] at h1' h2'
    exact (nb _ h1' h2').elim

/-- After the fall the bits `i < p` of the rest of the run are those of `it j N`. -/
theorem after {M : Mac s A} (h : ∀ l, Dig l → M.Early (l.map M.dg) (vl l)) {n r : Nat} (hr : r < 2 ^ n) {q j} (hj : j ≤ n) (ha : M.At n r q j) {p c : Nat} (hc : c < 2 ^ p) {i : Nat} (hi : i < p) :
    ∃ k, (M.run k q ((R p c).map M.dg)).2.2[i]? = some (it i (it j (2 ^ n * (2 ^ p + c) + r)) % 2 == 1) := by
  obtain ⟨k, os, hl, hs⟩ := ha
  have hv : vl (low n r ++ R p c) = 2 ^ n * (2 ^ p + c) + r := by rw [vl_low n r _ hr, R_val hc]
  have hlt : 2 ^ (j + i) < 2 ^ n * (2 ^ p + c) + r := by
    have h1 : 2 ^ (j + i) < 2 ^ (n + p) := plt (by omega)
    have h2 : 2 ^ n * 2 ^ p ≤ 2 ^ n * (2 ^ p + c) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [Nat.pow_add 2 n p] at h1
    omega
  obtain ⟨k', hk⟩ := h _ (dig_app (low n r) p c) (j + i) (by rw [hv]; exact hlt)
  rw [hv, List.map_append] at hk
  have hk := M.keeps hk (Nat.le_add_left k' k)
  rw [M.run_add, hs, List.getElem?_append_right (by rw [hl]; exact Nat.le_add_right j i), hl, Nat.add_sub_cancel_left, it_add] at hk
  exact ⟨k', hk⟩
theorem lin {P a u b v c : Nat} (h : (a * (P + c) + u) % P = (b * (P + c) + v) % P) (h1 : a * c + u < P) (h2 : b * c + v < P) : a * c + u = b * c + v := by
  have e : ∀ a u, (a * (P + c) + u) % P = (a * c + u) % P := fun a u => by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm a P, Nat.mul_add_mod]
  rw [e, e, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  exact h

/-- **The same state, the same number of odd steps.** -/
theorem same {M : Mac s A} (h : ∀ l, Dig l → M.Early (l.map M.dg) (vl l)) {n r r' : Nat} (hr : r < 2 ^ n) (hr' : r' < 2 ^ n) {q j j'} (hj : j ≤ n) (hj' : j' ≤ n) (a : M.At n r q j) (a' : M.At n r' q j') :
    od n r = od n r' := by
  let α := 3 ^ od j r * 2 ^ (n - j)
  let β := 3 ^ od j' r' * 2 ^ (n - j')
  let p := α * 2 + it j r + (β * 2 + it j' r') + 2
  have hp : p < 2 ^ p := Nat.lt_two_pow_self
  have e : ∀ c, c < 2 ^ p → it j (2 ^ n * (2 ^ p + c) + r) % 2 ^ p = it j' (2 ^ n * (2 ^ p + c) + r') % 2 ^ p := fun c hc =>
    mod_of_par _ _ p fun i hi => by
      obtain ⟨k, hk⟩ := after h hr hj a hc hi
      obtain ⟨k', hk'⟩ := after h hr' hj' a' hc hi
      exact par_beq (Option.some.inj ((M.keeps hk (Nat.le_add_right k k')).symm.trans (M.keeps hk' (Nat.le_add_left k' k))))
  have pd : p = α * 2 + it j r + (β * 2 + it j' r') + 2 := rfl
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  rw [affine n _ r j hj, affine n _ r' j' hj'] at e1 e2
  have e1 : α * 1 + it j r = β * 1 + it j' r' := lin e1 (by omega) (by omega)
  have e2 : α * 2 + it j r = β * 2 + it j' r' := lin e2 (by omega) (by omega)
  have e3 : α = β := by omega
  have e4 : it j r = it j' r' := by omega
  obtain ⟨h1, h2⟩ := pow_split _ _ _ _ e3
  have h3 : j = j' := by omega
  subst h3
  have e : j + (n - j) = n := by omega
  rw [← e, od_add, od_add, h1, e4]

/-! ## The pigeonhole, without choice -/

theorem pigeon : ∀ s (f : Nat → Nat), (∀ i, i ≤ s → f i < s) → ∃ i j, i < j ∧ j ≤ s ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | s + 1, f, h => by
    by_cases hd : ∃ i, i < s + 1 ∧ f i = f (s + 1)
    · obtain ⟨i, h1, h2⟩ := hd
      exact ⟨i, s + 1, h1, Nat.le_refl _, h2⟩
    · have hn : ∀ i, i ≤ s → f i ≠ f (s + 1) := fun i hi e => hd ⟨i, Nat.lt_succ_of_le hi, e⟩
      have hl := h (s + 1) (Nat.le_refl _)
      obtain ⟨i, j, h1, h2, h3⟩ := pigeon s (fun i => if f i = s then f (s + 1) else f i) fun i hi => by
        have a := h i (Nat.le_succ_of_le hi)
        have b := hn i hi
        show (if f i = s then f (s + 1) else f i) < s
        by_cases c : f i = s
        · rw [if_pos c]; omega
        · rw [if_neg c]; omega
      refine ⟨i, j, h1, Nat.le_succ_of_le h2, ?_⟩
      have bi := hn i (Nat.le_trans (Nat.le_of_lt h1) h2)
      have bj := hn j h2
      have h3 : (if f i = s then f (s + 1) else f i) = if f j = s then f (s + 1) else f j := h3
      by_cases ci : f i = s
      · by_cases cj : f j = s
        · rw [ci, cj]
        · rw [if_pos ci, if_neg cj] at h3; exact absurd h3.symm bj
      · by_cases cj : f j = s
        · rw [if_neg ci, if_pos cj] at h3; exact absurd h3 bi
        · rwa [if_neg ci, if_neg cj] at h3
theorem pick {P : Nat → Nat → Prop} : ∀ s, (∀ i, i ≤ s → ∃ q, P i q) → ∃ f : Nat → Nat, ∀ i, i ≤ s → P i (f i)
  | 0, h => by
    obtain ⟨q, hq⟩ := h 0 (Nat.le_refl 0)
    exact ⟨fun _ => q, fun i hi => by rw [Nat.le_zero.mp hi]; exact hq⟩
  | s + 1, h => by
    obtain ⟨f, hf⟩ := pick s fun i hi => h i (Nat.le_succ_of_le hi)
    obtain ⟨q, hq⟩ := h (s + 1) (Nat.le_refl _)
    refine ⟨fun i => if i = s + 1 then q else f i, fun i hi => ?_⟩
    by_cases c : i = s + 1
    · show P i (if i = s + 1 then q else f i); rw [if_pos c, c]; exact hq
    · show P i (if i = s + 1 then q else f i); rw [if_neg c]; exact hf i (by omega)

/-- **Already the bits `j` with `2 ^ j < N` are impossible** for all `N ≥ 1` at once. -/
theorem no_early (M : Mac s A) : ¬ ∀ l, Dig l → M.Early (l.map M.dg) (vl l) := by
  intro h
  obtain ⟨f, hf⟩ := pick (P := fun i q => ∃ (hq : q < s) (r j : Nat), r < 2 ^ s ∧ od s r = i ∧ j ≤ s ∧ M.At s r ⟨q, hq⟩ j) s fun i hi => by
    obtain ⟨r, h1, h2⟩ := some_od s i hi
    obtain ⟨q, j, h3, h4⟩ := falls h h1
    exact ⟨q.1, q.2, r, j, h1, h2, h3, h4⟩
  obtain ⟨i, i', h1, h2, h3⟩ := pigeon s f fun i hi => (hf i hi).1
  obtain ⟨hq, r, j, a1, a2, a3, a4⟩ := hf i (Nat.le_trans (Nat.le_of_lt h1) h2)
  obtain ⟨hq', r', j', b1, b2, b3, b4⟩ := hf i' h2
  have e : (⟨f i, hq⟩ : Fin s) = ⟨f i', hq'⟩ := Fin.ext h3
  rw [e] at a4
  have := same h a1 b1 a3 b3 a4 b4
  omega
/-- **One stack is not enough, also if the machine may stop at `1`.**  No deterministic machine with finitely many states and one stack, over any alphabet, started on the binary digits of `N`, the lowest on top, writes for every `N ≥ 1` the parities of `N, T N, T (T N), …` up to the time when the orbit comes to `1`.  For an `N` that never does, all are asked for; whether there is one is not used. -/
theorem no_until_one (M : Mac s A) : ¬ ∀ l, Dig l → M.Until (l.map M.dg) (vl l) := fun h => no_early M fun l hl => (h l hl).early
/-- The weaker statement in which all parities are asked for, also those after `1`. -/
theorem no_one_stack (M : Mac s A) : ¬ M.Does := fun h => no_early M fun l hl j _ => h l hl j
/-- The same said with numbers: not for every `N ≥ 1` does the machine write the parities of `N`.  (No such `N` is named.) -/
theorem no_one_stack' (M : Mac s A) : ¬ ∀ N, 1 ≤ N → ∃ l, Dig l ∧ vl l = N ∧ M.Tells M.ini (l.map M.dg) N := fun h => no_one_stack M fun l hl => by
  obtain ⟨l', h1, h2, h3⟩ := h (vl l) (dig_pos hl)
  have : l' = l := by
    clear h3 h
    obtain ⟨u, rfl⟩ := hl
    obtain ⟨u', rfl⟩ := h1
    revert u'
    induction u with
    | nil =>
      intro u' h2
      cases u' with
      | nil => rfl
      | cons i u' =>
        have := dig_pos ⟨u', rfl⟩
        have h2 : (if i then 1 else 0) + 2 * vl (u' ++ [true]) = 1 := h2
        omega
    | cons i u ih =>
      intro u' h2
      have p := dig_pos ⟨u, rfl⟩
      cases u' with
      | nil => have h2 : 1 = (if i then 1 else 0) + 2 * vl (u ++ [true]) := h2; omega
      | cons i' u' =>
        have h2 : (if i' then 1 else 0) + 2 * vl (u' ++ [true]) = (if i then 1 else 0) + 2 * vl (u ++ [true]) := h2
        have e : i' = i ∧ vl (u' ++ [true]) = vl (u ++ [true]) := by
          cases i' <;> cases i <;> simp only [if_true, if_false, Bool.false_eq_true] at h2
          · exact ⟨rfl, by omega⟩
          · exact absurd h2 (by omega)
          · exact absurd h2 (by omega)
          · exact ⟨rfl, by omega⟩
        rw [e.1]; exact congrArg (i :: ·) (ih u' e.2)
  rw [this] at h3
  exact h3

/-! ## Starts whose last symbol decides the first parity -/

/-- **The general lemma**: words `u i` for `i ≤ s` with two continuations `w0`, `w1`, which stand for numbers `f i`, `g i` of different parity, all greater than `1`.  Nothing can be written before the continuation is seen, so only the state tells the `f i` apart, and they are too many if they differ modulo `2 ^ p` and are at least `2 ^ p`. -/
theorem late (M : Mac s A) (u : Nat → List A) (w0 w1 : List A) (f g : Nat → Nat) (p : Nat) (hfg : ∀ i, i ≤ s → f i % 2 ≠ g i % 2) (hf : ∀ i, i ≤ s → 1 < f i) (hg : ∀ i, i ≤ s → 1 < g i)
    (hd : ∀ i j, i < j → j ≤ s → f i % 2 ^ p ≠ f j % 2 ^ p) (hP : ∀ i, i ≤ s → 2 ^ p ≤ f i)
    (h0 : ∀ i, i ≤ s → M.Early (u i ++ w0) (f i)) (h1 : ∀ i, i ≤ s → M.Early (u i ++ w1) (g i)) : False := by
  have fall : ∀ i, i ≤ s → ∃ q : Nat, ∃ hq : q < s, ∃ k, ∀ w, M.run k M.ini (u i ++ w) = (⟨q, hq⟩, w, []) := fun i hi => by
    obtain ⟨k1, e1⟩ := h0 i hi 0 (hf i hi)
    obtain ⟨k2, e2⟩ := h1 i hi 0 (hg i hi)
    have e1 := M.keeps e1 (Nat.le_add_right k1 k2)
    have e2 := M.keeps e2 (Nat.le_add_left k2 k1)
    have nb : ∀ os : List Bool, os[0]? = some (it 0 (f i) % 2 == 1) → os[0]? = some (it 0 (g i) % 2 == 1) → False := fun os a b =>
      hfg i hi (par_beq (Option.some.inj (a.symm.trans b)))
    rcases M.split (k1 + k2) M.ini (u i) with ⟨k, q, os, hk, hs⟩ | ⟨q, u', os, hs⟩
    · cases os with
      | nil => exact ⟨q.1, q.2, k, hs⟩
      | cons b os =>
        obtain ⟨m, hm⟩ := Nat.le.dest hk
        rw [← hm, M.run_add, hs] at e1 e2
        exact (nb (b :: os) e1 e2).elim
    · rw [hs] at e1 e2; exact (nb _ e1 e2).elim
  obtain ⟨F, hF⟩ := pick s fall
  obtain ⟨i, j, hij, hj, e⟩ := pigeon s F fun i hi => (hF i hi).1
  obtain ⟨q1, k, a⟩ := hF i (by omega)
  obtain ⟨q2, k', b⟩ := hF j hj
  refine hd i j hij hj (mod_of_par _ _ _ fun m hm => ?_)
  have lt := plt hm
  obtain ⟨x, hx⟩ := h0 i (by omega) m (Nat.lt_of_lt_of_le lt (hP i (by omega)))
  obtain ⟨y, hy⟩ := h0 j hj m (Nat.lt_of_lt_of_le lt (hP j hj))
  have hx := M.keeps hx (Nat.le_add_left x k)
  have hy := M.keeps hy (Nat.le_add_left y k')
  rw [M.run_add, a] at hx
  rw [M.run_add, b] at hy
  have e' : (⟨F i, q1⟩ : Fin s) = ⟨F j, q2⟩ := Fin.ext e
  rw [e'] at hx
  exact par_beq (Option.some.inj ((M.keeps hx (Nat.le_add_right x y)).symm.trans (M.keeps hy (Nat.le_add_left y x))))

theorem rep (a : A) (n : Nat) : List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (a :: ·) ih
/-- **A unary start**, `N` equal symbols. -/
theorem no_unary (M : Mac s A) (a : A) : ¬ ∀ N, 1 ≤ N → M.Early (List.replicate N a) N := fun h => by
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hp : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ ..
  refine late M (fun i => List.replicate (2 ^ (s + 1) + i) a) [] [a] (fun i => 2 ^ (s + 1) + i) (fun i => 2 ^ (s + 1) + i + 1) (s + 1)
    (fun i _ => by omega) (fun i _ => ?_) (fun i _ => ?_) (fun i j hij hj => ?_) (fun i _ => Nat.le_add_right _ _) (fun i _ => ?_) fun i _ => ?_
  · show 1 < 2 ^ (s + 1) + i; omega
  · show 1 < 2 ^ (s + 1) + i + 1; omega
  · show (2 ^ (s + 1) + i) % 2 ^ (s + 1) ≠ (2 ^ (s + 1) + j) % 2 ^ (s + 1)
    rw [Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.append_nil]; exact h _ (by omega)
  · show M.Early (List.replicate _ a ++ [a]) _
    rw [rep]; exact h _ (by omega)
/-- **The highest digit on top.** -/
theorem no_high (M : Mac s A) : ¬ ∀ l, Dig l → M.Early (l.reverse.map M.dg) (vl l) := fun h => by
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hp : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ ..
  have hv : ∀ b i, i ≤ s → M.Early ((R s i).reverse.map M.dg ++ [M.dg b]) ((if b then 1 else 0) + 2 * (2 ^ s + i)) := fun b i hi => by
    have := h (b :: R s i) ⟨b :: low s i, rfl⟩
    rw [List.reverse_cons, List.map_append] at this
    rw [← R_val (Nat.lt_of_le_of_lt hi hs)]; exact this
  refine late M (fun i => (R s i).reverse.map M.dg) [M.dg false] [M.dg true] (fun i => 0 + 2 * (2 ^ s + i)) (fun i => 1 + 2 * (2 ^ s + i)) (s + 1)
    (fun i _ => by omega) (fun i _ => ?_) (fun i _ => ?_) (fun i j hij hj => ?_) (fun i _ => ?_) (hv false) (hv true)
  · show 1 < 0 + 2 * (2 ^ s + i); omega
  · show 1 < 1 + 2 * (2 ^ s + i); omega
  · have e : ∀ x, x ≤ s → (0 + 2 * (2 ^ s + x)) % 2 ^ (s + 1) = 2 * x := fun x hx => by
      rw [show 0 + 2 * (2 ^ s + x) = 2 ^ (s + 1) + 2 * x by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    show (0 + 2 * (2 ^ s + i)) % 2 ^ (s + 1) ≠ (0 + 2 * (2 ^ s + j)) % 2 ^ (s + 1)
    rw [e i (by omega), e j hj]; omega
  · show 2 ^ (s + 1) ≤ 0 + 2 * (2 ^ s + i); omega

/-! ## The tables of `StackTable` -/

/-- The table `t0, t1` as a machine with one state; `o` says which bit, if any, is written when a symbol is read. -/
def tab (t0 t1 : List Bool) (o : Bool → Option Bool) : Mac 1 Bool := ⟨fun q i => (q, (if i then t1 else t0).reverse, o i), fun q => (q, [], none), id, 0⟩
/-- It makes the steps of the table. -/
theorem tab_go {t0 t1 : List Bool} (o : Bool → Option Bool) {k cs ds} (h : StackTable.Go t0 t1 k cs ds) (q : Fin 1) : ((tab t0 t1 o).run k q cs).2.1 = ds := by
  induction h with
  | zero => rfl
  | succ _ ih => rw [StackTable.put_eq] at ih; exact ih
/-- **No stack table writes the parities**, not even up to the time when the orbit comes to `1`. -/
theorem no_table (t0 t1 : List Bool) (o : Bool → Option Bool) : ¬ ∀ l, Dig l → (tab t0 t1 o).Until (l.map (tab t0 t1 o).dg) (vl l) := no_until_one _

end OneStackCollatz
