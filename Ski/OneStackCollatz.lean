import Ski.TableStrength

/-!
# One stack cannot run the Collatz map on binary digits (UNIV-P4-FEEDBACK §151)

Notes: `notes/UNIV-P4-FEEDBACK.md` §151.  The theorem is about stack machines and numbers, not about `S`.

`T N = N / 2` for even `N` and `(3 N + 1) / 2` for odd `N`; `it j N` is `T` applied `j` times, and the `j`-th parity of `N` is that of `it j N`.

**The machines** (`Mac`).  Finitely many states `Fin s` and one stack.  In one step a machine takes the top symbol off, puts a word on, changes its state and writes at most one bit.
There is no input besides the stack.  On the empty stack it goes on in a way that depends on the state (`bot`), and it may write there too.  A machine that halts is one that stays as it is and writes nothing.
**The alphabet is any type, also an infinite one:** when the next raw digit is read, everything that was above it is gone, and only the state goes on.  (But all symbols that are made are used up by then: see below on data inside symbols.)

**The task** (`Tells`).  The start stack holds the binary digits of `N ≥ 1`, the lowest on top and the highest one, a `1`, at the bottom, each digit as one symbol (`dg`).  The machine has to write the parities of `N, T N, T (T N), …`: for every `j` the `j`-th bit is written at some time and is the `j`-th parity.
`digits` says that every `N ≥ 1` has such digits.  `0` is not asked for.

**The theorem** (`no_one_stack`): no machine does this for all `N ≥ 1`.  `no_table`: in particular no table of `StackTable`, whatever bit it writes for each symbol; `tab_go` ties the machine `tab` to the steps `Go` there.

**The proof** (the Poet's, §151).
* `affine`: `it j (2 ^ n * R + r) = 3 ^ od j r * 2 ^ (n - j) * R + it j r` for `j ≤ n`, where `od j r` counts the odd numbers among the first `j`.  So the first `n` parities do not depend on `R`, and the next one does.
* `falls`: on the `n` low digits `r` the machine must therefore come to the digits of `R`, in some state, before it has written more than `n` bits.
* `same`: if `r` and `r'` come there in the same state, they have written equally many bits and have equally many odd numbers among the first `n`.  Here it is used that a parity sequence determines its number (`par_inj`), for `R = 1` and `R = 2` only.
* `some_od`: that count takes all values `0, …, n`; with `n = s` states this contradicts the pigeonhole (`pigeon`).

**What had to be added to the hand proof.**  (1) "Has `r` fallen?" is decided only up to the time when the needed bits are written (`split`); so no case distinction on an endless run is used.  (2) Equal slopes give equal counts among the first `j` steps only; for the first `n` one also needs `it j r = it j' r'`, which is the constant term.

**What this is not.**  It is about this encoding: if `N` is written as its own parity word, popping the stack does the task, and the encoding holds the answer.
It is about writing the parities, not about the set of numbers on which a machine stops, which is trivial if the conjecture holds.
It does not cover machines that use a symbol as a second store and keep it while the stack below is read: here a symbol that is taken off can only leave a state.
That no table with finitely many states added to it does the task is this theorem for `Mac`; no machine in pure `S` with states is built here.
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
theorem mod_of_par (a b : Nat) (h : ∀ i, it i a % 2 = it i b % 2) : ∀ n, a % 2 ^ n = b % 2 ^ n
  | 0 => by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | n + 1 => by
    have ih := mod_of_par a b h n
    have ha : 2 ^ n * (a / 2 ^ n) + a % 2 ^ n = a := Nat.div_add_mod a _
    have hb : 2 ^ n * (b / 2 ^ n) + a % 2 ^ n = b := by rw [ih]; exact Nat.div_add_mod b _
    have hp := h n
    rw [← ha, ← hb, affine_top, affine_top] at hp
    have h1 := odd_mul (3 ^ od n (a % 2 ^ n)) (a / 2 ^ n) (three_odd _)
    have h2 := odd_mul (3 ^ od n (a % 2 ^ n)) (b / 2 ^ n) (three_odd _)
    have hq : a / 2 ^ n % 2 = b / 2 ^ n % 2 := by omega
    rw [Nat.pow_succ, mod_two_mul (Nat.two_pow_pos n), mod_two_mul (Nat.two_pow_pos n), hq, ih]
/-- **The parities determine the number.** -/
theorem par_inj {a b : Nat} (h : ∀ i, it i a % 2 = it i b % 2) : a = b := by
  have e := mod_of_par a b h (a + b)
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

/-- The machine does the task. -/
def Mac.Does (M : Mac s A) : Prop := ∀ l, Dig l → M.Tells M.ini (l.map M.dg) (vl l)
/-- The digits of `1` and of `2`. -/
def rr : Bool → List Bool
  | false => [true]
  | true => [false, true]
theorem rr_dig (u : List Bool) : ∀ b, Dig (u ++ rr b)
  | false => ⟨u, rfl⟩
  | true => ⟨u ++ [false], (List.append_assoc u [false] [true]).symm⟩

/-- The bit `n` cannot be written before the digits of `R` are seen. -/
theorem no_bit {n r : Nat} {os : List Bool} (h1 : os[n]? = some (it n (2 ^ n * 1 + r) % 2 == 1)) (h2 : os[n]? = some (it n (2 ^ n * 2 + r) % 2 == 1)) : False := by
  have e := Option.some.inj (h1.symm.trans h2)
  rw [affine_top, affine_top] at e
  have h3 := three_odd (od n r)
  have e' : (3 ^ od n r * 1 + it n r) % 2 = 1 ↔ (3 ^ od n r * 2 + it n r) % 2 = 1 := by
    constructor
    · intro h; exact beq_iff_eq.mp (e ▸ beq_iff_eq.mpr h)
    · intro h; exact beq_iff_eq.mp (e.symm ▸ beq_iff_eq.mpr h)
  by_cases h4 : it n r % 2 = 0
  · exact absurd (e'.mp (by omega)) (by omega)
  · exact absurd (e'.mpr (by omega)) (by omega)
/-- The state in which the machine has used up the `n` digits `r`, and the number of bits written by then. -/
def Mac.At (M : Mac s A) (n r : Nat) (q : Fin s) (j : Nat) : Prop := ∃ k os, os.length = j ∧ ∀ w, M.run k M.ini ((low n r).map M.dg ++ w) = (q, w, os)
/-- **The machine must come to the digits of `R`**, with at most `n` bits written. -/
theorem falls {M : Mac s A} (h : M.Does) {n r : Nat} (hr : r < 2 ^ n) : ∃ q j, j ≤ n ∧ M.At n r q j := by
  have t : ∀ b, ∃ k, (M.run k M.ini ((low n r).map M.dg ++ (rr b).map M.dg)).2.2[n]? = some (it n (2 ^ n * vl (rr b) + r) % 2 == 1) := fun b => by
    obtain ⟨k, hk⟩ := h _ (rr_dig (low n r) b) n
    rw [vl_low n r _ hr, List.map_append] at hk
    exact ⟨k, hk⟩
  obtain ⟨k1, h1⟩ := t false
  obtain ⟨k2, h2⟩ := t true
  have h1' := M.keeps h1 (Nat.le_add_right k1 k2)
  have h2' := M.keeps h2 (Nat.le_add_left k2 k1)
  rcases M.split (k1 + k2) M.ini ((low n r).map M.dg) with ⟨k, q, os, hk, hs⟩ | ⟨q, u, os, hs⟩
  · refine ⟨q, os.length, Nat.le_of_not_lt fun hl => ?_, k, os, rfl, hs⟩
    have g : ∀ b x, (M.run (k1 + k2) M.ini ((low n r).map M.dg ++ (rr b).map M.dg)).2.2[n]? = some x → os[n]? = some x := fun b x hx => by
      obtain ⟨i, hi⟩ := Nat.le.dest hk
      rw [← hi, M.run_add, hs] at hx
      exact (List.getElem?_append_left hl).symm.trans hx
    exact no_bit (g false _ h1') (g true _ h2')
  · rw [hs] at h1' h2'
    exact (no_bit h1' h2').elim
/-- After the fall the machine goes on with the parities of `it j N`. -/
theorem after {M : Mac s A} (h : M.Does) {n r : Nat} (hr : r < 2 ^ n) {q j} (ha : M.At n r q j) (b : Bool) : M.Tells q ((rr b).map M.dg) (it j (2 ^ n * vl (rr b) + r)) := by
  obtain ⟨k, os, hl, hs⟩ := ha
  intro i
  obtain ⟨k', hk⟩ := h _ (rr_dig (low n r) b) (j + i)
  rw [vl_low n r _ hr, List.map_append] at hk
  have hk := M.keeps hk (Nat.le_add_left k' k)
  rw [M.run_add, hs, List.getElem?_append_right (by rw [hl]; exact Nat.le_add_right j i), hl, Nat.add_sub_cancel_left, it_add] at hk
  exact ⟨k', hk⟩
/-- A run writes the parities of one number only. -/
theorem tells_one {M : Mac s A} {q l a b} (h : M.Tells q l a) (h' : M.Tells q l b) : a = b := par_inj fun i => by
  obtain ⟨k, hk⟩ := h i
  obtain ⟨k', hk'⟩ := h' i
  have e := Option.some.inj ((M.keeps hk (Nat.le_add_right k k')).symm.trans (M.keeps hk' (Nat.le_add_left k' k)))
  have e' : it i a % 2 = 1 ↔ it i b % 2 = 1 := ⟨fun h => beq_iff_eq.mp (e ▸ beq_iff_eq.mpr h), fun h => beq_iff_eq.mp (e.symm ▸ beq_iff_eq.mpr h)⟩
  by_cases h1 : it i a % 2 = 1
  · rw [h1, e'.mp h1]
  · have h2 : ¬ it i b % 2 = 1 := fun h => h1 (e'.mpr h)
    omega
/-- **The same state, the same number of odd steps.** -/
theorem same {M : Mac s A} (h : M.Does) {n r r' : Nat} (hr : r < 2 ^ n) (hr' : r' < 2 ^ n) {q j j'} (hj : j ≤ n) (hj' : j' ≤ n) (a : M.At n r q j) (a' : M.At n r' q j') :
    j = j' ∧ od n r = od n r' := by
  have e1 : it j (2 ^ n * 1 + r) = it j' (2 ^ n * 1 + r') := tells_one (after h hr a false) (after h hr' a' false)
  have e2 : it j (2 ^ n * 2 + r) = it j' (2 ^ n * 2 + r') := tells_one (after h hr a true) (after h hr' a' true)
  rw [affine n 1 r j hj, affine n 1 r' j' hj'] at e1
  rw [affine n 2 r j hj, affine n 2 r' j' hj'] at e2
  have e3 : 3 ^ od j r * 2 ^ (n - j) = 3 ^ od j' r' * 2 ^ (n - j') := by omega
  have e4 : it j r = it j' r' := by omega
  obtain ⟨h1, h2⟩ := pow_split _ _ _ _ e3
  have h3 : j = j' := by omega
  subst h3
  refine ⟨rfl, ?_⟩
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

/-- **One stack is not enough.**  No deterministic machine with finitely many states and one stack, over any alphabet, writes the parities of `N, T N, T (T N), …` for every `N ≥ 1`, when it is started on the binary digits of `N`, the lowest on top. -/
theorem no_one_stack (M : Mac s A) : ¬ M.Does := by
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
  have := (same h a1 b1 a3 b3 a4 b4).2
  omega
/-- The same for all `N`: there is a number `≥ 1` whose parities the machine does not write. -/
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

/-! ## The tables of `StackTable` -/

/-- The table `t0, t1` as a machine with one state; `o` says which bit, if any, is written when a symbol is read. -/
def tab (t0 t1 : List Bool) (o : Bool → Option Bool) : Mac 1 Bool := ⟨fun q i => (q, (if i then t1 else t0).reverse, o i), fun q => (q, [], none), id, 0⟩
/-- It makes the steps of the table. -/
theorem tab_go {t0 t1 : List Bool} (o : Bool → Option Bool) {k cs ds} (h : StackTable.Go t0 t1 k cs ds) (q : Fin 1) : ((tab t0 t1 o).run k q cs).2.1 = ds := by
  induction h with
  | zero => rfl
  | succ _ ih => rw [StackTable.put_eq] at ih; exact ih
/-- **No stack table writes the parities.** -/
theorem no_table (t0 t1 : List Bool) (o : Bool → Option Bool) : ¬ (tab t0 t1 o).Does := no_one_stack _

end OneStackCollatz
