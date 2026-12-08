import Ski.ParityStack
open Term HnfS

/-!
# A finite state carried along a register in pure S (UNIV-P4-FEEDBACK §59)

Notes: `notes/UNIV-P4-FEEDBACK.md` §59, `notes/checks/univ/fb62_fold.py`.

**Setting.**  Plain head reduction (`Ski.Fuel.step?`) of concrete terms; there is no tape.  `Hd n t t'` of `ParityStack`:
`n` head steps lead from `t` to `t'`, and every term before `t'` has head `S`.

**The register** is one nested term.  A letter is `node t y = S (S t y)`: its handler `t` and the rest `y` of the
register.  Run on two arguments, it passes over the first and hands the second to its handler
(`node_rule`): `S (S t y) B A →² t A (y A) (B A)`.  So the old state `B` is skipped, the handler gets the new state `A`,
and the rest of the register already holds `A` as its stale state.

**States** are the closed codes `code k`: `code 0 = S S` and `code (k + 1) = E (code k)`, with
`E g = S (S (S (S S)) g)` and `E g a z →⁵ z (g z) (a z) ⋯` (`E_rule`).  The handler of a letter that offers `m` is
`S (S (E (code m) Z))`, `Z` any term.

**The model** (`next`).  The state is a number `k`.  In state `0` a letter is looked at, and the next state is its offer
`m`; in state `k + 1` the letter is ignored and the next state is `k`.  So: look at one letter, skip as many letters as
it says, look at the next.  Every automaton given by these codes is of this kind (`code` is defined for all `k`, and the
offers are arbitrary); a state other than `0` cannot depend on the letter.

**Main theorems.**  The end of the register is `node T Y`, `T` and `Y` any terms.
* `fold`: for every register, every first state `k` and all terms `Z₀`, `B`, head reduction of
  `E (code k) Z₀ (reg w B)` arrives in exactly `7 + costs k w` steps at `T` applied to `code k' u`, `Y (code k' u)` and
  further arguments, `k'` the state of the model after `w`.  A letter costs `11` steps in state `0` and `14` otherwise.  All
  terms before have head `S`, so `T` is not entered earlier; `fold_K` states this as the first arrival of `K`, for
  `T = K`.
* `code_inj`, `At.state`: the codes are different terms, and for `T = K` the arrival determines the state.
* `mod_p_zero`: if all `n` letters offer `p - 1` (`p ≥ 1`), the state after them, from state `0`, is `lab p (n % p)`, with
  `lab p i = (p - i) % p`, which is injective on `i < p` (`lab_inj`).  So the state is `n mod p`, for every modulus; `mod_p` is
  the same from any residue.  `mod_p_cost`: the steps for the
  letters are `14 n - 3 ⌈n / p⌉`.
* `two_letters`: if every letter offers `0` or `1`, the last state is the parity of the number of `1`-letters after the
  last `0`-letter (`ones`: of all letters, if there is no `0`-letter).

**What this is not.**  The register is given: it is read once, from its first letter to its last, and nothing is
written.  This is finite control over an input of any length, not a memory, and says nothing about universality.  The
terms `u` (which grow) and the further arguments are not described.
-/

namespace Fold
open ParityReader ParityStack

/-! ## The two rules -/

/-- `E g = S (S (S (S S)) g)`. -/
def E (g : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ g)

/-- A letter: handler `t`, rest `y`. -/
def node (t y : Term) : Term := S ⬝ (S ⬝ t ⬝ y)

/-- **The offer.** -/
theorem E_rule (g a z : Term) :
    Hd 5 (E g ⬝ a ⬝ z) (z ⬝ (g ⬝ z) ⬝ (a ⬝ z) ⬝ (g ⬝ z ⬝ (z ⬝ (g ⬝ z)) ⬝ (a ⬝ z))) := Hd.of_runH rfl

/-- **The letter.**  The stale state `b` is passed over and the fresh state `a` is delivered. -/
theorem node_rule (t y b a : Term) : Hd 2 (node t y ⬝ b ⬝ a) (t ⬝ a ⬝ (y ⬝ a) ⬝ (b ⬝ a)) := Hd.of_runH rfl

/-! ## States, letters, registers -/

/-- The code of state `k`. -/
def code : Nat → Term
  | 0 => S ⬝ S
  | k + 1 => E (code k)

/-- The handler of a letter that offers `m`; `Z` is any term. -/
def handler (m : Nat) (Z : Term) : Term := S ⬝ (S ⬝ (E (code m) ⬝ Z))

/-- A letter: its offer, and the idle term in its handler. -/
abbrev Letter := Nat × Term

/-- The handler of the first letter, or of the end. -/
def hnd (T : Term) : List Letter → Term
  | [] => T
  | (m, Z) :: _ => handler m Z

/-- The register: a nested term, with `node T Y` at its end. -/
def reg (T Y : Term) : List Letter → Term
  | [] => node T Y
  | (m, Z) :: w => node (handler m Z) (reg T Y w)

/-- What the first letter, or the end, holds besides its handler. -/
def rst (T Y : Term) : List Letter → Term
  | [] => Y
  | _ :: w => reg T Y w

theorem reg_eq (T Y : Term) : ∀ w, reg T Y w = node (hnd T w) (rst T Y w)
  | [] => rfl
  | _ :: _ => rfl

/-! ## The model -/

/-- One letter with offer `m`: state `0` takes the offer, a state `k + 1` ignores it. -/
def next : Nat → Nat → Nat
  | 0, m => m
  | k + 1, _ => k

/-- The head steps for one letter. -/
def cost : Nat → Nat
  | 0 => 11
  | _ + 1 => 14

/-- The state after a word. -/
def run (k : Nat) : List Letter → Nat
  | [] => k
  | l :: w => run (next k l.1) w

/-- The head steps for a word. -/
def costs (k : Nat) : List Letter → Nat
  | [] => 0
  | l :: w => cost k + costs (next k l.1) w

/-! ## Simulation -/

/-- The handler `t` is at the head, with state `k` on top and the rest `y` of the register, applied to the state,
second. -/
def At (k : Nat) (t y v : Term) : Prop :=
  ∃ u r, v = List.foldl Term.app (t ⬝ (code k ⬝ u) ⬝ (y ⬝ (code k ⬝ u))) r

/-- A letter read in state `0`. -/
theorem hd_zero (m : Nat) (Z t y u : Term) :
    ∃ u' r, Hd 11 (handler m Z ⬝ (code 0 ⬝ u) ⬝ (node t y ⬝ (code 0 ⬝ u)))
      (List.foldl Term.app (t ⬝ (code m ⬝ u') ⬝ (y ⬝ (code m ⬝ u'))) r) :=
  ⟨code 0 ⬝ u ⬝ (node t y ⬝ (code 0 ⬝ u)), [_, _, _, _, _], Hd.of_runH rfl⟩

/-- A letter read in state `k + 1`. -/
theorem hd_succ (k m : Nat) (Z t y u : Term) :
    ∃ u' r, Hd 14 (handler m Z ⬝ (code (k + 1) ⬝ u) ⬝ (node t y ⬝ (code (k + 1) ⬝ u)))
      (List.foldl Term.app (t ⬝ (code k ⬝ u') ⬝ (y ⬝ (code k ⬝ u'))) r) :=
  ⟨node t y ⬝ (code (k + 1) ⬝ u), [_, _, _, _, _, _, _], Hd.of_runH rfl⟩

/-- **One letter.** -/
theorem letter {k m : Nat} {Z t y v : Term} (h : At k (handler m Z) (node t y) v) :
    ∃ v', Hd (cost k) v v' ∧ At (next k m) t y v' := by
  obtain ⟨u, r, rfl⟩ := h
  cases k with
  | zero =>
    obtain ⟨u', r', h⟩ := hd_zero m Z t y u
    exact ⟨_, h.apps r, u', r' ++ r, by rw [List.foldl_append]; rfl⟩
  | succ k =>
    obtain ⟨u', r', h⟩ := hd_succ k m Z t y u
    exact ⟨_, h.apps r, u', r' ++ r, by rw [List.foldl_append]; rfl⟩

/-- **A word**, from any state. -/
theorem word (T Y : Term) : ∀ (w : List Letter) {k : Nat} {v : Term}, At k (hnd T w) (rst T Y w) v →
    ∃ v', Hd (costs k w) v v' ∧ At (run k w) T Y v'
  | [], _, v, h => ⟨v, .refl v, h⟩
  | (m, Z) :: w, k, v, h => by
    have h' : At k (handler m Z) (node (hnd T w) (rst T Y w)) v := by rw [← reg_eq]; exact h
    obtain ⟨v₁, h1, ha⟩ := letter h'
    obtain ⟨v₂, h2, hb⟩ := word T Y w ha
    exact ⟨v₂, h1.trans h2, hb⟩

/-- The start: seven steps to the first handler, with state `k` on top. -/
theorem start (k : Nat) (Z₀ B t y : Term) :
    ∃ v, Hd 7 (E (code k) ⬝ Z₀ ⬝ (node t y ⬝ B)) v ∧ At k t y v :=
  ⟨_, Hd.of_runH rfl, node t y ⬝ B, [_, _, _], rfl⟩

/-- **The fold.**  For every register `w` with end `node T Y` and every first state `k`, in exactly `7 + costs k w` head
steps, all from terms with head `S`, the run arrives at `T (code k' u) (Y (code k' u)) ⋯`, `k' = run k w`. -/
theorem fold (T Y Z₀ B : Term) (k : Nat) (w : List Letter) :
    ∃ u r, Hd (7 + costs k w) (E (code k) ⬝ Z₀ ⬝ (reg T Y w ⬝ B))
      (List.foldl Term.app (T ⬝ (code (run k w) ⬝ u) ⬝ (Y ⬝ (code (run k w) ⬝ u))) r) := by
  obtain ⟨v, h1, ha⟩ := start k Z₀ B (hnd T w) (rst T Y w)
  obtain ⟨v', h2, u, r, rfl⟩ := word T Y w ha
  rw [reg_eq]
  exact ⟨u, r, h1.trans h2⟩

/-- The same as a first arrival: with `K` as the handler of the end, `K` first reaches the head at step
`7 + costs k w`. -/
theorem fold_K (Y Z₀ B : Term) (k : Nat) (w : List Letter) :
    FirstK (E (code k) ⬝ Z₀ ⬝ (reg K Y w ⬝ B)) (7 + costs k w) := by
  obtain ⟨u, r, h⟩ := fold K Y Z₀ B k w
  have h' := h.iter
  refine ⟨⟨_, h'.1, hdK_foldl r rfl⟩, fun j hj => ?_⟩
  obtain ⟨v, hv, hs⟩ := h'.2 j hj
  exact ⟨v, hv, hdK_of_hdS hs⟩

/-! ## The state can be read off -/

/-- **Different states have different codes.** -/
theorem code_inj : ∀ {j k : Nat}, code j = code k → j = k
  | 0, 0, _ => rfl
  | 0, k + 1, h => by simp [code, E] at h
  | j + 1, 0, h => by simp [code, E] at h
  | j + 1, k + 1, h => by
    simp only [code, E, Term.app.injEq, true_and] at h
    rw [code_inj h]

/-- The codes are closed pure-S terms. -/
theorem pure_code : ∀ k, PureS (code k)
  | 0 => .app .S .S
  | k + 1 => .app .S (.app (.app .S (.app .S (.app .S .S))) (pure_code k))

/-- The first argument of the head `K`. -/
def argK : Term → Option Term
  | app K x => some x
  | app f _ => argK f
  | _ => none

theorem argK_foldl : ∀ (r : List Term) {f a : Term}, argK f = some a → argK (r.foldl Term.app f) = some a
  | [], _, _, h => h
  | x :: r, f, a, h => by
    refine argK_foldl r (f := f ⬝ x) ?_
    cases f with
    | K => simp [argK] at h
    | S => simp [argK] at h
    | I => simp [argK] at h
    | app g b => exact h

/-- With `K` as the handler of the end, a term shows at most one state. -/
theorem At.state {j k : Nat} {y y' v : Term} (h : At j K y v) (h' : At k K y' v) : j = k := by
  obtain ⟨u, r, rfl⟩ := h
  obtain ⟨u', r', e⟩ := h'
  have h1 : argK (List.foldl Term.app (K ⬝ (code j ⬝ u) ⬝ (y ⬝ (code j ⬝ u))) r) = some (code j ⬝ u) :=
    argK_foldl r rfl
  rw [e, argK_foldl r' (f := K ⬝ (code k ⬝ u') ⬝ (y' ⬝ (code k ⬝ u'))) (a := code k ⬝ u') rfl] at h1
  simp only [Option.some.injEq, Term.app.injEq] at h1
  exact (code_inj h1.1).symm

/-! ## Counting modulo `p` -/

/-- The code number for the residue `i` modulo `p`. -/
def lab (p i : Nat) : Nat := (p - i) % p

theorem lab_inj {p i j : Nat} (hi : i < p) (hj : j < p) (h : lab p i = lab p j) : i = j := by
  unfold lab at h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
  | succ i =>
    cases j with
    | zero =>
      rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
    | succ j =>
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

theorem run_append (k : Nat) (w w' : List Letter) : run k (w ++ w') = run (run k w) w' := by
  induction w generalizing k with
  | nil => rfl
  | cons l w ih => exact ih _

theorem costs_append (k : Nat) (w w' : List Letter) : costs k (w ++ w') = costs k w + costs (run k w) w' := by
  induction w generalizing k with
  | nil => exact (Nat.zero_add _).symm
  | cons l w ih => simp only [List.cons_append, costs, run, ih, Nat.add_assoc]

/-- The state goes round: one more letter turns the residue `i` into `i + 1`. -/
theorem next_lab {q i : Nat} (hi : i < q + 1) : next (lab (q + 1) i) q = lab (q + 1) ((i + 1) % (q + 1)) := by
  unfold lab
  cases i with
  | zero =>
    rw [Nat.sub_zero, Nat.mod_self]
    cases q with
    | zero => rfl
    | succ q =>
      rw [Nat.mod_eq_of_lt (a := 0 + 1) (by omega), Nat.mod_eq_of_lt (by omega)]
      show q + 1 = _
      omega
  | succ i =>
    rw [Nat.mod_eq_of_lt (a := q + 1 - (i + 1)) (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, q + 1 - (i + 1) = d + 1 := ⟨q - i - 1, by omega⟩
    rw [hd]
    show d = _
    rcases Nat.lt_or_ge (i + 1 + 1) (q + 1) with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
    · have e : i + 1 + 1 = q + 1 := by omega
      rw [e, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega

/-- **Any modulus.**  If every letter offers `q`, the state after the letters of `w` is the residue of their number
modulo `p = q + 1`. -/
theorem mod_p (q : Nat) : ∀ w : List Letter, (∀ l ∈ w, l.1 = q) → ∀ i, i < q + 1 →
    run (lab (q + 1) i) w = lab (q + 1) ((i + w.length) % (q + 1))
  | [], _, i, hi => by
    show lab (q + 1) i = lab (q + 1) (i % (q + 1))
    rw [Nat.mod_eq_of_lt hi]
  | l :: w, h, i, hi => by
    have hl : l.1 = q := h l (List.mem_cons_self ..)
    show run (next (lab (q + 1) i) l.1) w = _
    rw [hl, next_lab hi, mod_p q w (fun l' h' => h l' (List.mem_cons_of_mem _ h')) _ (Nat.mod_lt _ (Nat.succ_pos q)),
      Nat.mod_add_mod, List.length_cons]
    congr 2
    omega

/-- The same from state `0`: `n` letters that offer `q` lead to the code of `n mod (q + 1)`. -/
theorem mod_p_zero (q : Nat) (w : List Letter) (h : ∀ l ∈ w, l.1 = q) :
    run 0 w = lab (q + 1) (w.length % (q + 1)) := by
  have := mod_p q w h 0 (Nat.succ_pos q)
  rw [Nat.zero_add] at this
  rw [← this]
  unfold lab
  rw [Nat.sub_zero, Nat.mod_self]

/-! ## Head steps -/

/-- The number of letters that are looked at, i.e. read in state `0`. -/
def looks (k : Nat) : List Letter → Nat
  | [] => 0
  | l :: w => (match k with | 0 => 1 | _ + 1 => 0) + looks (next k l.1) w

/-- `14` steps per letter, `3` fewer for a letter that is looked at. -/
theorem costs_looks : ∀ (w : List Letter) (k : Nat), costs k w + 3 * looks k w = 14 * w.length
  | [], _ => rfl
  | l :: w, 0 => by
    have ih := costs_looks w (next 0 l.1)
    show 11 + costs (next 0 l.1) w + 3 * (1 + looks (next 0 l.1) w) = 14 * (w.length + 1)
    omega
  | l :: w, k + 1 => by
    have ih := costs_looks w (next (k + 1) l.1)
    show 14 + costs (next (k + 1) l.1) w + 3 * (0 + looks (next (k + 1) l.1) w) = 14 * (w.length + 1)
    omega

/-- If all letters offer `q`, each look adds `q + 1` to the state and each letter takes off `1`. -/
theorem run_looks (q : Nat) : ∀ (w : List Letter) (k : Nat), (∀ l ∈ w, l.1 = q) →
    run k w + w.length = k + (q + 1) * looks k w
  | [], _, _ => rfl
  | l :: w, 0, h => by
    have hl : l.1 = q := h l (List.mem_cons_self ..)
    have ih := run_looks q w (next 0 l.1) fun l' h' => h l' (List.mem_cons_of_mem _ h')
    show run (next 0 l.1) w + (w.length + 1) = 0 + (q + 1) * (1 + looks (next 0 l.1) w)
    have e : next 0 l.1 = q := hl
    rw [e] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega
  | l :: w, k + 1, h => by
    have ih := run_looks q w (next (k + 1) l.1) fun l' h' => h l' (List.mem_cons_of_mem _ h')
    show run (next (k + 1) l.1) w + (w.length + 1) = k + 1 + (q + 1) * (0 + looks (next (k + 1) l.1) w)
    have e : next (k + 1) l.1 = k := rfl
    rw [e] at ih ⊢
    rw [Nat.zero_add]
    omega

theorem run_le (q : Nat) : ∀ (w : List Letter) (k : Nat), k ≤ q → (∀ l ∈ w, l.1 ≤ q) → run k w ≤ q
  | [], _, hk, _ => hk
  | l :: w, k, hk, h => by
    refine run_le q w (next k l.1) ?_ fun l' h' => h l' (List.mem_cons_of_mem _ h')
    cases k with
    | zero => exact h l (List.mem_cons_self ..)
    | succ k => exact Nat.le_of_succ_le hk

/-- Counting modulo `p = q + 1`: one letter in `p` is looked at, `⌈n / p⌉` in all. -/
theorem looks_mod_p (q : Nat) (w : List Letter) (h : ∀ l ∈ w, l.1 = q) :
    looks 0 w = (w.length + q) / (q + 1) := by
  have h1 := run_looks q w 0 h
  have h2 := run_le q w 0 (Nat.zero_le q) fun l hl => Nat.le_of_eq (h l hl)
  symm
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm]; omega
  · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]; omega

/-- **The steps of the count modulo `p = q + 1`**: `14 n - 3 ⌈n / p⌉` for `n` letters. -/
theorem mod_p_cost (q : Nat) (w : List Letter) (h : ∀ l ∈ w, l.1 = q) :
    costs 0 w + 3 * ((w.length + q) / (q + 1)) = 14 * w.length := by
  rw [← looks_mod_p q w h]
  exact costs_looks w 0

/-! ## Two letters -/

theorem ones (v : List Letter) (hv : ∀ l ∈ v, l.1 = 1) : run 0 v = v.length % 2 := by
  rw [mod_p_zero 1 v hv]
  unfold lab
  rcases Nat.mod_two_eq_zero_or_one v.length with h | h <;> rw [h]

/-- **Offers `0` and `1` only**: the last state is the parity of the number of `1`-letters after the last `0`-letter. -/
theorem two_letters (w v : List Letter) (Z : Term) (hw : ∀ l ∈ w, l.1 ≤ 1) (hv : ∀ l ∈ v, l.1 = 1) :
    run 0 (w ++ (0, Z) :: v) = v.length % 2 := by
  have h1 := run_le 1 w 0 (Nat.zero_le 1) hw
  rw [run_append]
  show run (next (run 0 w) 0) v = _
  have e : next (run 0 w) 0 = 0 := by
    cases hr : run 0 w with
    | zero => rfl
    | succ k =>
      rw [hr] at h1
      show k = 0
      omega
  rw [e, ones v hv]

/-- The parity of `n` in head reduction: `n` letters `I` (offer `1`) bring `K` to the head with `code (n % 2)` on top. -/
theorem parity (Y Z₀ B : Term) (w : List Letter) (h : ∀ l ∈ w, l.1 = 1) :
    ∃ u r, Hd (7 + costs 0 w) (E (code 0) ⬝ Z₀ ⬝ (reg K Y w ⬝ B))
      (List.foldl Term.app (K ⬝ (code (w.length % 2) ⬝ u) ⬝ (Y ⬝ (code (w.length % 2) ⬝ u))) r) := by
  have := fold K Y Z₀ B 0 w
  rwa [ones w h] at this

/-! ## Purity -/

/-- The register is pure S if its idle terms and its end are. -/
theorem pure_reg {T Y : Term} (hT : PureS T) (hY : PureS Y) : ∀ {w : List Letter}, (∀ l ∈ w, PureS l.2) →
    PureS (reg T Y w)
  | [], _ => .app .S (.app (.app .S hT) hY)
  | (m, _) :: w, h =>
    .app .S (.app (.app .S (.app .S (.app .S (.app (.app .S (.app (.app .S (.app .S (.app .S .S))) (pure_code m)))
      (h _ (List.mem_cons_self ..)))))) (pure_reg hT hY (w := w) fun l h' => h l (List.mem_cons_of_mem _ h')))

end Fold
