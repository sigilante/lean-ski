import Ski.Unit
open Term HnfS

/-!
# A transfer loop in pure S (UNIV-P4-FEEDBACK §75)

Notes: `notes/UNIV-P4-FEEDBACK.md` §75, `notes/checks/univ/fb85_transfer.py`.

**Setting.**  Plain head reduction.  `Hd n t t'` (`ParityStack`): `n` head steps lead from `t` to `t'`, and every term before
`t'` has head `S`.  A tape is a nested term `c₁ (c₂ (⋯))`; an address is a tail of it.  A cell is called as `c P x y ⋯`, with
`P` the address after it and `x, y, …` the stack.

**The loop.**  The handler is the single cell `S S`, at the address `hdl P = S S P`.  The number `m` is given as data:
`dat P e 0 = S e` and `dat P e (m + 1) = S (hdl P (dat P e m))`; it contains the address of the handler and the exit `e`.
* `transfer`: `hdl P (dat P e m) A ⋯` arrives in exactly `3 (m + 1)` head steps at `e R ⋯`, where `R = res P e m A` is
  `P M₀ (P M₁ (⋯ (P Mₘ A)))` with `Mᵢ = dat P e i`: one layer for each call of the handler.  `P`, `e`, `A` and the further
  arguments are any terms, and `P`, `e` do not depend on `m`.  If the head of `e` is not `S`, this is the first arrival of
  `e`; otherwise it need not be.
* `res_inj`: for fixed `P`, `e`, `A` the results for different `m` are different terms.

**The result is again a number.**  If the cells at `P` are `S`, `β` (`rd E = S (β E)`, any `E` after them), then the run of
`res P e m A` consists of `m + 1` calls of `P`, with `M₀, …, Mₘ` on top in this order and `6` steps each, and then `A` is at
the head (`read_back`).  For `A = β E` the head is at `P` once more, inside the last call (`extra_call`).  That the loop does
work is shown by this number of layers; `res_inj` alone would also hold for a loop that hands back its data.

**One tape.**  `tp Q` has the cells `S S`, `S`, `β`, `β` and then `Q`; the exit is the address `ex Q` of its fourth cell.
`tp_transfer`: the loop on this tape.  `first_exit`: it arrives at the exit for the first time.  `tp_K`: with the marker `K` for `A`, `K` first comes to the head at step `9 m + 14`,
after the loop and the run of its result.  The tape and the data are pure S if `Q` is (`pure_tp`, `pure_dat`).

**What this is not.**  The number `m` is given.  The result is a number of another kind than the data: its layers are calls
`P M A`, not `S (h M)`, and its layers contain the data `Mᵢ`.  So the loop is not shown to run on its own result, and no
iteration is claimed.  Entered at the handler the loop makes `m + 1` layers; entered at the data, `m` (`direct`).  The data is made
for one tape: each unit contains the address of the handler, and the base contains the exit.  So the data, not a test on the
tape, decides between going round and leaving.  As `hdl P M` contracts to `S M (P M)`, the data is one inner step per unit away
from a numeral of `Unit` with the codes `P Mᵢ`; new is that a cell of the tape makes the layer and that the layer calls the
tape.  The further arguments left behind are not described.  Nothing here says anything about universality.
-/

namespace TransferLoop
open S10 ParityReader ParitySwitch ParityStack

/-- The address of the handler: the cell `S S`, then `P`. -/
def hdl (P : Term) : Term := S ⬝ S ⬝ P

/-- The number `m` as data, for the handler `hdl P` and the exit `e`. -/
def dat (P e : Term) : Nat → Term
  | 0 => S ⬝ e
  | m + 1 => S ⬝ (hdl P ⬝ dat P e m)

/-- The result: the layers `P Mᵢ`, `i = 0` outermost and `i = m` innermost, around `a`. -/
def res (P e : Term) : Nat → Term → Term
  | 0, a => P ⬝ dat P e 0 ⬝ a
  | m + 1, a => res P e m (P ⬝ dat P e (m + 1) ⬝ a)

/-- **The handler.**  It puts one layer around `a` and runs `M`. -/
theorem call (P M a : Term) : Hd 2 (hdl P ⬝ M ⬝ a) (M ⬝ a ⬝ (P ⬝ M ⬝ a)) := .of_runH rfl

/-- A unit of the data calls the handler, with the rest of the data on top. -/
theorem dat_succ (P e b a : Term) (m : Nat) :
    Hd 1 (dat P e (m + 1) ⬝ b ⬝ a) (hdl P ⬝ dat P e m ⬝ a ⬝ (b ⬝ a)) := .of_runH rfl

/-- The base of the data leaves at `e`. -/
theorem dat_zero (P e b a : Term) : Hd 1 (dat P e 0 ⬝ b ⬝ a) (e ⬝ a ⬝ (b ⬝ a)) := .of_runH rfl

/-- **The transfer loop.**  Exactly `3 (m + 1)` head steps lead to the exit, with the result on top. -/
theorem transfer (P e : Term) : ∀ (m : Nat) (a : Term) (r : List Term),
    ∃ r', Hd (3 * (m + 1)) (List.foldl Term.app (hdl P ⬝ dat P e m ⬝ a) r) (List.foldl Term.app (e ⬝ res P e m a) r')
  | 0, a, r => ⟨_ :: r, ((call P (dat P e 0) a).trans (dat_zero P e a _)).apps r⟩
  | m + 1, a, r => by
    have h1 := ((call P (dat P e (m + 1)) a).trans (dat_succ P e a (P ⬝ dat P e (m + 1) ⬝ a) m)).apps r
    obtain ⟨r', h2⟩ := transfer P e m (P ⬝ dat P e (m + 1) ⬝ a) ((a ⬝ (P ⬝ dat P e (m + 1) ⬝ a)) :: r)
    exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-! ## Different numbers give different results -/

/-- The number of leaves. -/
def sz : Term → Nat
  | .app a b => sz a + sz b
  | _ => 1

theorem sz_pos : ∀ t : Term, 0 < sz t
  | .app a _ => Nat.lt_of_lt_of_le (sz_pos a) (Nat.le_add_right _ _)
  | .S => Nat.one_pos
  | .K => Nat.one_pos
  | .I => Nat.one_pos

/-- The leaves of the layers of `res P e m`. -/
def ext (P e : Term) : Nat → Nat
  | 0 => sz P + sz (dat P e 0)
  | m + 1 => ext P e m + (sz P + sz (dat P e (m + 1)))

theorem sz_res (P e : Term) : ∀ (m : Nat) (a : Term), sz (res P e m a) = ext P e m + sz a
  | 0, _ => rfl
  | m + 1, a => by
    rw [res, sz_res P e m]
    show ext P e m + (sz P + sz (dat P e (m + 1)) + sz a) = ext P e m + (sz P + sz (dat P e (m + 1))) + sz a
    omega

theorem ext_lt (P e : Term) (m : Nat) : ∀ k, ext P e m < ext P e (m + k + 1)
  | 0 => by
    show ext P e m < ext P e m + (sz P + sz (dat P e (m + 1)))
    have := sz_pos P
    omega
  | k + 1 => by
    have h := ext_lt P e m k
    show ext P e m < ext P e (m + k + 1) + (sz P + sz (dat P e (m + k + 1 + 1)))
    omega

/-- **The results for different numbers are different terms.** -/
theorem res_inj (P e a : Term) {m n : Nat} (h : res P e m a = res P e n a) : m = n := by
  have hs : ext P e m = ext P e n := by
    have := congrArg sz h
    rw [sz_res, sz_res] at this
    omega
  rcases Nat.lt_trichotomy m n with l | l | l
  · have := ext_lt P e m (n - m - 1)
    rw [show m + (n - m - 1) + 1 = n by omega] at this
    omega
  · exact l
  · have := ext_lt P e n (m - n - 1)
    rw [show n + (m - n - 1) + 1 = m by omega] at this
    omega

/-! ## The result run as a number -/

/-- The cells `S`, `β`, then `E`. -/
def rd (E : Term) : Term := S ⬝ (β ⬝ E)

/-- `Calls P ms t v`: the head run from `t` to `v` consists of calls `P M a ⋯` with the tops `M` listed in `ms`, each leading
in `6` head steps to its second argument `a` at the head. -/
inductive Calls (P : Term) : List Term → Term → Term → Prop
  | nil (t : Term) : Calls P [] t t
  | cons {M a v : Term} {r r' ms : List Term} :
      Hd 6 (List.foldl Term.app (P ⬝ M ⬝ a) r) (List.foldl Term.app a r') → Calls P ms (List.foldl Term.app a r') v →
      Calls P (M :: ms) (List.foldl Term.app (P ⬝ M ⬝ a) r) v

theorem Calls.hd {P : Term} {ms : List Term} {t v : Term} (h : Calls P ms t v) : Hd (6 * ms.length) t v := by
  induction h with
  | nil t => exact .refl t
  | cons h1 _ ih => exact (h1.trans ih).cast (by simp only [List.length_cons]; omega)

theorem Calls.append {P : Term} {ms ns : List Term} {t u v : Term} (h : Calls P ms t u) (h' : Calls P ns u v) :
    Calls P (ms ++ ns) t v := by
  induction h with
  | nil t => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

/-- One layer: `a` is run. -/
theorem layer (E M a : Term) (r : List Term) :
    ∃ r', Hd 6 (List.foldl Term.app (rd E ⬝ M ⬝ a) r) (List.foldl Term.app a r') := by
  have h : Hd 6 (rd E ⬝ M ⬝ a)
      (a ⬝ (a ⬝ (S ⬝ a) ⬝ (E ⬝ a)) ⬝ (E ⬝ a ⬝ (a ⬝ (S ⬝ a) ⬝ (E ⬝ a))) ⬝ (M ⬝ a)) := .of_runH rfl
  exact ⟨_ :: _ :: _ :: r, h.apps r⟩

/-- The data `M₀, …, Mₘ`. -/
def dats (P e : Term) : Nat → List Term
  | 0 => [dat P e 0]
  | m + 1 => dats P e m ++ [dat P e (m + 1)]

theorem dats_length (P e : Term) : ∀ m, (dats P e m).length = m + 1
  | 0 => rfl
  | m + 1 => by rw [dats, List.length_append, dats_length P e m]; rfl

/-- **The result is a number**: it calls `P` with `M₀, …, Mₘ` on top, in this order, and then `a` is at the head. -/
theorem read_back (E e : Term) : ∀ (m : Nat) (a : Term) (r : List Term),
    ∃ r', Calls (rd E) (dats (rd E) e m) (List.foldl Term.app (res (rd E) e m a) r) (List.foldl Term.app a r')
  | 0, a, r => by
    obtain ⟨r', h⟩ := layer E (dat (rd E) e 0) a r
    exact ⟨r', .cons h (.nil _)⟩
  | m + 1, a, r => by
    obtain ⟨r₁, h₁⟩ := read_back E e m (rd E ⬝ dat (rd E) e (m + 1) ⬝ a) r
    obtain ⟨r', h⟩ := layer E (dat (rd E) e (m + 1)) a r₁
    exact ⟨r', h₁.append (.cons h (.nil _))⟩

/-! ## One tape -/

/-- The exit: the cell `β`, then `Q`. -/
def ex (Q : Term) : Term := β ⬝ Q

/-- The tape `S S`, `S`, `β`, `β`, then `Q`. -/
def tp (Q : Term) : Term := tape [S ⬝ S, S, β, β] Q

theorem tp_eq (Q : Term) : tp Q = hdl (rd (ex Q)) := rfl

/-- The number `m` as data for the tape `tp Q`. -/
def num (Q : Term) (m : Nat) : Term := dat (rd (ex Q)) (ex Q) m

/-- The result of the loop on the tape `tp Q`. -/
def out (Q : Term) (m : Nat) (a : Term) : Term := res (rd (ex Q)) (ex Q) m a

/-- **The loop on one tape, for every `m`**: the fourth cell is reached with the result on top; run by this cell, the result
runs through `m + 1` calls of the second cell, and then `a` is at the head. -/
theorem tp_transfer (Q : Term) (m : Nat) (a : Term) (r : List Term) :
    ∃ r₁ r₂ r₃, Hd (3 * (m + 1)) (List.foldl Term.app (tp Q ⬝ num Q m ⬝ a) r) (List.foldl Term.app (ex Q ⬝ out Q m a) r₁) ∧
      Hd 5 (List.foldl Term.app (ex Q ⬝ out Q m a) r₁) (List.foldl Term.app (out Q m a) r₂) ∧
      Calls (rd (ex Q)) (dats (rd (ex Q)) (ex Q) m) (List.foldl Term.app (out Q m a) r₂) (List.foldl Term.app a r₃) := by
  obtain ⟨r₁, h1⟩ := transfer (rd (ex Q)) (ex Q) m a r
  have h2 : ∀ R, Hd 5 (ex Q ⬝ R) (R ⬝ (R ⬝ (S ⬝ R) ⬝ (Q ⬝ R)) ⬝ (Q ⬝ R ⬝ (R ⬝ (S ⬝ R) ⬝ (Q ⬝ R)))) := fun _ => .of_runH rfl
  obtain ⟨r₃, h3⟩ := read_back (ex Q) (ex Q) m a (_ :: _ :: r₁)
  exact ⟨r₁, _, r₃, h1, (h2 _).apps r₁, h3⟩

theorem out_inj (Q a : Term) {m n : Nat} (h : out Q m a = out Q n a) : m = n := res_inj _ _ _ h

/-- With the marker `K`: it first comes to the head at step `9 m + 14`. -/
theorem tp_K (Q : Term) (m : Nat) : FirstK (tp Q ⬝ num Q m ⬝ K) (9 * m + 14) := by
  obtain ⟨r₁, r₂, r₃, h1, h2, h3⟩ := tp_transfer Q m K []
  have h := ((h1.trans h2).trans h3.hd).cast (m := 9 * m + 14) (by rw [dats_length]; omega)
  exact UnitNum.firstK_of_hd h (hdK_foldl r₃ rfl)

/-! ## Entry at the data, and the first arrival at the exit -/

/-- The result with `m` layers. -/
def res' (P e : Term) : Nat → Term → Term
  | 0, a => a
  | m + 1, a => res P e m a

/-- **Entered at the data** instead of the handler, the loop makes exactly `m` layers, in `3 m + 1` steps. -/
theorem direct (P e b a : Term) (r : List Term) : ∀ m : Nat,
    ∃ r', Hd (3 * m + 1) (List.foldl Term.app (dat P e m ⬝ b ⬝ a) r) (List.foldl Term.app (e ⬝ res' P e m a) r')
  | 0 => ⟨_ :: r, (dat_zero P e b a).apps r⟩
  | m + 1 => by
    obtain ⟨r', h⟩ := transfer P e m a ((b ⬝ a) :: r)
    exact ⟨r', (((dat_succ P e b a m).apps r).trans h).cast (by omega)⟩

/-- For `a = β E` the head is at `P` once more, inside the call. -/
theorem extra_call (E M : Term) : ∃ x y, Hd 5 (rd E ⬝ M ⬝ (β ⬝ E)) (rd E ⬝ (E ⬝ (β ⬝ E)) ⬝ x ⬝ y) := ⟨_, _, .of_runH rfl⟩

/-- The first argument of the head. -/
def arg1 : Term → Option Term
  | .app f x => match f with
    | .app _ _ => arg1 f
    | _ => some x
  | _ => none

theorem arg1_foldl : ∀ (r : List Term) (f x : Term), arg1 (List.foldl Term.app (f ⬝ x) r) = arg1 (f ⬝ x)
  | [], _, _ => rfl
  | y :: r, f, x => by
    show arg1 (List.foldl Term.app (f ⬝ x ⬝ y) r) = _
    rw [arg1_foldl r (f ⬝ x) y]; rfl

/-- Before step `3 (m + 1)` the first argument of the head is never that of the exit `ex Q`. -/
theorem no_early (P Q : Term) : ∀ (m : Nat) (a : Term) (r : List Term) (k : Nat), k < 3 * (m + 1) →
    ∃ v, _root_.iter k (List.foldl Term.app (hdl P ⬝ dat P (ex Q) m ⬝ a) r) = some v ∧ arg1 v ≠ some ParityReader.A := by
  intro m
  induction m with
  | zero =>
    intro a r k hk
    have h1 : Hd 1 (hdl P ⬝ dat P (ex Q) 0 ⬝ a) (S ⬝ dat P (ex Q) 0 ⬝ (P ⬝ dat P (ex Q) 0) ⬝ a) := .of_runH rfl
    match k, hk with
    | 0, _ => exact ⟨_, rfl, by rw [arg1_foldl]; intro h; cases h⟩
    | 1, _ => exact ⟨_, (h1.apps r).iter.1, by rw [arg1_foldl]; intro h; cases h⟩
    | 2, _ => exact ⟨_, ((call P _ a).apps r).iter.1, by rw [arg1_foldl]; intro h; cases h⟩
    | k + 3, hk => omega
  | succ m ih =>
    intro a r k hk
    have h1 : Hd 1 (hdl P ⬝ dat P (ex Q) (m+1) ⬝ a) (S ⬝ dat P (ex Q) (m+1) ⬝ (P ⬝ dat P (ex Q) (m+1)) ⬝ a) := .of_runH rfl
    match k, hk with
    | 0, _ => exact ⟨_, rfl, by rw [arg1_foldl]; intro h; cases h⟩
    | 1, _ => exact ⟨_, (h1.apps r).iter.1, by rw [arg1_foldl]; intro h; cases h⟩
    | 2, _ => exact ⟨_, ((call P _ a).apps r).iter.1, by rw [arg1_foldl]; intro h; cases h⟩
    | k + 3, hk =>
      have h3 := (((call P (dat P (ex Q) (m + 1)) a).trans
        (dat_succ P (ex Q) a (P ⬝ dat P (ex Q) (m + 1) ⬝ a) m)).apps r).iter.1
      obtain ⟨v, hv, hn⟩ := ih (P ⬝ dat P (ex Q) (m + 1) ⬝ a) ((a ⬝ (P ⬝ dat P (ex Q) (m + 1) ⬝ a)) :: r) k (by omega)
      refine ⟨v, ?_, hn⟩
      rw [show k + 3 = (2 + 1) + k by omega, iter_add, h3, Option.bind_some]
      exact hv

/-- **The loop on the tape leaves once**: its arrival at the exit is the first one, with any top. -/
theorem first_exit (Q : Term) (m : Nat) (a : Term) (r : List Term) (k : Nat) (hk : k < 3 * (m + 1)) (x : Term) (r' : List Term) :
    _root_.iter k (List.foldl Term.app (tp Q ⬝ num Q m ⬝ a) r) ≠ some (List.foldl Term.app (ex Q ⬝ x) r') := by
  intro h
  obtain ⟨v, hv, hn⟩ := no_early (rd (ex Q)) Q m a r k hk
  have : some v = some (List.foldl Term.app (ex Q ⬝ x) r') := hv.symm.trans h
  cases this
  exact hn (by rw [arg1_foldl]; rfl)

/-! ## Purity -/

theorem pure_dat {P e : Term} (hP : PureS P) (he : PureS e) : ∀ m, PureS (dat P e m)
  | 0 => .app .S he
  | m + 1 => .app .S (.app (.app (.app .S .S) hP) (pure_dat hP he m))

theorem pure_ex {Q : Term} (hQ : PureS Q) : PureS (ex Q) := .app pure_β hQ

theorem pure_rd {E : Term} (hE : PureS E) : PureS (rd E) := .app .S (.app pure_β hE)

theorem pure_tp {Q : Term} (hQ : PureS Q) : PureS (tp Q) := .app (.app .S .S) (pure_rd (pure_ex hQ))

theorem pure_tp_num {Q : Term} (hQ : PureS Q) (m : Nat) : PureS (num Q m) := pure_dat (pure_rd (pure_ex hQ)) (pure_ex hQ) m

end TransferLoop
