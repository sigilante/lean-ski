import Ski.ParityReader
open Term HnfS

/-!
# A programmable bit in pure S (UNIV-P4-FEEDBACK §22–23)

Notes: `notes/UNIV-P4-FEEDBACK.md` §22–23, `notes/checks/univ/fb23_switch.py`.

The parity reader `Rdr` of `ParityReader`, on tapes made of three blocks `β β X S Y S` (`β = S A`):
* `keep`:  `X = S (S S) S`, `Y = Q`;
* `flip`:  `X = S (S S)`,   `Y = Q`;
* `clear`: `X = Y = e`;
with `Q = S (S (S (S S) (S S)))`.  A list of blocks is a program for one bit, which starts at `0`.

**Proof.**  After a block the top two entries of the stack are an instance of one of five patterns
(`K0 K1 C0 C1 E0`: last block and bit).  The 15 transitions and the 3 first blocks are evaluated by
the kernel with the pattern variables and the tail free, as in `ParityReader`.

**Main theorems**, for every tail `V` of the reader (any terms, also none).  `switch`: every nonempty
program is read to its end, and the gap of a cell `e` after it is `gap last bit` (`18`/`29` after `keep`, `55`/`12` after `flip`, `49` after `clear`).
`switch_keep`: after `p ++ [keep]` the gap of `e` is `29` if the bit computed by `p` is `1`, and `18`
if it is `0`.  `switch_keep_hr`: the same on real head reduction, for a pure-S tail.  `bit_spec`: the
bit is the parity of the `flip`s after the last `clear`.

**Not covered.**  Programs that go on after the probe: `e` is read at the end only, and nothing is
said about the stack after it (computed, not proved here: after `keep e keep` the next `e` has gap
`49`, so `e` does not preserve the state).  The paths of the head, and probes other than `e` and
`e e`.  Starts other than the reader's own.  Output that depends on the bit, memory beyond one bit,
universality.
-/

namespace ParitySwitch
open S10 ParityReader

/-! ## Programs -/

/-- `β = S A`. -/
def β : Term := S ⬝ A

/-- `Q = S (S (S (S S) (S S)))`. -/
def Q : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))

/-- The three instructions. -/
inductive Op
  | keep
  | flip
  | clear
  deriving DecidableEq

/-- The block of six cells of an instruction. -/
def blk : Op → List Term
  | .keep => [β, β, S ⬝ (S ⬝ S) ⬝ S, S, Q, S]
  | .flip => [β, β, S ⬝ (S ⬝ S), S, Q, S]
  | .clear => [β, β, e, S, e, S]

/-- The tape of a program. -/
def prog : List Op → List Term
  | [] => []
  | o :: p => blk o ++ prog p

/-- What an instruction does to the bit. -/
def act : Op → Bool → Bool
  | .keep, b => b
  | .flip, b => !b
  | .clear, _ => false

/-- The bit after running `p` from `b`. -/
def bitFrom (b : Bool) : List Op → Bool
  | [] => b
  | o :: p => bitFrom (act o b) p

/-- The bit computed by a program; it starts at `0`. -/
def bit (p : List Op) : Bool := bitFrom false p

/-- The last instruction of `o :: p`. -/
def lastOp (o : Op) : List Op → Op
  | [] => o
  | o' :: p => lastOp o' p

theorem pure_β : PureS β := PureS.app PureS.S pure_A
theorem pure_Q : PureS Q := by unfold Q; repeat constructor

theorem pure_blk : ∀ o, ∀ c ∈ blk o, PureS c := by
  intro o c hc
  cases o <;> simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact pure_β
      | exact pure_Q
      | exact pure_e
      | (repeat constructor)

theorem pure_prog : ∀ p, ∀ c ∈ prog p, PureS c
  | [], _, h => by simp [prog] at h
  | o :: p, c, h => by
    rcases List.mem_append.mp h with h | h
    · exact pure_blk o c h
    · exact pure_prog p c h

/-! ## The five patterns

`p₁ … p₄` are the last cells of the tape applied to the frontier: `p₁ = S K`, `p₃ = S (Y p₁)`,
`p₄ = X p₃`. -/

def p1 : Term := S ⬝ K
/-- `p₃` after `keep` and `flip`. -/
def p3 : Term := S ⬝ (Q ⬝ p1)
/-- `p₄` after `flip`. -/
def p4 : Term := S ⬝ (S ⬝ S) ⬝ p3
/-- `p₃` after `clear`. -/
def p3e : Term := S ⬝ (e ⬝ p1)

/-- `w = p₃ (S p₃) (S a)`. -/
def w3 (a : Term) : Term := p3 ⬝ (S ⬝ p3) ⬝ (S ⬝ a)

/-- A pattern is `[f, g f]`. -/
def two (f g : Term) : List Term := [f, g ⬝ f]

/-- After `keep`, bit `0`. -/
def K0 (y z : Term) : List Term :=
  two (p1 ⬝ (S ⬝ y ⬝ w3 y) ⬝ (S ⬝ (p1 ⬝ (S ⬝ y ⬝ w3 y))) ⬝ (z ⬝ (p1 ⬝ (S ⬝ y ⬝ w3 y)))) (S ⬝ y ⬝ w3 y)

/-- After `keep`, bit `1`. -/
def K1 (u : Term) : List Term :=
  two (w3 (S ⬝ S ⬝ u) ⬝ (p1 ⬝ (S ⬝ (S ⬝ S ⬝ u) ⬝ w3 (S ⬝ S ⬝ u)))) (S ⬝ (S ⬝ S ⬝ u) ⬝ w3 (S ⬝ S ⬝ u))

/-- After `flip`, bit `0`. -/
def C0 (u : Term) : List Term :=
  two (p1 ⬝ (p1 ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ u)) ⬝ (p4 ⬝ (S ⬝ (S ⬝ S ⬝ u))))))
    (S ⬝ (S ⬝ (S ⬝ S ⬝ u)) ⬝ (p4 ⬝ (S ⬝ (S ⬝ S ⬝ u))))

/-- After `flip`, bit `1`. -/
def C1 (y : Term) : List Term :=
  two (S ⬝ S ⬝ (p1 ⬝ (S ⬝ (p4 ⬝ (S ⬝ y))))) (S ⬝ (p4 ⬝ (S ⬝ y)))

/-- After `clear`. -/
def E0 (y : Term) : List Term :=
  two (β ⬝ (p1 ⬝ (S ⬝ (p3e ⬝ (S ⬝ y))))) (S ⬝ (p3e ⬝ (S ⬝ y)))

/-! Reading the variables off a stack. -/

def lt : Term → Term
  | app f _ => f
  | _ => S

def rt : Term → Term
  | app _ x => x
  | _ => S

def unK0 (l : List Term) : List Term :=
  K0 (rt (lt (lt (l.getD 1 S)))) (lt (rt (l.getD 0 S))) ++ l.drop 2
def unK1 (l : List Term) : List Term := K1 (rt (rt (lt (lt (l.getD 1 S))))) ++ l.drop 2
def unC0 (l : List Term) : List Term := C0 (rt (rt (rt (lt (lt (l.getD 1 S)))))) ++ l.drop 2
def unC1 (l : List Term) : List Term := C1 (rt (rt (rt (lt (l.getD 1 S))))) ++ l.drop 2
def unE0 (l : List Term) : List Term := E0 (rt (rt (rt (lt (l.getD 1 S))))) ++ l.drop 2

/-- The stack after the block of `o`. -/
def res (o : Op) (st : List Term) : List Term := ((rdW fuel st (blk o)).map (·.2)).getD []

/-! ## The 15 transitions, evaluated -/

set_option maxRecDepth 100000

theorem K0_keep (y z : Term) : rdW fuel (K0 y z) (blk .keep) =
    some ([18, 12, 4, 1, 14, 1], unK0 (res .keep (K0 y z))) := rfl
theorem K0_flip (y z : Term) : rdW fuel (K0 y z) (blk .flip) =
    some ([18, 12, 3, 1, 48, 1], unC1 (res .flip (K0 y z))) := rfl
theorem K0_clear (y z : Term) : rdW fuel (K0 y z) (blk .clear) =
    some ([18, 12, 12, 1, 18, 1], unE0 (res .clear (K0 y z))) := rfl

theorem K1_keep (u : Term) : rdW fuel (K1 u) (blk .keep) =
    some ([38, 8, 4, 1, 10, 1], unK1 (res .keep (K1 u))) := rfl
theorem K1_flip (u : Term) : rdW fuel (K1 u) (blk .flip) =
    some ([38, 8, 3, 1, 36, 1], unC0 (res .flip (K1 u))) := rfl
theorem K1_clear (u : Term) : rdW fuel (K1 u) (blk .clear) =
    some ([38, 8, 8, 1, 29, 1], unE0 (res .clear (K1 u))) := rfl

theorem C0_keep (u : Term) : rdW fuel (C0 u) (blk .keep) =
    some ([24, 12, 4, 1, 14, 1], unK0 (res .keep (C0 u))) := rfl
theorem C0_flip (u : Term) : rdW fuel (C0 u) (blk .flip) =
    some ([24, 12, 3, 1, 48, 1], unC1 (res .flip (C0 u))) := rfl
theorem C0_clear (u : Term) : rdW fuel (C0 u) (blk .clear) =
    some ([24, 12, 12, 1, 18, 1], unE0 (res .clear (C0 u))) := rfl

theorem C1_keep (y : Term) : rdW fuel (C1 y) (blk .keep) =
    some ([21, 8, 4, 1, 10, 1], unK1 (res .keep (C1 y))) := rfl
theorem C1_flip (y : Term) : rdW fuel (C1 y) (blk .flip) =
    some ([21, 8, 3, 1, 36, 1], unC0 (res .flip (C1 y))) := rfl
theorem C1_clear (y : Term) : rdW fuel (C1 y) (blk .clear) =
    some ([21, 8, 8, 1, 29, 1], unE0 (res .clear (C1 y))) := rfl

theorem E0_keep (y : Term) : rdW fuel (E0 y) (blk .keep) =
    some ([33, 11, 4, 1, 13, 1], unK0 (res .keep (E0 y))) := rfl
theorem E0_flip (y : Term) : rdW fuel (E0 y) (blk .flip) =
    some ([33, 11, 3, 1, 47, 1], unC1 (res .flip (E0 y))) := rfl
theorem E0_clear (y : Term) : rdW fuel (E0 y) (blk .clear) =
    some ([33, 11, 11, 1, 18, 1], unE0 (res .clear (E0 y))) := rfl


/-! ## The three first blocks -/

/-- The stack after the block of `o`, from the start with no tail. -/
def res1 (o : Op) : List Term := ((runW fuel [] (blk o)).map (·.2.2)).getD []

theorem first_keep : ∃ ts, runW fuel [] (blk .keep) = some (18, ts, unK0 (res1 .keep)) := ⟨_, rfl⟩
theorem first_flip : ∃ ts, runW fuel [] (blk .flip) = some (18, ts, unC1 (res1 .flip)) := ⟨_, rfl⟩
theorem first_clear : ∃ ts, runW fuel [] (blk .clear) = some (18, ts, unE0 (res1 .clear)) := ⟨_, rfl⟩

/-! ## States and the induction -/

/-- The stack is an instance of the pattern for last block `o` and bit `b`.  After `clear` the bit
is `0`. -/
def St : Op → Bool → List Term → Prop
  | .keep, false, l => ∃ y z J, l = K0 y z ++ J
  | .keep, true, l => ∃ u J, l = K1 u ++ J
  | .flip, false, l => ∃ u J, l = C0 u ++ J
  | .flip, true, l => ∃ y J, l = C1 y ++ J
  | .clear, false, l => ∃ y J, l = E0 y ++ J
  | .clear, true, _ => False

theorem St_K0 (l J : List Term) : St .keep false (unK0 l ++ J) :=
  ⟨_, _, l.drop 2 ++ J, by rw [unK0, List.append_assoc]⟩
theorem St_K1 (l J : List Term) : St .keep true (unK1 l ++ J) :=
  ⟨_, l.drop 2 ++ J, by rw [unK1, List.append_assoc]⟩
theorem St_C0 (l J : List Term) : St .flip false (unC0 l ++ J) :=
  ⟨_, l.drop 2 ++ J, by rw [unC0, List.append_assoc]⟩
theorem St_C1 (l J : List Term) : St .flip true (unC1 l ++ J) :=
  ⟨_, l.drop 2 ++ J, by rw [unC1, List.append_assoc]⟩
theorem St_E0 (l J : List Term) : St .clear false (unE0 l ++ J) :=
  ⟨_, l.drop 2 ++ J, by rw [unE0, List.append_assoc]⟩

/-- An evaluated block, extended to any tail. -/
theorem lift {st w st' : List Term} {ts : List Nat} (h : rdW fuel st w = some (ts, st'))
    (J : List Term) : ReadsW (st ++ J) w ts (st' ++ subAll w J) := (rdW_sound fuel h).append_tail J

/-- **One instruction.**  From the state `(o, b)` the block of `o'` is read and leads to the state
`(o', act o' b)`. -/
theorem trans {o : Op} {b : Bool} {st : List Term} (h : St o b st) (o' : Op) :
    ∃ ts st', ReadsW st (blk o') ts st' ∧ St o' (act o' b) st' := by
  cases o <;> cases b
  · obtain ⟨y, z, J, rfl⟩ := h
    cases o'
    · exact ⟨_, _, lift (K0_keep y z) J, St_K0 _ _⟩
    · exact ⟨_, _, lift (K0_flip y z) J, St_C1 _ _⟩
    · exact ⟨_, _, lift (K0_clear y z) J, St_E0 _ _⟩
  · obtain ⟨u, J, rfl⟩ := h
    cases o'
    · exact ⟨_, _, lift (K1_keep u) J, St_K1 _ _⟩
    · exact ⟨_, _, lift (K1_flip u) J, St_C0 _ _⟩
    · exact ⟨_, _, lift (K1_clear u) J, St_E0 _ _⟩
  · obtain ⟨u, J, rfl⟩ := h
    cases o'
    · exact ⟨_, _, lift (C0_keep u) J, St_K0 _ _⟩
    · exact ⟨_, _, lift (C0_flip u) J, St_C1 _ _⟩
    · exact ⟨_, _, lift (C0_clear u) J, St_E0 _ _⟩
  · obtain ⟨y, J, rfl⟩ := h
    cases o'
    · exact ⟨_, _, lift (C1_keep y) J, St_K1 _ _⟩
    · exact ⟨_, _, lift (C1_flip y) J, St_C0 _ _⟩
    · exact ⟨_, _, lift (C1_clear y) J, St_E0 _ _⟩
  · obtain ⟨y, J, rfl⟩ := h
    cases o'
    · exact ⟨_, _, lift (E0_keep y) J, St_K0 _ _⟩
    · exact ⟨_, _, lift (E0_flip y) J, St_C1 _ _⟩
    · exact ⟨_, _, lift (E0_clear y) J, St_E0 _ _⟩
  · exact h.elim

/-- **Every program, from a state.** -/
theorem trans_prog : ∀ (p : List Op) {o : Op} {b : Bool} {st : List Term}, St o b st →
    ∃ ts st', ReadsW st (prog p) ts st' ∧ St (lastOp o p) (bitFrom b p) st'
  | [], _, _, st, h => ⟨[], st, ReadsW.nil st, h⟩
  | o' :: p, _, _, _, h => by
    obtain ⟨ts, s, hr, hs⟩ := trans h o'
    obtain ⟨ts', s', hr', hs'⟩ := trans_prog p hs
    exact ⟨_, _, hr.append hr', hs'⟩

/-- The first instruction, from the reader's start. -/
theorem first (o : Op) (V : List Term) :
    ∃ ts st, Run V (blk o) 18 ts st ∧ St o (act o false) st := by
  cases o
  · obtain ⟨ts, h⟩ := first_keep
    exact ⟨_, _, (runW_sound h).append_tail V, St_K0 _ _⟩
  · obtain ⟨ts, h⟩ := first_flip
    exact ⟨_, _, (runW_sound h).append_tail V, St_C1 _ _⟩
  · obtain ⟨ts, h⟩ := first_clear
    exact ⟨_, _, (runW_sound h).append_tail V, St_E0 _ _⟩

/-- **Every nonempty program, from the reader's start**: it is read to its end, and the state is
that of its last instruction and its bit. -/
theorem state (o : Op) (p : List Op) (V : List Term) :
    ∃ ts st, Run V (prog (o :: p)) 18 ts st ∧
      St (lastOp o p) (bit (o :: p)) st := by
  obtain ⟨ts, s, hr, hs⟩ := first o V
  obtain ⟨ts', s', hr', hs'⟩ := trans_prog p hs
  exact ⟨_, _, hr.extend hr', hs'⟩

/-! ## The probe `e` -/

/-- The gap of `e` after a program with last instruction `o` and bit `b` (the value at
`clear, true` is junk: that state does not occur). -/
def gap : Op → Bool → Nat
  | .keep, false => 18
  | .keep, true => 29
  | .flip, false => 55
  | .flip, true => 12
  | .clear, _ => 49

/-- The gap of a second `e`. -/
def gap2 : Op → Bool → Nat
  | .flip, false => 11
  | .clear, _ => 11
  | _, _ => 12

theorem probes {o : Op} {b : Bool} {st : List Term} (h : St o b st) :
    (∃ s, ReadsW st [e] [gap o b] s) ∧ (∃ s, ReadsW st [e, e] [gap o b, gap2 o b] s) := by
  cases o <;> cases b
  · obtain ⟨y, z, J, rfl⟩ := h
    exact ⟨probe (st := K0 y z) rfl J, probe (st := K0 y z) rfl J⟩
  · obtain ⟨u, J, rfl⟩ := h
    exact ⟨probe (st := K1 u) rfl J, probe (st := K1 u) rfl J⟩
  · obtain ⟨u, J, rfl⟩ := h
    exact ⟨probe (st := C0 u) rfl J, probe (st := C0 u) rfl J⟩
  · obtain ⟨y, J, rfl⟩ := h
    exact ⟨probe (st := C1 y) rfl J, probe (st := C1 y) rfl J⟩
  · obtain ⟨y, J, rfl⟩ := h
    exact ⟨probe (st := E0 y) rfl J, probe (st := E0 y) rfl J⟩
  · exact h.elim

/-- **The switch.**  For every nonempty program `o :: p` and every tail `V` (any
terms): the reader reads the whole tape of the program, and after *the* run (unique by `Run.det`) a
cell `e` is read with gap `gap last bit`, and a second `e` with gap `gap2 last bit`.  This is a
statement about the marker machine; `switch_hr` and `switch_keep_hr` are about head reduction. -/
theorem switch (o : Op) (p : List Op) (V : List Term) :
    (∃ t₀ ts st, Run V (prog (o :: p)) t₀ ts st) ∧
    ∀ t₀ ts st, Run V (prog (o :: p)) t₀ ts st →
      (∃ s, ReadsW st [e] [gap (lastOp o p) (bit (o :: p))] s) ∧
      (∃ s, ReadsW st [e, e] [gap (lastOp o p) (bit (o :: p)), gap2 (lastOp o p) (bit (o :: p))] s) := by
  obtain ⟨ts, st, h, hs⟩ := state o p V
  refine ⟨⟨_, _, _, h⟩, ?_⟩
  intro t₀ ts' st' h'
  obtain ⟨-, -, rfl⟩ := Run.det h' h
  exact probes hs

/-! ## What the bit is -/

theorem bitFrom_append (p q : List Op) (b : Bool) :
    bitFrom b (p ++ q) = bitFrom (bitFrom b p) q := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih => exact ih (act o b)

/-- Nothing before a `clear` matters. -/
theorem bit_clear (p q : List Op) : bit (p ++ .clear :: q) = bit q := by
  unfold bit
  rw [bitFrom_append]
  rfl

/-- The number of `flip`s. -/
def flips : List Op → Nat
  | [] => 0
  | .flip :: p => flips p + 1
  | _ :: p => flips p

theorem bitFrom_noclear : ∀ (p : List Op) (b : Bool), Op.clear ∉ p →
    bitFrom b p = (b ^^ decide (flips p % 2 = 1))
  | [], b, _ => by cases b <;> rfl
  | .keep :: p, b, h => bitFrom_noclear p b (fun h' => h (List.mem_cons_of_mem _ h'))
  | .clear :: p, _, h => absurd (List.mem_cons_self ..) h
  | .flip :: p, b, h => by
    have ih := bitFrom_noclear p (!b) (fun h' => h (List.mem_cons_of_mem _ h'))
    show bitFrom (!b) p = _
    rw [ih]
    show _ = (b ^^ decide ((flips p + 1) % 2 = 1))
    cases Nat.mod_two_eq_zero_or_one (flips p) with
    | inl h0 =>
      have h1 : (flips p + 1) % 2 = 1 := by omega
      rw [h0, h1]; cases b <;> rfl
    | inr h0 =>
      have h1 : (flips p + 1) % 2 = 0 := by omega
      rw [h0, h1]; cases b <;> rfl

/-- Without `clear`, the bit is the parity of the number of `flip`s.  With `bit_clear` this gives
the bit of every program: the parity of the `flip`s after the last `clear`. -/
theorem bit_noclear (p : List Op) (h : Op.clear ∉ p) : bit p = decide (flips p % 2 = 1) := by
  unfold bit
  rw [bitFrom_noclear p false h]
  cases decide (flips p % 2 = 1) <;> rfl

/-- **The bit of every program**: either there is no `clear` and the bit is the parity of the number
of `flip`s, or it is the parity of the number of `flip`s after the last `clear`. -/
theorem bit_spec : ∀ p : List Op,
    (Op.clear ∉ p ∧ bit p = decide (flips p % 2 = 1)) ∨
    ∃ a q, p = a ++ .clear :: q ∧ Op.clear ∉ q ∧ bit p = decide (flips q % 2 = 1) := by
  have key : ∀ p : List Op, Op.clear ∉ p ∨ ∃ a q, p = a ++ .clear :: q ∧ Op.clear ∉ q := by
    intro p
    induction p with
    | nil => exact Or.inl (by simp)
    | cons o p ih =>
      rcases ih with h | ⟨a, q, rfl, hq⟩
      · cases o with
        | keep => exact Or.inl (by simp [h])
        | flip => exact Or.inl (by simp [h])
        | clear => exact Or.inr ⟨[], p, rfl, h⟩
      · exact Or.inr ⟨o :: a, q, rfl, hq⟩
  intro p
  rcases key p with h | ⟨a, q, rfl, hq⟩
  · exact Or.inl ⟨h, bit_noclear p h⟩
  · exact Or.inr ⟨a, q, rfl, hq, by rw [bit_clear, bit_noclear q hq]⟩

theorem lastOp_snoc : ∀ (p : List Op) (o o' : Op), lastOp o (p ++ [o']) = o'
  | [], _, _ => rfl
  | a :: p, _, o' => lastOp_snoc p a o'

theorem bit_keep (p : List Op) : bit (p ++ [.keep]) = bit p := by
  unfold bit
  rw [bitFrom_append]
  rfl

/-- **The bit is read out.**  For every program `p`, after `p` and one `keep` the gap of `e` is `29`
if the bit of `p` is `1`, and `18` if it is `0`. -/
theorem switch_keep (p : List Op) (V : List Term) :
    ∃ t₀ ts st, Run V (prog (p ++ [.keep])) t₀ ts st ∧
      ∃ s, ReadsW st [e] [if bit p then 29 else 18] s := by
  obtain ⟨o, q, hq⟩ : ∃ o q, p ++ [Op.keep] = o :: q := by
    cases p with
    | nil => exact ⟨_, _, rfl⟩
    | cons a p => exact ⟨a, p ++ [.keep], rfl⟩
  have hl : lastOp o q = .keep := by
    cases p with
    | nil => cases hq; rfl
    | cons a p => cases hq; exact lastOp_snoc p _ .keep
  obtain ⟨ts, st, h, hs⟩ := state o q V
  rw [← hq, bit_keep, hl] at hs
  rw [← hq] at h
  refine ⟨_, _, _, h, ?_⟩
  have := (probes hs).1
  cases hb : bit p <;> rw [hb] at this <;> exact this

/-! ## On head reduction -/

/-- **The switch, on head reduction.**  For a pure-S tail and a nonempty program, let `N` be the step
at which the combinator `K`, put at the end of the tape of the program, first reaches the head of
`Rdr (tape K) V₁ ⋯` (`Ski.Fuel.step?`).  With one more cell `e` before `K`, the first arrival is at
`N + gap last bit`. -/
theorem switch_hr (o : Op) (p : List Op) (V : List Term)
    (hV : ∀ v ∈ V, PureS v) :
    ∃ N, FirstK (hr V (prog (o :: p))) N ∧
      FirstK (hr V (prog (o :: p) ++ [e]))
        (N + gap (lastOp o p) (bit (o :: p))) := by
  obtain ⟨ts, st, h, hs⟩ := state o p V
  obtain ⟨s, hp⟩ := (probes hs).1
  have hw : ∀ c ∈ prog (o :: p) ++ [e], PureS c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact pure_prog _ c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h ▸ pure_e
  refine ⟨_, h.firstK hV (pure_prog _), ?_⟩
  exact ((h.extend hp).firstK hV hw).cast (by simp [List.sum_append]; omega)

/-- **The bit is read out, on head reduction**: after `p` and one `keep`, the cell `e` delays the
first arrival of `K` by `29` steps if the bit of `p` is `1`, and by `18` if it is `0`. -/
theorem switch_keep_hr (p : List Op) (V : List Term)
    (hV : ∀ v ∈ V, PureS v) :
    ∃ N, FirstK (hr V (prog (p ++ [.keep]))) N ∧
      FirstK (hr V (prog (p ++ [.keep]) ++ [e]))
        (N + if bit p then 29 else 18) := by
  obtain ⟨t₀, ts, st, h, s, hp⟩ := switch_keep p V
  have hw : ∀ c ∈ prog (p ++ [.keep]) ++ [e], PureS c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact pure_prog _ c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h ▸ pure_e
  refine ⟨_, h.firstK hV (pure_prog _), ?_⟩
  exact ((h.extend hp).firstK hV hw).cast (by simp [List.sum_append]; omega)

end ParitySwitch
