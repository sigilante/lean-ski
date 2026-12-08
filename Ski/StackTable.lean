import Ski.StackStop
open Term HnfS

/-!
# For every stack table with two symbols, a program in the base that runs it (UNIV-P4-FEEDBACK §145, §147)

Notes: `notes/UNIV-P4-FEEDBACK.md` §143–§145, §147; `notes/checks/univ/fb187_pda.py`, `fb188_mu.py`.

**Setting.**  Stacks are those of `TruePop`: letters `lam c N` on a base `ba e C`, under the wrappers that rounds leave; `St b cs N` says that `N` is a stack with the codes `cs`, the top one first.  The visitor `Rr` starts a stack so that its top code is called.

**What this is.**  A *table* is two words `t0`, `t1` over two symbols.  The abstract machine takes the top symbol `i` off and puts the word `t_i` on, the last symbol of the word on top; it halts when the stack is empty (`Go`, `Halts`).
For every table there is a program `pg t0 t1 E`, with the table written into it, such that a stack on a base with this program follows the abstract machine, step by step, for every start stack, and calls `E` when the stack is empty.

* **Two symbols, two packets** (`start1`, `bottom1`, `to_base`).  The symbol `0` is the code `d0` of `TruePop`; it calls the program on the packet `pk2 N u`.  The symbol `1` is the code `d1 = S FB`, `42` leaves; it calls the program on another packet, `wp N u`.  Both hold the rest `N` of the stack.  Neither code contains the program or the table.
* **The program** (`tb`, `tb_size`, `on_empty`, `on_one`, `ask`, `reply`, `from_base`).  `tb A0 A1 E` has `35` leaves besides its three parts.  On `wp N u` it calls `A1`, in `69` steps; on `pk2 N u` it calls `A0`, after the stack has been run once; on the term `S S v` that the empty stack gives it calls `E`, in `5`.  **In both cases `A_i` gets a stack with the same codes as `N`**, so it can put letters on it and start it.
* **One step** (`step_at`, `step`, `step_empty`).  `Rr` on a stack with the top symbol `i` comes to `A_i` on a stack with the other symbols.  `step_at` has the exact steps in terms of the counts of `Stk`.
* **Every table** (`simulates`, `halts`, `table_hits`, `table_stops`, `table_endless`).  `A_i` puts `t_i` on, `10` steps a symbol, and starts the stack again (`pr`).  `Mach t0 t1 E ws` is the start on the literal stack `ws`.
  **With `K` as exit, an inert mark whose rule is not used, `K` comes to the head iff the abstract machine halts; the run stops iff it halts; otherwise it is endless.**  No pure S term is shown to stop.  `mach_SK`, `mach_oneK`: over `S` with one `K`; `mach_pure`: pure S if the exit is; `mach_size`: the size.
* **The program is written once** (`calls`, `halts_calls`, `er_mach`).  With a label in the place of the program in the base, the only place where the start has it, each step of the table calls the label exactly once, and the empty stack once more.  If the abstract machine halts after `k` steps, there are `k + 1` calls before the exit and no others.
  The count is for a labelled run with the atom `I` as exit; `TableStrength.mach_run` and `mach_calls` carry it over to the machine with any exit, `K` included.
  As in `SameCopy` this speaks of descendants of one written occurrence.  The codes `d0`, `d1` are written in each letter of the start, and once for each symbol of the table in the program.

**A letter that calls the reader's own `b`** (`mu_push`, `mu_write`, `mu_read`, `nu_mu`, `mu_top`, `hm_nn`, `hm_ly`, `hm_bt`, `hm_bt1`).  `mu y` has no code.  A visitor `S S b` on it comes to `b n h`, with `h = hm y n b` a holder of `y`: visitors `S S c`, layers and the bottoms `bt2` and `bt1` are handed on to `y`, in the same numbers of steps as by the wrapper `hq`.
So a program can read the stack and say itself what comes next.  No table here uses it, and `mu` is not a letter of `Stk`.

**What is new.**  In `OneStack` each symbol is its own program and a symbol never writes itself; here the symbols are two fixed codes, and the program in the base writes them, so symbols recur.  `EvenOdd`, `ReadReturn` and `Launch` take one decision by a symbol or a number (`Launch.decides`: one branch gets no stack that can be pushed on).  `TruePop` and `StackStop` go on after a pop, but with one symbol.
`BranchReturn` and `TwoSides` take a decision in every round, but their number never changes, so no round depends on an earlier choice; `Divide` decides again and again on data that are given and used up.  **Here a choice changes the stack, and the changed stack decides later rounds.**

**What this is not.**  The machine has ONE state, TWO symbols and one stack, and no input.  **Its stopping sets are nearly trivial** (`TableStrength`): a table halts on a stack iff it halts on each symbol alone, so there are four halting sets in all, halting is decidable, and no table tells even from odd on a number in unary.  The value of the machine is the round that can be used again, with a choice that lasts, not what it decides.
More symbols or states would need more packets that the program can tell apart; none is given, and no encoding into these tables gives states, since only which symbols occur matters.
After the empty stack `E` gets a term `S S v` and no stack; a program in the place of `A0` or `A1` is an exit that does get one (`TableStrength.two_exits`).  There is no second store.  Nothing here is about the Collatz map, and nothing is claimed about universality.  The wrappers stay on the stack, so steps get slower.
-/

namespace StackTable
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop
open HeadTypes (Hits)

/-! ## The second symbol and its packet -/

def B1 : Term := U S (U T3 (U S (S ⬝ U S (U (S ⬝ S) (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)))))
/-- Starts a stack on the bottom `bt1`. -/
def FB : Term := U S (U (S ⬝ S) (S ⬝ g ⬝ (S ⬝ (S ⬝ B1))))
/-- The code of the symbol `1`. -/
def d1 : Term := S ⬝ FB
def bt1 (y : Term) : Term := S ⬝ (S ⬝ B1) ⬝ (S ⬝ S ⬝ (S ⬝ y))
def kz (N u : Term) : Term := T3 ⬝ (S ⬝ hq N u)
/-- The packet of `d1`. -/
def wp (N u : Term) : Term := J (S ⬝ (kz N u ⬝ (S ⬝ kz N u)))
theorem d1_pure : PureS d1 ∧ TransferLoop.sz d1 = 42 := ⟨by repeat constructor, rfl⟩
theorem start1 (y : Term) (r : List Term) : ∃ r', Hd 15 (on (FB ⬝ y) r) (on (y ⬝ bt1 y) r') := by
  have h : ∃ l, Hd 15 (FB ⬝ y) (on (y ⬝ bt1 y) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The second packet** goes to the program of the base. -/
theorem bottom1 (y C G : Term) (r : List Term) : ∃ r', Hd 52 (on (bt1 y ⬝ nn (J C ⬝ G)) r) (on (C ⬝ wp y (J C ⬝ G)) r') := by
  have h : ∃ l, Hd 52 (bt1 y ⬝ nn (J C ⬝ G)) (on (C ⬝ wp y (J C ⬝ G)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem hq_bt1 (y : Term) : Kd 46 (bt1 y) := fun N u r => by
  have h : ∃ l, Hd 46 (hq N u ⬝ bt1 y) (on (N ⬝ bt1 y) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## The program: three exits -/

/-- Gets the stack out of the packet `wp` and calls `X` on it. -/
def act (X : Term) : Term := U T3 (S ⬝ U (S ⬝ S) (U S (U (S ⬝ X) (S ⬝ g))))
def de (A0 A1 : Term) : Term := S ⬝ (T3 ⬝ act A1) ⬝ J (S ⬝ A0)
/-- The program in the base: `A0` and `A1` for the two symbols, `E` for the empty stack. -/
def tb (A0 A1 E : Term) : Term := J (de A0 A1) ⬝ E
theorem tb_size (A0 A1 E : Term) : TransferLoop.sz (tb A0 A1 E) = 35 + TransferLoop.sz A0 + TransferLoop.sz A1 + TransferLoop.sz E := by
  simp only [tb, de, act, J, U, T3, g, TransferLoop.sz]; omega
/-- The empty stack. -/
theorem on_empty (A0 A1 E v : Term) (r : List Term) : ∃ r', Hd 5 (on (tb A0 A1 E ⬝ nn v) r) (on (E ⬝ nn v) r') := by
  have h : ∃ l, Hd 5 (tb A0 A1 E ⬝ nn v) (on (E ⬝ nn v) l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The packet of `d1`: `A1` gets the stack under two wrappers; the stack is not run. -/
theorem on_one (A0 A1 E N u : Term) (r : List Term) : ∃ x r', Hd 69 (on (tb A0 A1 E ⬝ wp N u) r) (on (A1 ⬝ (S ⬝ hq N u ⬝ x)) r') := by
  have h : ∃ x l, Hd 69 (tb A0 A1 E ⬝ wp N u) (on (A1 ⬝ (S ⬝ hq N u ⬝ x)) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun x h => h.elim fun _ h => ⟨x, _, over h r⟩
/-- The visitor with which the program asks the stack in the packet of `d0`. -/
def qu (A0 P : Term) : Term := J (S ⬝ A0) ⬝ P
/-- The packet of `d0`: the stack is run once, on `qu`. -/
theorem ask (A0 A1 E N u : Term) (r : List Term) : ∃ r', Hd 22 (on (tb A0 A1 E ⬝ pk2 N u) r) (on (N ⬝ qu A0 (pk2 N u)) r') := by
  have h : ∃ l, Hd 22 (tb A0 A1 E ⬝ pk2 N u) (on (N ⬝ qu A0 (pk2 N u)) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem hq_qu (A0 M u' : Term) : Kd 8 (qu A0 (pk2 M u')) := fun N u r => by
  have h : ∃ l, Hd 8 (hq N u ⬝ qu A0 (pk2 M u')) (on (N ⬝ qu A0 (pk2 M u')) l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- What the base answers: `A0` gets the stack under two wrappers. -/
theorem reply (A0 N u v : Term) (r : List Term) : ∃ r', Hd 11 (on (qu A0 (pk2 N u) ⬝ nn v) r) (on (A0 ⬝ (S ⬝ hq N u ⬝ nn v)) r') := by
  have h : ∃ l, Hd 11 (qu A0 (pk2 N u) ⬝ nn v) (on (A0 ⬝ (S ⬝ hq N u ⬝ nn v)) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## One step, in two halves

The base may hold any program `C` in the first half, and in the second; `C` is called between them. -/

/-- The code of a symbol. -/
def cd (i : Bool) : Term := if i then d1 else d0
/-- The packet of a symbol. -/
def pkt (i : Bool) (N u : Term) : Term := if i then wp N u else pk2 N u
/-- The stack on a visitor, down to the base and back to the visitor. -/
theorem round_trip {e C N V : Term} {cs : List Term} {w f a o κ : Nat} (h : Stk (ba e C) cs w f a o N) (hV : Kd κ V) (r : List Term) : ∃ G x r',
    Hd (10 + w + f + κ * a + o) (on (N ⬝ V) r) (on (V ⬝ nn (J C ⬝ G)) (x :: r')) := by
  obtain ⟨G, r₁, hG, h1⟩ := h.visit hV r
  obtain ⟨r₂, h2⟩ := base_rule e C G r₁
  obtain ⟨x, r₃, h3⟩ := hG (J C ⬝ G) _ r₂
  exact ⟨G, x, r₃, ((h1.trans h2).trans h3).cast (by omega)⟩
/-- **The top symbol reports to the base**: the program there is called on its packet, which holds a stack `N` with the other codes. -/
theorem to_base {e C h : Term} {cs : List Term} {w f a o : Nat} (i : Bool) (hs : Stk (ba e C) (cd i :: cs) w f a o h) : ∃ w' f' a' o',
    w = w' + 9 * a' + o' + 37 ∧ f = f' + 6 ∧ ∀ r, ∃ N u r', Stk (ba e C) cs w' f' a' (o' + 1) N ∧
      Hd ((if i then 103 + 46 * a' else 74 + 13 * a') + (w + f + 7 * a + o) + (w' + f' + o')) (on (Rr ⬝ h) r) (on (C ⬝ pkt i N u) r') := by
  obtain ⟨N, w', f', a', o', hN, e1, e2, ht⟩ := hs.top rfl
  refine ⟨w', f', a', o', e1, e2, fun r => ?_⟩
  obtain ⟨x, h0⟩ := rr_rule h
  obtain ⟨v, r₁, h1⟩ := ht h (x :: r)
  have h01 := (h0.apps r).trans h1
  cases i with
  | false =>
    obtain ⟨u, r₂, h3, h2⟩ := pop_run hN (nn v) r₁
    exact ⟨_, u, r₂, h3, (h01.trans h2).cast (by simp only [Bool.false_eq_true, if_false]; omega)⟩
  | true =>
    have h2 : Hd 1 (d1 ⬝ nn v ⬝ (S ⬝ N ⬝ nn v)) (FB ⬝ (S ⬝ N ⬝ nn v) ⬝ (nn v ⬝ (S ⬝ N ⬝ nn v))) := .of_runH rfl
    obtain ⟨r₂, h3⟩ := start1 (S ⬝ N ⬝ nn v) ((nn v ⬝ (S ⬝ N ⬝ nn v)) :: r₁)
    obtain ⟨G, q, r₃, h4⟩ := round_trip (hN.rest (nn v)) (hq_bt1 _) r₂
    obtain ⟨r₄, h5⟩ := bottom1 (S ⬝ N ⬝ nn v) C G (q :: r₃)
    exact ⟨_, _, r₄, hN.rest _, ((((h01.trans (h2.apps r₁)).trans h3).trans h4).trans h5).cast (by simp only [if_true]; omega)⟩
/-- **The program answers**: on the packet of the symbol `i` it calls `A_i` on a stack with the codes of `N`. -/
theorem from_base {e C N : Term} {cs : List Term} {w f a o : Nat} (A0 A1 E : Term) (i : Bool) (hN : Stk (ba e C) cs w f a o N) (u : Term) (r : List Term) : ∃ h' r',
    Stk (ba e C) cs w f (a + 1) (o + 1) h' ∧
    Hd (if i then 69 else 43 + w + f + 8 * a + o) (on (tb A0 A1 E ⬝ pkt i N u) r) (on ((if i then A1 else A0) ⬝ h') r') := by
  cases i with
  | false =>
    obtain ⟨r₁, h1⟩ := ask A0 A1 E N u r
    obtain ⟨G, q, r₂, h2⟩ := round_trip hN (hq_qu A0 N u) r₁
    obtain ⟨r', h3⟩ := reply A0 N u (J C ⬝ G) (q :: r₂)
    exact ⟨_, r', (hN.pack u).rest _, ((h1.trans h2).trans h3).cast (by simp only [Bool.false_eq_true, if_false]; omega)⟩
  | true =>
    obtain ⟨x, r', h1⟩ := on_one A0 A1 E N u r
    exact ⟨_, r', (hN.pack u).rest x, h1⟩
/-- The empty stack reports to the base with a term `S S v`. -/
theorem to_base_empty {e C h : Term} {w f a o : Nat} (hs : Stk (ba e C) [] w f a o h) (r : List Term) : ∃ v r',
    Hd (17 + 7 * a + o) (on (Rr ⬝ h) r) (on (C ⬝ nn v) r') := by
  obtain ⟨x, h0⟩ := rr_rule h
  obtain ⟨_, _, h1⟩ := hs.bare rfl
  obtain ⟨r₁, h2⟩ := h1 h (x :: r)
  obtain ⟨r₂, h3⟩ := base_rule e C (nn h) r₁
  obtain ⟨r₃, h4⟩ := empty_rule h (J C ⬝ nn h) C _ r₂
  exact ⟨_, r₃, ((((h0.apps r).trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **One step with its exact steps.** -/
theorem step_at {e A0 A1 E h : Term} {cs : List Term} {w f a o : Nat} (i : Bool) (hs : Stk (ba e (tb A0 A1 E)) (cd i :: cs) w f a o h) : ∃ w' f' a' o',
    w = w' + 9 * a' + o' + 37 ∧ f = f' + 6 ∧ ∀ r, ∃ h' r', Stk (ba e (tb A0 A1 E)) cs w' f' (a' + 1) (o' + 2) h' ∧
      Hd ((if i then 172 + (w' + f') + 46 * a' + o' else 118 + 2 * (w' + f') + 21 * a' + 2 * o') + (w + f + 7 * a + o)) (on (Rr ⬝ h) r) (on ((if i then A1 else A0) ⬝ h') r') := by
  obtain ⟨w', f', a', o', e1, e2, h1⟩ := to_base i hs
  refine ⟨w', f', a', o', e1, e2, fun r => ?_⟩
  obtain ⟨N, u, r₁, hN, h2⟩ := h1 r
  obtain ⟨h', r', hs', h3⟩ := from_base A0 A1 E i hN u r₁
  refine ⟨h', r', hs', (h2.trans h3).cast ?_⟩
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

/-- A stack with the codes `cs`, whatever its wrappers. -/
def St (b : Term) (cs : List Term) (N : Term) : Prop := ∃ w f a o, Stk b cs w f a o N
theorem St.push {b N : Term} {cs : List Term} (h : St b cs N) (c : Term) : St b (c :: cs) (lam c N) := let ⟨_, _, _, _, h⟩ := h; ⟨_, _, _, _, h.push c⟩
/-- **One step**: the top symbol `i` is taken off, and `A_i` gets a stack with the others. -/
theorem step (e A0 A1 E : Term) {h : Term} {cs : List Term} (i : Bool) (hh : St (ba e (tb A0 A1 E)) (cd i :: cs) h) (r : List Term) :
    ∃ m h' r', 0 < m ∧ St (ba e (tb A0 A1 E)) cs h' ∧ Hd m (on (Rr ⬝ h) r) (on ((if i then A1 else A0) ⬝ h') r') := by
  obtain ⟨w, f, a, o, hs⟩ := hh
  obtain ⟨_, _, _, _, _, _, h1⟩ := step_at i hs
  obtain ⟨h', r', h2, h3⟩ := h1 r
  exact ⟨_, h', r', by omega, ⟨_, _, _, _, h2⟩, h3⟩
/-- On the empty stack `E` is called. -/
theorem step_empty (e A0 A1 E : Term) {h : Term} (hh : St (ba e (tb A0 A1 E)) [] h) (r : List Term) : ∃ m v r', Hd m (on (Rr ⬝ h) r) (on (E ⬝ nn v) r') := by
  obtain ⟨w, f, a, o, hs⟩ := hh
  obtain ⟨v, r₁, h1⟩ := to_base_empty hs r
  obtain ⟨r', h2⟩ := on_empty A0 A1 E v r₁
  exact ⟨_, v, r', h1.trans h2⟩

/-! ## The abstract machine -/

/-- The word on the stack, its last symbol on top. -/
def put : List Bool → List Bool → List Bool
  | [], cs => cs
  | i :: is, cs => put is (i :: cs)
theorem put_eq : ∀ is cs, put is cs = is.reverse ++ cs
  | [], _ => rfl
  | i :: is, cs => by rw [put, put_eq is (i :: cs), List.reverse_cons, List.append_assoc]; rfl
/-- `k` steps: take the top symbol off, put its word on. -/
inductive Go (t0 t1 : List Bool) : Nat → List Bool → List Bool → Prop
  | zero (cs) : Go t0 t1 0 cs cs
  | succ {k i cs ds} : Go t0 t1 k (put (if i then t1 else t0) cs) ds → Go t0 t1 (k + 1) (i :: cs) ds
/-- The stack gets empty. -/
def Halts (t0 t1 cs : List Bool) : Prop := ∃ k, Go t0 t1 k cs []
/-- It runs on or halts. -/
theorem goes (t0 t1 : List Bool) : ∀ k cs, (∃ ds, Go t0 t1 k cs ds) ∨ Halts t0 t1 cs
  | 0, cs => .inl ⟨cs, .zero cs⟩
  | _ + 1, [] => .inr ⟨0, .zero []⟩
  | k + 1, i :: cs => (goes t0 t1 k (put (if i then t1 else t0) cs)).imp (fun ⟨ds, h⟩ => ⟨ds, .succ h⟩) fun ⟨j, h⟩ => ⟨j + 1, .succ h⟩
theorem Go.det {t0 t1 : List Bool} {k cs ds} (h : Go t0 t1 k cs ds) : ∀ {ds'}, Go t0 t1 k cs ds' → ds = ds' := by
  induction h with
  | zero => intro _ h'; cases h'; rfl
  | succ _ ih => intro _ h'; cases h' with | succ h' => exact ih h'

/-! ## The program of a table -/

/-- Puts a word on a stack and starts it. -/
def pr : List Bool → Term
  | [] => Rr
  | i :: is => U S (pw (cd i) (pr is))
theorem pr_run {b : Term} : ∀ (is cs : List Bool) (h : Term) (r : List Term), St b (cs.map cd) h → ∃ h' r', St b ((put is cs).map cd) h' ∧
    Hd (10 * is.length) (on (pr is ⬝ h) r) (on (Rr ⬝ h') r')
  | [], _, h, r, q0 => ⟨h, r, q0, .refl _⟩
  | i :: is, cs, h, r, q0 =>
    let ⟨r₁, h1⟩ := push_any (cd i) (pr is) h r
    let ⟨h', r', q', h2⟩ := pr_run is (i :: cs) (lam (cd i) h) r₁ (q0.push (cd i))
    ⟨h', r', q', (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩
/-- The program of the table `t0`, `t1` with the exit `E`. -/
def pg (t0 t1 : List Bool) (E : Term) : Term := tb (pr t0) (pr t1) E

/-- **The run follows the table**, on every stack, for every number of steps. -/
theorem simulates (e E : Term) (t0 t1 : List Bool) {k : Nat} {cs ds : List Bool} (g : Go t0 t1 k cs ds) : ∀ (h : Term) (r : List Term), St (ba e (pg t0 t1 E)) (cs.map cd) h →
    ∃ m h' r', k ≤ m ∧ St (ba e (pg t0 t1 E)) (ds.map cd) h' ∧ Hd m (on (Rr ⬝ h) r) (on (Rr ⬝ h') r') := by
  induction g with
  | zero cs => exact fun h r hh => ⟨0, h, r, Nat.le_refl _, hh, .refl _⟩
  | @succ k i cs ds _ ih =>
    intro h r hh
    obtain ⟨m, h1, r1, hm, hs, g1⟩ := step e (pr t0) (pr t1) E i hh r
    obtain ⟨h2, r2, hs2, g2⟩ := pr_run (if i then t1 else t0) cs h1 r1 hs
    obtain ⟨m3, h3, r3, hm3, hs3, g3⟩ := ih h2 r2 hs2
    have g1' : Hd m (on (Rr ⬝ h) r) (on (pr (if i then t1 else t0) ⬝ h1) r1) := by cases i <;> exact g1
    exact ⟨_, h3, r3, by omega, hs3, (g1'.trans g2).trans g3⟩
/-- **When the stack gets empty, `E` is called.** -/
theorem halts (e E : Term) (t0 t1 : List Bool) {cs : List Bool} (g : Halts t0 t1 cs) (h : Term) (r : List Term) (hh : St (ba e (pg t0 t1 E)) (cs.map cd) h) :
    ∃ m v r', Hd m (on (Rr ⬝ h) r) (on (E ⬝ nn v) r') := by
  obtain ⟨_, g⟩ := g
  obtain ⟨_, h', r₁, _, hs, h1⟩ := simulates e E t0 t1 g h r hh
  obtain ⟨_, v, r', h2⟩ := step_empty e _ _ E hs r₁
  exact ⟨_, v, r', h1.trans h2⟩

/-! ## Closed starts -/

/-- The start of the table `t0`, `t1` on the stack `ws`, the top symbol first, with the exit `E`. -/
def Mach (t0 t1 : List Bool) (E : Term) (ws : List Bool) : Term := Rr ⬝ st (ba S (pg t0 t1 E)) (ws.map cd)
theorem St.lit (b : Term) (cs : List Term) : St b cs (st b cs) := ⟨_, _, _, _, stk_st b cs⟩
theorem mach_exits (t0 t1 : List Bool) (E : Term) (ws : List Bool) (h : Halts t0 t1 ws) : ∃ m v r, Hd m (Mach t0 t1 E ws) (on (E ⬝ nn v) r) :=
  halts S E t0 t1 h _ [] (.lit _ _)
/-- As long as the table runs, the run does. -/
theorem mach_runs (t0 t1 : List Bool) (E : Term) (ws : List Bool) (k : Nat) : (∃ m v, k ≤ m ∧ Hd m (Mach t0 t1 E ws) v) ∨ Halts t0 t1 ws :=
  (goes t0 t1 k ws).imp (fun ⟨_, g⟩ => let ⟨m, _, _, hm, _, h⟩ := simulates S E t0 t1 g _ [] (.lit _ _); ⟨m, _, hm, h⟩) id
/-- **The run stops iff the table halts**, with `K` as exit. -/
theorem table_stops (t0 t1 ws : List Bool) : Race.Stops (Mach t0 t1 K ws) ↔ Halts t0 t1 ws := by
  constructor
  · rintro ⟨N, v, hv, hk⟩
    rcases mach_runs t0 t1 K ws (N + 2) with ⟨m, w, hm, h⟩ | h
    · obtain ⟨u, hu, hs⟩ := h.iter.2 N (by omega)
      obtain ⟨u', hu', _⟩ := h.iter.2 (N + 1) (by omega)
      rw [hv.iter.1] at hu
      cases hu
      rcases hk with hk | hk
      · rw [hdK_of_hdS hs] at hk; cases hk
      · rw [Race.iter_none hv hk] at hu'; cases hu'
    · exact h
  · intro h
    obtain ⟨m, v, r, h1⟩ := mach_exits t0 t1 K ws h
    exact ⟨m, _, h1, .inl (ReturnBase.hdK_eq r _)⟩
/-- **The exit is called iff the table halts.** -/
theorem table_hits (t0 t1 ws : List Bool) : Hits (Mach t0 t1 K ws) ↔ Halts t0 t1 ws :=
  ⟨fun h => (table_stops t0 t1 ws).1 h.stops, fun h => let ⟨m, _, r, h1⟩ := mach_exits t0 t1 K ws h; ⟨m, _, h1, ReturnBase.hdK_eq r _⟩⟩
/-- If the table never halts, the run is endless, for any exit. -/
theorem table_endless (t0 t1 ws : List Bool) (E : Term) (h : ¬ Halts t0 t1 ws) : Race.Endless (Mach t0 t1 E ws) := fun j =>
  match mach_runs t0 t1 E ws (j + 1) with
  | .inl ⟨_, _, hm, h1⟩ => h1.iter.2 j (by omega)
  | .inr h' => absurd h' h

theorem cd_pure (i : Bool) : PureS (cd i) := by cases i <;> repeat constructor
theorem pr_pure : ∀ is, PureS (pr is)
  | [] => by repeat constructor
  | i :: is => by
    have h := pr_pure is
    have hc := cd_pure i
    show PureS (U S (pw (cd i) (pr is)))
    repeat first | exact h | exact hc | constructor
theorem pg_pure (t0 t1 : List Bool) {E : Term} (hE : PureS E) : PureS (pg t0 t1 E) := by
  have h0 := pr_pure t0
  have h1 := pr_pure t1
  show PureS (tb (pr t0) (pr t1) E)
  repeat first | exact h0 | exact h1 | exact hE | constructor
theorem st_pure {b : Term} (hb : PureS b) : ∀ ws : List Bool, PureS (st b (ws.map cd))
  | [] => hb
  | i :: ws => by
    have h := st_pure hb ws
    have hc := cd_pure i
    show PureS (lam (cd i) (st b (ws.map cd)))
    repeat first | exact h | exact hc | constructor
/-- **Pure S apart from the exit.** -/
theorem mach_pure (t0 t1 ws : List Bool) {E : Term} (hE : PureS E) : PureS (Mach t0 t1 E ws) := by
  have h := pg_pure t0 t1 hE
  have h' : PureS (st (ba S (pg t0 t1 E)) (ws.map cd)) := st_pure (by repeat first | exact h | constructor) ws
  unfold Mach
  repeat first | exact h' | constructor
theorem sk_of_pure {t : Term} (h : PureS t) : Race.SK t := by
  induction h with
  | S => constructor
  | app _ _ ih1 ih2 => exact .app ih1 ih2
theorem mach_SK (t0 t1 ws : List Bool) : Race.SK (Mach t0 t1 K ws) := by
  have h0 := sk_of_pure (pr_pure t0)
  have h1 := sk_of_pure (pr_pure t1)
  have hb : Race.SK (ba S (pg t0 t1 K)) := by unfold pg; repeat first | exact h0 | exact h1 | constructor
  have h : ∀ ws : List Bool, Race.SK (st (ba S (pg t0 t1 K)) (ws.map cd)) := fun ws => by
    induction ws with
    | nil => exact hb
    | cons i ws ih =>
      have hc := sk_of_pure (cd_pure i)
      show Race.SK (lam (cd i) (st (ba S (pg t0 t1 K)) (ws.map cd)))
      repeat first | exact ih | exact hc | constructor
  have h' := h ws
  unfold Mach
  repeat first | exact h' | constructor

theorem nK_pure {t : Term} (h : PureS t) : Race.nK t = 0 := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => show Race.nK _ + Race.nK _ = 0; rw [ih1, ih2]
/-- One `K`, the exit. -/
theorem mach_oneK (t0 t1 ws : List Bool) : Race.nK (Mach t0 t1 K ws) = 1 := by
  have hb : Race.nK (ba S (pg t0 t1 K)) = 1 := by
    simp only [pg, tb, de, act, ba, U, J, T3, g, Race.nK, nK_pure (pr_pure t0), nK_pure (pr_pure t1)]
  have h : ∀ ws : List Bool, Race.nK (st (ba S (pg t0 t1 K)) (ws.map cd)) = 1 := fun ws => by
    induction ws with
    | nil => exact hb
    | cons i ws ih =>
      show Race.nK (lam (cd i) (st (ba S (pg t0 t1 K)) (ws.map cd))) = 1
      simp only [TruePop.lam, TruePop.ph, J, T3, F1, U, Race.nK, nK_pure (cd_pure i), ih]
  show 0 + Race.nK (st (ba S (pg t0 t1 K)) (ws.map cd)) = 1
  rw [h]

/-- The leaves of a word whose symbol `0` costs `c + 21` and whose symbol `1` costs `c + 42`. -/
def wt (c : Nat) : List Bool → Nat
  | [] => 0
  | i :: is => c + (if i then 42 else 21) + wt c is
theorem cd_size (i : Bool) : TransferLoop.sz (cd i) = if i then 42 else 21 := by cases i <;> rfl
theorem pr_size : ∀ is, TransferLoop.sz (pr is) = 6 + wt 38 is
  | [] => rfl
  | i :: is => by
    have h : TransferLoop.sz (pr (i :: is)) = 38 + TransferLoop.sz (cd i) + TransferLoop.sz (pr is) := by
      simp only [pr, pw, U, T3, F1, TransferLoop.sz]; omega
    rw [h, cd_size, pr_size is, wt]; omega
/-- **The size of a start.** -/
theorem mach_size (t0 t1 ws : List Bool) (E : Term) : TransferLoop.sz (Mach t0 t1 E ws) = 64 + TransferLoop.sz E + wt 38 t0 + wt 38 t1 + wt 28 ws := by
  have h : ∀ (b : Term) (ws : List Bool), TransferLoop.sz (st b (ws.map cd)) = TransferLoop.sz b + wt 28 ws := fun b ws => by
    induction ws with
    | nil => rfl
    | cons i ws ih => show TransferLoop.sz (lam (cd i) (st b (ws.map cd))) = _; rw [lam_size, cd_size, ih, wt]; omega
  have hb : TransferLoop.sz (ba S (pg t0 t1 E)) = 11 + TransferLoop.sz (pg t0 t1 E) := by
    simp only [ba, U, J, TransferLoop.sz]; omega
  show 6 + TransferLoop.sz (st (ba S (pg t0 t1 E)) (ws.map cd)) = _
  rw [h, hb, pg, tb_size, pr_size, pr_size]; omega

/-! ## The program is written once

The label `K` stands for the program in the base; `Run C q n` is a run with `n` steps and `q` calls of the label, which is replaced by `C`. -/

theorem pre {C : Term} {q n m : Nat} {t v w : Term} (h : Hd n t v) (h' : Run C q m v w) : Run C q (n + m) t w := by
  cases h' with
  | hd h2 => exact .hd (h.trans h2)
  | call h2 hk h3 => have := Run.call (h.trans h2) hk h3; rwa [Nat.add_assoc] at this
/-- **Each step of the table is one call.** -/
theorem calls (e E : Term) (t0 t1 : List Bool) {k : Nat} {cs ds : List Bool} (g : Go t0 t1 k cs ds) : ∀ (h : Term) (r : List Term), St (ba e K) (cs.map cd) h →
    ∃ m h' r', k ≤ m ∧ St (ba e K) (ds.map cd) h' ∧ Run (pg t0 t1 E) k m (on (Rr ⬝ h) r) (on (Rr ⬝ h') r') := by
  induction g with
  | zero cs => exact fun h r hh => ⟨0, h, r, Nat.le_refl _, hh, .hd (.refl _)⟩
  | @succ k i cs ds _ ih =>
    intro h r hh
    obtain ⟨_, _, _, _, hs⟩ := hh
    obtain ⟨_, _, _, _, _, _, h1⟩ := to_base i hs
    obtain ⟨N, u, r₁, hN, g1⟩ := h1 r
    obtain ⟨h', r₂, hs', g2⟩ := from_base (pr t0) (pr t1) E i hN u r₁
    obtain ⟨h2, r₃, hs2, g3⟩ := pr_run (if i then t1 else t0) cs h' r₂ ⟨_, _, _, _, hs'⟩
    obtain ⟨m, h3, r₄, hm, hs3, g4⟩ := ih h2 r₃ hs2
    obtain ⟨_, g2'⟩ : ∃ n, Hd n (on (pg t0 t1 E ⬝ pkt i N u) r₁) (on (pr (if i then t1 else t0) ⬝ h') r₂) := by cases i <;> exact ⟨_, g2⟩
    refine ⟨_, h3, r₄, ?_, hs3, .call g1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact pre (g2'.trans g3) g4)⟩
    omega
/-- **If the table halts after `k` steps, the one written program is called exactly `k + 1` times before the exit.** -/
theorem halts_calls (e : Term) (t0 t1 : List Bool) {k : Nat} {ws : List Bool} (g : Go t0 t1 k ws []) : ∃ m,
    (∃ v r, Run (pg t0 t1 I) (k + 1) m (Rr ⬝ st (ba e K) (ws.map cd)) (on (I ⬝ nn v) r)) ∧
    ∀ {q n v}, Run (pg t0 t1 I) q n (Rr ⬝ st (ba e K) (ws.map cd)) v → q ≤ k + 1 ∧ n ≤ m := by
  obtain ⟨m, h', r₁, _, ⟨_, _, _, _, hs⟩, h1⟩ := calls e I t0 t1 g _ [] (.lit _ _)
  obtain ⟨v, r₂, h2⟩ := to_base_empty hs r₁
  have h3 := (h1.snoc h2).next (ReturnBase.hdK_eq r₂ _)
  rw [unl_on] at h3
  obtain ⟨r₃, h4⟩ := on_empty (pr t0) (pr t1) I v r₂
  have h5 := h3.snoc h4
  exact ⟨_, ⟨v, r₃, h5⟩, fun h => h5.stuck (ReturnBase.hdS_eq r₃ (I ⬝ nn v)) (ReturnBase.hdK_eq r₃ (I ⬝ nn v)) h⟩
/-- Putting the program in the place of the label gives the closed start.  `SelfStop.Run.er` then gives its run only for a pure S program; for the labelled run with the exit `I`, and any exit in the machine, see `TableStrength.mach_run`. -/
theorem er_mach (t0 t1 ws : List Bool) (E u : Term) : er (pg t0 t1 E) u (Rr ⬝ st (ba S K) (ws.map cd)) = Mach t0 t1 E ws := by
  have h : ∀ ws : List Bool, er (pg t0 t1 E) u (st (ba S K) (ws.map cd)) = st (ba S (pg t0 t1 E)) (ws.map cd) := fun ws => by
    induction ws with
    | nil => rfl
    | cons i ws ih =>
      show lam (er (pg t0 t1 E) u (cd i)) (er (pg t0 t1 E) u (st (ba S K) (ws.map cd))) = _
      rw [ih, er_pure u (cd_pure i)]; rfl
  show Rr ⬝ er (pg t0 t1 E) u (st (ba S K) (ws.map cd)) = _
  rw [h]; rfl

/-! ## A letter that calls the reader's own `b` -/

def fm (y : Term) : Term := S ⬝ (S ⬝ (T3 ⬝ (S ⬝ (T3 ⬝ y))))
/-- The letter. -/
def mu (y : Term) : Term := S ⬝ (S ⬝ F1) ⬝ J (fm y)
/-- The holder of `y` that `b` gets. -/
def hm (y n b : Term) : Term := S ⬝ (T3 ⬝ y) ⬝ (n ⬝ (S ⬝ S ⬝ b ⬝ n))
theorem mu_size (y : Term) : TransferLoop.sz (mu y) = 33 + TransferLoop.sz y := by simp only [mu, fm, J, T3, F1, U, TransferLoop.sz]; omega
/-- **`b` is called**, with the visitor of the base and a holder of `y`. -/
theorem mu_read (y b u : Term) (r : List Term) : ∃ r', Hd 21 (on (nn b ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (nn b ⬝ nn u))) r) (on (b ⬝ nn u ⬝ hm y (nn u) b) r') := by
  have h : ∃ l, Hd 21 (nn b ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (nn b ⬝ nn u))) (on (b ⬝ nn u ⬝ hm y (nn u) b) l) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- It writes a layer, on any visitor. -/
theorem mu_write (y A : Term) (r : List Term) : ∃ q r', Hd 46 (on (mu y ⬝ A) r) (on (y ⬝ ly (fm y) A q) r') := by
  have h : ∃ q l, Hd 46 (mu y ⬝ A) (on (y ⬝ ly (fm y) A q) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun q h => h.elim fun _ h => ⟨q, _, over h r⟩
/-- Puts the letter on any term and goes on with `M`. -/
def pmu (M : Term) : Term := U T3 (U S (U T3 (U S (U S (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ F1)) M)))))))
theorem mu_push (M y : Term) (r : List Term) : ∃ r', Hd 16 (on (pmu M ⬝ y) r) (on (M ⬝ mu y) r') := by
  have h : ∃ l, Hd 16 (pmu M ⬝ y) (on (M ⬝ mu y) l) := ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The letter on a number for layers is a number. -/
theorem nu_mu {b y : Term} {w f : Nat} (h : Ln b w f y) : Nu b (w + 46) (f + 6) (mu y) := fun A r =>
  let ⟨q, r₁, h1⟩ := mu_write y A r
  let ⟨G, r', hG, h2⟩ := h _ A q r₁
  ⟨G, r', hG.trans (fall_ly _ A _), (h1.trans h2).cast (Nat.add_comm _ _)⟩
/-- **Reading the letter on top of a number**: the reader `S S b` gets its own `b` called. -/
theorem mu_top {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (b : Term) (r : List Term) : ∃ v r',
    Hd (83 + w + f) (on (mu y ⬝ nn b) r) (on (b ⬝ nn v ⬝ hm y (nn v) b) r') := by
  obtain ⟨q, r₁, h1⟩ := mu_write y (nn b) r
  obtain ⟨G, r₂, hG, h2⟩ := h _ (nn b) q r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨x, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨x1, x2, h5⟩ := ly_rule (fm y) (nn b) q (J C ⬝ G)
  obtain ⟨r', h6⟩ := mu_read y b (J C ⬝ G) (x1 :: x2 :: x :: r₄)
  exact ⟨_, r', (((((h1.trans h2).trans h3).trans h4).trans (h5.apps (x :: r₄))).trans h6).cast (by omega)⟩
/-- The holder hands a reader on to `y`, -/
theorem hm_nn (y n b c : Term) (r : List Term) : ∃ r', Hd 7 (on (hm y n b ⬝ nn c) r) (on (y ⬝ nn c) r') := by
  have h : ∃ l, Hd 7 (hm y n b ⬝ nn c) (on (y ⬝ nn c) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- a layer, -/
theorem hm_ly (y n b k A q : Term) (r : List Term) : ∃ r', Hd 9 (on (hm y n b ⬝ ly k A q) r) (on (y ⬝ ly k A q) r') := by
  have h : ∃ l, Hd 9 (hm y n b ⬝ ly k A q) (on (y ⬝ ly k A q) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- the bottom of a launch, -/
theorem hm_bt (y n b z : Term) (r : List Term) : ∃ r', Hd 13 (on (hm y n b ⬝ bt2 z) r) (on (y ⬝ bt2 z) r') := by
  have h : ∃ l, Hd 13 (hm y n b ⬝ bt2 z) (on (y ⬝ bt2 z) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- and the bottom of the symbol `1`. -/
theorem hm_bt1 (y n b z : Term) (r : List Term) : ∃ r', Hd 46 (on (hm y n b ⬝ bt1 z) r) (on (y ⬝ bt1 z) r') := by
  have h : ∃ l, Hd 46 (hm y n b ⬝ bt1 z) (on (y ⬝ bt1 z) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

end StackTable
