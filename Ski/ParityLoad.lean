import Ski.ParitySwitch
open Term HnfS

/-!
# Store, wait, load: a stored bit sets the switch (UNIV-P4-FEEDBACK §33–40)

Notes: `notes/UNIV-P4-FEEDBACK.md` §33–40, `notes/checks/univ/fb36_load.py`, `fb40_bridge.py`.  Marker
machine of `ParityReader`: at a read event the term is `K st`, `K` the frontier; reading a cell `c`
replaces `K` by `c K` in the old stack.

Cells:
* `push u = S (S (S S)) u` puts `u K` on top of the stack, the old top just below (`push_read`);
* `store true = push β`; `store false` is the two cells `push S`, `β`;
* `wait = S (S S)` keeps the top two entries (`wait_read`);
* `load = S (S S) (S S)` gives the head to the top entry `x` with two return routes: `x A B` with
  `A = K (S S K) x` and `B = K x A` (`load_routes`).

After `m` waits the stored code is `β T` or `S (β T)`, `T` the tape from the store to the frontier.
`β T A B` gives the head to `A`, and the new top is `S S K`; `S (β T) A B` is `β T B (A B)`, which
gives it to `B`, and the new top is `S (β T)` (`load_read`).  `T` is never at the head, so no gap
depends on `m` except through the waits themselves.

**Main theorems.**
* `load_run`: after every word that the reader reads, with any tail, `store q`, `m` waits and `load` are
  read, with gaps given by `slGaps`, and end in `Loaded q`.  (No hypothesis on the stack: after a read
  it has at least two entries, `Run.two`.)
* `load_sets`: if moreover the block of an instruction `o` and a program `p` of `ParitySwitch` follow, the
  state is that of the switch with the bit started at `q`.  So the load sets the bit of the switch to `q`.
* `mixed`: programs that mix `keep`, `flip`, `clear` and store–wait–load in any order.  `mixed_keep` reads the
  bit out with `e` after one more `keep` (`29` or `18`); `mixed_keep_hr` is the same on head reduction.
* `bare_load`: the store `push S` without `β`, loaded after `m` waits: the head walks back over the waits, and the
  gap is `11 + 3 m` (induction on `m`).

Only `mixed_keep_hr` is about head reduction.  The other theorems are about the marker machine, where the tail and
the history may contain `K`; `Run.firstK` transfers them when the tail and the word are pure S.

**Not covered.**  Other cells between the store and the load (computed: `β` destroys a stored `true`).  The
value `q` is chosen on the tape: nothing here stores a value that the machine computed.  As an action on the bit,
store `q`, wait, load is the constant map to `q` (`mact`), which `clear` and `flip` already give (`ld_false`,
`ld_true`).  The old bit is not kept, there is no second bit beside the switch, and no address: `load` sees only the
top entry.  This is not a memory or random access.  The bookmark and lookup of §33; paths of the head; writing on
a tape, unbounded memory, loops, universality.
-/

namespace ParityLoad
open S10 ParityReader ParitySwitch

/-! ## The cells -/

/-- `X_u = S (S (S S)) u`. -/
def push (u : Term) : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ u

/-- `S (S S)`. -/
def wait : Term := S ⬝ (S ⬝ S)

/-- `S (S S) (S S)`. -/
def load : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)

/-- The cells that store a bit. -/
def store : Bool → List Term
  | true => [push β]
  | false => [push S, β]

/-- The gaps of `store q`. -/
def storeGaps : Bool → List Nat
  | true => [4]
  | false => [4, 11]

/-- The stored code, with the tape `T` after the store (for `false`, after its `push`, `T` follows `β`). -/
def code : Bool → Term → Term
  | true, T => β ⬝ T
  | false, T => S ⬝ (β ⬝ T)

/-- `m` waits. -/
def waits : Nat → List Term
  | 0 => []
  | m + 1 => wait :: waits m

/-- `m` gaps of `3`. -/
def threes : Nat → List Nat
  | 0 => []
  | m + 1 => 3 :: threes m

theorem pure_push {u : Term} (hu : PureS u) : PureS (push u) :=
  PureS.app (PureS.app PureS.S (by repeat constructor)) hu

theorem pure_wait : PureS wait := by unfold wait; repeat constructor
theorem pure_load : PureS load := by unfold load; repeat constructor

theorem pure_store : ∀ q, ∀ c ∈ store q, PureS c
  | true, c, h => by
    simp only [store, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h ▸ pure_push pure_β
  | false, c, h => by
    simp only [store, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pure_push PureS.S
    · exact pure_β

theorem pure_waits : ∀ m, ∀ c ∈ waits m, PureS c
  | 0, _, h => by simp [waits] at h
  | m + 1, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact pure_wait
    · exact pure_waits m c h

theorem threes_sum : ∀ m, (threes m).sum = 3 * m
  | 0 => rfl
  | m + 1 => by simp only [threes, List.sum_cons, threes_sum m]; omega

/-! ## Push -/

/-- **Push.**  For any term `u`, reading `push u` from a nonempty stack `x :: r` takes `4` steps.  The
new top is `u K`, then the old top, then one new entry, then the old rest (`'` marks the old pointers
extended by the new cell). -/
theorem push_read (u x : Term) (r : List Term) :
    let x' := sub (push u ⬝ K) x
    ReadIn 4 (enter (push u) (x :: r))
      ((u ⬝ K) :: x' :: (u ⬝ K ⬝ (K ⬝ (u ⬝ K)) ⬝ x') :: r.map (sub (push u ⬝ K))) :=
  .step rfl (.step rfl (.step rfl (.hit rfl)))

/-! ## Wait -/

/-- **Wait.**  From a stack with at least two entries `wait` takes `3` steps, keeps the top two and puts
one new entry below them. -/
theorem wait_read (x y : Term) (r : List Term) :
    let x' := sub (wait ⬝ K) x
    let y' := sub (wait ⬝ K) y
    ReadIn 3 (enter wait (x :: y :: r))
      (x' :: y' :: (x' ⬝ (K ⬝ x') ⬝ y') :: r.map (sub (wait ⬝ K))) :=
  .step rfl (.step rfl (.hit rfl))

/-- The tape of `m` waits and then `u`. -/
def wt (m : Nat) (u : Term) : Term := tape (waits m) u

/-- Extending the frontier by one more wait. -/
theorem sub_wt (v : Term) : ∀ m, sub v (wt m K) = wt m v
  | 0 => rfl
  | m + 1 => by
    show sub v wait ⬝ sub v (wt m K) = wait ⬝ wt m v
    rw [sub_wt v m, sub_pure v pure_wait]

theorem wt_wait (u : Term) : ∀ m, wt m (wait ⬝ u) = wt (m + 1) u
  | 0 => rfl
  | m + 1 => by
    show wait ⬝ wt m (wait ⬝ u) = wait ⬝ wt (m + 1) u
    rw [wt_wait u m]

/-- `m` waits keep a top `g (waits K)` if `g` commutes with extending the frontier; its pointer grows with
the tape. -/
theorem waits_read {g : Term → Term} (hg : ∀ v u, sub v (g u) = g (sub v u)) :
    ∀ (m n : Nat) (y : Term) (r : List Term),
    ∃ y' r', ReadsW (g (wt n K) :: y :: r) (waits m) (threes m) (g (wt (n + m) K) :: y' :: r')
  | 0, _, y, r => ⟨y, r, .nil _⟩
  | m + 1, n, y, r => by
    have h := wait_read (g (wt n K)) y r
    have e1 : sub (wait ⬝ K) (g (wt n K)) = g (wt (n + 1) K) := by rw [hg, sub_wt, wt_wait]
    simp only [e1] at h
    obtain ⟨y', r', h'⟩ := waits_read hg m (n + 1) _ _
    have e2 : n + 1 + m = n + (m + 1) := by omega
    rw [e2] at h'
    exact ⟨y', r', .cons h h'⟩

theorem sub_code (v u : Term) : ∀ q, sub v (code q u) = code q (sub v u)
  | true => rfl
  | false => rfl

/-! ## Load -/

/-- The first return route: `K` with `S S K` on top. -/
def rA (x : Term) : Term := K ⬝ (S ⬝ S ⬝ K) ⬝ x

/-- The second return route: `K` with `x` on top. -/
def rB (x : Term) : Term := K ⬝ x ⬝ rA x

/-- **The two routes.**  On any stack whose top `x` has head `S`, `load` brings `x` to the head after `5`
steps, applied to `A = K (S S K) x` and `B = K x A`.  (Stated on the frame of `load K x r`, with the
old pointers already extended.) -/
theorem load_routes {x : Term} (hx : hdS x = true) {r l : List Term} {t : Nat}
    (h : ReadIn t (args x ++ rA x :: rB x :: r) l) :
    ReadIn (t + 5) (args load ++ K :: x :: r) l :=
  .step rfl (.step rfl (.step rfl (.step rfl (.step hx h))))

/-- If the top has head `K`, the read of `load` ends at the fifth step. -/
theorem load_hit {x : Term} (hx : hdK x = true) (r : List Term) :
    ReadIn 5 (args load ++ K :: x :: r) (args x ++ rA x :: rB x :: r) :=
  .step rfl (.step rfl (.step rfl (.step rfl (.hit hx))))

/-- `β T` gives the head to its next argument, whatever `T` is. -/
theorem beta_first {a : Term} (ha : hdK a = true) (T : Term) (r : List Term) :
    ReadIn 5 (args (β ⬝ T) ++ a :: r)
      (args a ++ (a ⬝ (S ⬝ a) ⬝ (T ⬝ a)) :: (T ⬝ a ⬝ (a ⬝ (S ⬝ a) ⬝ (T ⬝ a))) :: r) :=
  .step rfl (.step rfl (.step rfl (.step rfl (.hit ha))))

/-- The gap of `load`. -/
def loadGap : Bool → Nat
  | true => 10
  | false => 11

/-- The state after a load: the top is `S S K` for `true` and `S (β T)` for `false`, and there is a second
entry.  For `false` the term `T` is arbitrary: which tape it was is forgotten. -/
def Loaded : Bool → List Term → Prop
  | true, l => ∃ y r, l = (S ⬝ S ⬝ K) :: y :: r
  | false, l => ∃ T y r, l = (S ⬝ (β ⬝ T)) :: y :: r

/-- **Load.**  From a stack with the stored code `code q T` on top, for any `T`. -/
theorem load_read (q : Bool) (T : Term) (r : List Term) :
    ∃ l, ReadIn (loadGap q) (enter load (code q T :: r)) l ∧ Loaded q l := by
  cases q with
  | true =>
    have h := load_routes (x := β ⬝ sub (load ⬝ K) T) rfl
      (beta_first (a := rA (β ⬝ sub (load ⬝ K) T)) rfl (sub (load ⬝ K) T)
        (rB (β ⬝ sub (load ⬝ K) T) :: r.map (sub (load ⬝ K))))
    exact ⟨_, h, _, _, rfl⟩
  | false =>
    have h := load_routes (x := S ⬝ (β ⬝ sub (load ⬝ K) T)) rfl
      (.step (x := β ⬝ sub (load ⬝ K) T) rfl
        (beta_first (a := rB (S ⬝ (β ⬝ sub (load ⬝ K) T))) rfl (sub (load ⬝ K) T)
          ((rA (S ⬝ (β ⬝ sub (load ⬝ K) T)) ⬝ rB (S ⬝ (β ⬝ sub (load ⬝ K) T))) ::
            r.map (sub (load ⬝ K)))))
    exact ⟨_, h, _, _, _, rfl⟩

/-- The two arguments that the read of `β` gives to the top entry `x`: `D = x (S x) (K x)` … -/
def bD (x : Term) : Term := x ⬝ (S ⬝ x) ⬝ (K ⬝ x)
/-- … and `K x D`. -/
def bB (x : Term) : Term := K ⬝ x ⬝ bD x

/-- The read of `β` brings the top entry `x` to the head after `5` steps, applied to `D` and `K x D`. -/
theorem beta_routes {x : Term} (hx : hdS x = true) {r l : List Term} {t : Nat}
    (h : ReadIn t (args x ++ bD x :: bB x :: r) l) :
    ReadIn (t + 5) (args β ++ K :: x :: r) l :=
  .step rfl (.step rfl (.step rfl (.step rfl (.step hx h))))

/-- Reading `β` right after `push S`: `11` steps, the top `S K` is kept (its pointer now starts with `β`). -/
theorem store_false_β (r : List Term) :
    ∃ y r', ReadIn 11 (enter β ((S ⬝ K) :: r)) (code false K :: y :: r') := by
  have h := beta_routes (x := S ⬝ (β ⬝ K)) rfl (r := r.map (sub (β ⬝ K)))
    (.step (x := β ⬝ K) rfl (beta_first (a := bB (S ⬝ (β ⬝ K))) rfl K
      ((bD (S ⬝ (β ⬝ K)) ⬝ bB (S ⬝ (β ⬝ K))) :: r.map (sub (β ⬝ K)))))
  exact ⟨_, _, h⟩

/-- **Store.**  From every nonempty stack; the top becomes the stored code at the frontier. -/
theorem store_read (q : Bool) (x : Term) (r : List Term) :
    ∃ y r', ReadsW (x :: r) (store q) (storeGaps q) (code q K :: y :: r') := by
  cases q with
  | true => exact ⟨_, _, .cons (push_read β x r) (.nil _)⟩
  | false =>
    have h := store_false_β (sub (push S ⬝ K) x :: (S ⬝ K ⬝ (K ⬝ (S ⬝ K)) ⬝ sub (push S ⬝ K) x) ::
      r.map (sub (push S ⬝ K)))
    obtain ⟨y, r', h⟩ := h
    exact ⟨y, r', .cons (push_read S x r) (.cons h (.nil _))⟩

/-! ## Store, wait, load -/

/-- The word: store `q`, wait `m` times, load. -/
def slWord (q : Bool) (m : Nat) : List Term := store q ++ (waits m ++ [load])

/-- The gaps of the word: `4` or `4, 11`; then `m` times `3`; then `10` or `11`. -/
def slGaps (q : Bool) (m : Nat) : List Nat := storeGaps q ++ (threes m ++ [loadGap q])

/-- **Store, wait, load**, from every nonempty stack. -/
theorem store_load (q : Bool) (m : Nat) (x : Term) (r : List Term) :
    ∃ l, ReadsW (x :: r) (slWord q m) (slGaps q m) l ∧ Loaded q l := by
  obtain ⟨y, r', h1⟩ := store_read q x r
  obtain ⟨y', r'', h2⟩ := waits_read (g := code q) (fun v u => sub_code v u q) m 0 y r'
  obtain ⟨l, h3, hl⟩ := load_read q (wt (0 + m) K) (y' :: r'')
  exact ⟨l, h1.append (h2.append (.cons h3 (.nil _))), hl⟩

/-- The two loaded tops are different terms. -/
theorem loaded_ne {l l' : List Term} (h : Loaded true l) (h' : Loaded false l') : l.head? ≠ l'.head? := by
  obtain ⟨y, r, rfl⟩ := h
  obtain ⟨T, y', r', rfl⟩ := h'
  intro e
  simp only [List.head?_cons, Option.some.injEq, Term.app.injEq] at e
  cases e.1

/-! ## After every history -/

/-- A read ends with at least two entries. -/
theorem ReadIn.two {t : Nat} {l l' : List Term} (h : ReadIn t l l') : ∃ x y r, l' = x :: y :: r := by
  induction h with
  | @hit x y z r _ =>
    cases args x with
    | nil => exact ⟨_, _, _, rfl⟩
    | cons a s =>
      cases s with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons b s => exact ⟨_, _, _, rfl⟩
  | step _ _ ih => exact ih

theorem ReadsW.two {st w st' : List Term} {ts : List Nat} (h : ReadsW st w ts st')
    (hs : ∃ x y r, st = x :: y :: r) : ∃ x y r, st' = x :: y :: r := by
  induction h with
  | nil => exact hs
  | cons hr _ ih => exact ih (ReadIn.two hr)

/-- The stack after any run of the reader has at least two entries. -/
theorem Run.two {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st) :
    ∃ x y r, st = x :: y :: r := by
  obtain ⟨s, hr, hw⟩ := h
  exact ReadsW.two hw (ReadIn.two hr)

/-- **Load after every history.**  If the reader, with any tail `V`, reads the word `w`, then for every `q` and `m`
it goes on to read store `q`, `m` waits and load, with gaps `slGaps q m`, and ends in `Loaded q`. -/
theorem load_run {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (q : Bool) (m : Nat) :
    ∃ l, Run V (w ++ slWord q m) t₀ (ts ++ slGaps q m) l ∧ Loaded q l := by
  obtain ⟨x, y, r, rfl⟩ := Run.two h
  obtain ⟨l, hl, hq⟩ := store_load q m x (y :: r)
  exact ⟨l, h.extend hl, hq⟩

/-! ## From the loaded state into the switch -/

set_option maxRecDepth 100000

/-- The stack after the block of `o` from the loaded state, `true`. -/
def resT (o : Op) (y : Term) : List Term := res o [S ⬝ S ⬝ K, y]
/-- The stack after the block of `o` from the loaded state, `false`. -/
def resF (o : Op) (T y : Term) : List Term := res o [S ⬝ (β ⬝ T), y]

theorem T_keep (y : Term) : ∃ ts, rdW fuel [S ⬝ S ⬝ K, y] (blk .keep) = some (ts, unK1 (resT .keep y)) := ⟨_, rfl⟩
theorem T_flip (y : Term) : ∃ ts, rdW fuel [S ⬝ S ⬝ K, y] (blk .flip) = some (ts, unC0 (resT .flip y)) := ⟨_, rfl⟩
theorem T_clear (y : Term) : ∃ ts, rdW fuel [S ⬝ S ⬝ K, y] (blk .clear) = some (ts, unE0 (resT .clear y)) := ⟨_, rfl⟩
theorem F_keep (T y : Term) : ∃ ts, rdW fuel [S ⬝ (β ⬝ T), y] (blk .keep) = some (ts, unK0 (resF .keep T y)) := ⟨_, rfl⟩
theorem F_flip (T y : Term) : ∃ ts, rdW fuel [S ⬝ (β ⬝ T), y] (blk .flip) = some (ts, unC1 (resF .flip T y)) := ⟨_, rfl⟩
theorem F_clear (T y : Term) : ∃ ts, rdW fuel [S ⬝ (β ⬝ T), y] (blk .clear) = some (ts, unE0 (resF .clear T y)) := ⟨_, rfl⟩

/-- **The bridge.**  From `Loaded q` the block of any instruction `o` leads to the state of the switch with last
block `o` and bit `act o q`. -/
theorem loaded_trans {q : Bool} {l : List Term} (h : Loaded q l) (o : Op) :
    ∃ ts l', ReadsW l (blk o) ts l' ∧ St o (act o q) l' := by
  cases q
  · obtain ⟨T, y, r, rfl⟩ := h
    cases o
    · obtain ⟨ts, e⟩ := F_keep T y
      exact ⟨_, _, lift e r, St_K0 _ _⟩
    · obtain ⟨ts, e⟩ := F_flip T y
      exact ⟨_, _, lift e r, St_C1 _ _⟩
    · obtain ⟨ts, e⟩ := F_clear T y
      exact ⟨_, _, lift e r, St_E0 _ _⟩
  · obtain ⟨y, r, rfl⟩ := h
    cases o
    · obtain ⟨ts, e⟩ := T_keep y
      exact ⟨_, _, lift e r, St_K1 _ _⟩
    · obtain ⟨ts, e⟩ := T_flip y
      exact ⟨_, _, lift e r, St_C0 _ _⟩
    · obtain ⟨ts, e⟩ := T_clear y
      exact ⟨_, _, lift e r, St_E0 _ _⟩

/-- **The load sets the switch.**  After any history `w` that the reader reads: store `q`, `m` waits, load, and then
any nonempty program `o :: p`, end in the state of the last instruction and of the bit that the program
makes of `q`. -/
theorem load_sets {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (q : Bool) (m : Nat) (o : Op) (p : List Op) :
    ∃ ts' l, Run V (w ++ slWord q m ++ prog (o :: p)) t₀ (ts ++ slGaps q m ++ ts') l ∧
      St (lastOp o p) (bitFrom q (o :: p)) l := by
  obtain ⟨l, h1, hq⟩ := load_run h q m
  obtain ⟨ts₂, l₂, h2, hs⟩ := loaded_trans hq o
  obtain ⟨ts₃, l₃, h3, hs'⟩ := trans_prog p hs
  exact ⟨_, l₃, h1.extend (h2.append h3), hs'⟩

/-! ## Programs that mix the switch and loads -/

/-- An instruction: one of the switch, or store `q`, wait `m` times, load. -/
inductive Ins
  | op (o : Op)
  | ld (q : Bool) (m : Nat)

/-- The cells of an instruction. -/
def cells : Ins → List Term
  | .op o => blk o
  | .ld q m => slWord q m

/-- The tape of a mixed program. -/
def mtape : List Ins → List Term
  | [] => []
  | i :: p => cells i ++ mtape p

/-- What an instruction does to the bit; a load sets it. -/
def mact : Ins → Bool → Bool
  | .op o, b => act o b
  | .ld q _, _ => q

/-- The bit after a mixed program started at `b`. -/
def mbit (b : Bool) : List Ins → Bool
  | [] => b
  | i :: p => mbit (mact i b) p

/-- The machine holds the bit `b`: a state of the switch or a loaded state. -/
def Holds (b : Bool) (l : List Term) : Prop := (∃ o, St o b l) ∨ Loaded b l

theorem St.ne : ∀ {o : Op} {b : Bool} {l : List Term}, St o b l → ∃ x r, l = x :: r
  | .keep, false, _, ⟨_, _, _, h⟩ => ⟨_, _, h⟩
  | .keep, true, _, ⟨_, _, h⟩ => ⟨_, _, h⟩
  | .flip, false, _, ⟨_, _, h⟩ => ⟨_, _, h⟩
  | .flip, true, _, ⟨_, _, h⟩ => ⟨_, _, h⟩
  | .clear, false, _, ⟨_, _, h⟩ => ⟨_, _, h⟩
  | .clear, true, _, h => h.elim

theorem Holds.ne {b : Bool} {l : List Term} (h : Holds b l) : ∃ x r, l = x :: r := by
  rcases h with ⟨o, h⟩ | h
  · exact St.ne h
  · cases b
    · obtain ⟨T, y, r, rfl⟩ := h; exact ⟨_, _, rfl⟩
    · obtain ⟨y, r, rfl⟩ := h; exact ⟨_, _, rfl⟩

/-- One instruction of the switch, from any state that holds `b`. -/
theorem holds_op {b : Bool} {l : List Term} (h : Holds b l) (o : Op) :
    ∃ ts l', ReadsW l (blk o) ts l' ∧ St o (act o b) l' := by
  rcases h with ⟨o', h⟩ | h
  · exact trans h o
  · exact loaded_trans h o

theorem holds_ins {b : Bool} {l : List Term} (h : Holds b l) : ∀ i : Ins,
    ∃ ts l', ReadsW l (cells i) ts l' ∧ Holds (mact i b) l'
  | .op o => by
    obtain ⟨ts, l', hr, hs⟩ := holds_op h o
    exact ⟨ts, l', hr, Or.inl ⟨o, hs⟩⟩
  | .ld q m => by
    obtain ⟨x, r, rfl⟩ := h.ne
    obtain ⟨l', hr, hq⟩ := store_load q m x r
    exact ⟨_, l', hr, Or.inr hq⟩

theorem holds_prog : ∀ (p : List Ins) {b : Bool} {l : List Term}, Holds b l →
    ∃ ts l', ReadsW l (mtape p) ts l' ∧ Holds (mbit b p) l'
  | [], _, l, h => ⟨[], l, .nil l, h⟩
  | i :: p, _, _, h => by
    obtain ⟨ts, l₁, hr, h₁⟩ := holds_ins h i
    obtain ⟨ts', l₂, hr', h₂⟩ := holds_prog p h₁
    exact ⟨_, l₂, hr.append hr', h₂⟩

/-- **Mixed programs.**  With any tail, the reader reads every nonempty mixed program from its start, and then holds
the bit the program computes from `0`. -/
theorem mixed (V : List Term) (i : Ins) (p : List Ins) :
    ∃ ts l, Run V (mtape (i :: p)) 18 ts l ∧ Holds (mbit false (i :: p)) l := by
  have h1 : ∃ ts l, Run V (cells i) 18 ts l ∧ Holds (mact i false) l := by
    cases i with
    | op o =>
      obtain ⟨ts, l, h, hs⟩ := first o V
      exact ⟨ts, l, h, Or.inl ⟨o, hs⟩⟩
    | ld q m =>
      obtain ⟨ts, st, ⟨s, h0, _⟩, _⟩ := first .keep V
      obtain ⟨l, h, hq⟩ := load_run (w := []) ⟨s, h0, .nil s⟩ q m
      exact ⟨_, l, h, Or.inr hq⟩
  obtain ⟨ts, l, h, hb⟩ := h1
  obtain ⟨ts', l', h', hb'⟩ := holds_prog p hb
  exact ⟨_, l', h.extend h', hb'⟩

theorem mtape_append : ∀ p q : List Ins, mtape (p ++ q) = mtape p ++ mtape q
  | [], _ => rfl
  | i :: p, q => by
    show cells i ++ mtape (p ++ q) = (cells i ++ mtape p) ++ mtape q
    rw [mtape_append p q, List.append_assoc]

/-- **The bit is read out.**  For every mixed program `p`, after `p` and one `keep` the gap of `e` is `29` if `p`
computes `1` and `18` if it computes `0`. -/
theorem mixed_keep (V : List Term) (p : List Ins) :
    ∃ ts l, Run V (mtape p ++ blk .keep) 18 ts l ∧
      ∃ s, ReadsW l [e] [if mbit false p then 29 else 18] s := by
  have h1 : ∃ ts l, Run V (mtape p ++ blk .keep) 18 ts l ∧ St .keep (mbit false p) l := by
    cases p with
    | nil => exact first .keep V
    | cons i p =>
      obtain ⟨ts, l, h, hb⟩ := mixed V i p
      obtain ⟨ts', l', h', hs⟩ := holds_op hb .keep
      exact ⟨_, l', h.extend h', hs⟩
  obtain ⟨ts, l, h, hs⟩ := h1
  refine ⟨ts, l, h, ?_⟩
  have := (probes hs).1
  cases hb : mbit false p <;> rw [hb] at this <;> exact this

/-! ## On head reduction -/

theorem pure_slWord (q : Bool) (m : Nat) : ∀ c ∈ slWord q m, PureS c := by
  intro c h
  rcases List.mem_append.mp h with h | h
  · exact pure_store q c h
  · rcases List.mem_append.mp h with h | h
    · exact pure_waits m c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h ▸ pure_load

theorem pure_mtape : ∀ p, ∀ c ∈ mtape p, PureS c
  | [], _, h => by simp [mtape] at h
  | .op o :: p, c, h => by
    rcases List.mem_append.mp h with h | h
    · exact pure_blk o c h
    · exact pure_mtape p c h
  | .ld q m :: p, c, h => by
    rcases List.mem_append.mp h with h | h
    · exact pure_slWord q m c h
    · exact pure_mtape p c h

/-- **Mixed programs, on head reduction.**  For a pure-S tail and every mixed program `p`, let `N` be the step at
which the combinator `K`, put at the end of the tape of `p` and one `keep`, first reaches the head of
`Rdr (tape K) V₁ ⋯`.  With one more cell `e` before `K` the first arrival is at `N + 29` if `p` computes `1`, and
at `N + 18` if it computes `0`. -/
theorem mixed_keep_hr (V : List Term) (hV : ∀ v ∈ V, PureS v) (p : List Ins) :
    ∃ N, FirstK (hr V (mtape p ++ blk .keep)) N ∧
      FirstK (hr V (mtape p ++ blk .keep ++ [e])) (N + if mbit false p then 29 else 18) := by
  obtain ⟨ts, l, h, s, hp⟩ := mixed_keep V p
  have hw : ∀ c ∈ mtape p ++ blk .keep, PureS c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact pure_mtape p c h
    · exact pure_blk .keep c h
  have hw' : ∀ c ∈ mtape p ++ blk .keep ++ [e], PureS c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hw c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h ▸ pure_e
  refine ⟨_, h.firstK hV hw, ?_⟩
  exact ((h.extend hp).firstK hV hw').cast (by simp [List.sum_append]; omega)

/-! ## The bare store: `push S` without `β`

Here the tape after the store starts with the waits, and the load walks back over them. -/

/-- The head walks over one wait: the top two entries are kept, `3` steps. -/
theorem walk_one {T : Term} (hT : hdS T = true) (b c : Term) {r l : List Term} {t : Nat}
    (h : ReadIn t (args T ++ b :: c :: (b ⬝ (T ⬝ b) ⬝ c) :: r) l) :
    ReadIn (t + 3) (args (wait ⬝ T) ++ b :: c :: r) l := by
  refine .step rfl (.step rfl (.step (x := T ⬝ b) hT ?_))
  show ReadIn t ((args T ++ [b]) ++ c :: (b ⬝ (T ⬝ b) ⬝ c) :: r) l
  rw [List.append_assoc]
  exact h

theorem hdS_wt (m : Nat) : hdS (wt m (load ⬝ K)) = true := by
  cases m <;> rfl

/-- The head walks over `m` waits and the `load` at the end of the tape, and ends at the first entry
`b` if that has head `K`: `5 + 3 m` steps. -/
theorem walk {b : Term} (hb : hdK b = true) : ∀ (m : Nat) (c : Term) (r : List Term),
    ∃ l, ReadIn (5 + 3 * m) (args (wt m (load ⬝ K)) ++ b :: c :: r) (args b ++ l)
  | 0, c, r => ⟨_, load_hit hb (c :: r)⟩
  | m + 1, c, r => by
    obtain ⟨l, h⟩ := walk hb m c ((b ⬝ (wt m (load ⬝ K) ⬝ b) ⬝ c) :: r)
    exact ⟨l, walk_one (hdS_wt m) b c h⟩

/-- **The bare store.**  `push S`, `m` waits and `load`: the load takes `11 + 3 m` steps and ends with `S T` on top, `T` the
`m` waits and `load` at the frontier.  (By `waits_read` this is the code that was on top before the load, with its pointer
extended by `load`.) -/
theorem bare_load (m : Nat) (x : Term) (r : List Term) :
    ∃ l, ReadsW (x :: r) (push S :: (waits m ++ [load])) (4 :: (threes m ++ [11 + 3 * m]))
      ((S ⬝ wt m (load ⬝ K)) :: l) := by
  obtain ⟨y, r', h2⟩ := waits_read (g := fun u => S ⬝ u) (fun _ _ => rfl) m 0
    (sub (push S ⬝ K) x) ((S ⬝ K ⬝ (K ⬝ (S ⬝ K)) ⬝ sub (push S ⬝ K) x) :: r.map (sub (push S ⬝ K)))
  rw [Nat.zero_add] at h2
  obtain ⟨l, h⟩ := walk (b := rB (S ⬝ wt m (load ⬝ K))) rfl m
    (rA (S ⬝ wt m (load ⬝ K)) ⬝ rB (S ⬝ wt m (load ⬝ K))) ((y :: r').map (sub (load ⬝ K)))
  have h1 : ReadIn (5 + 3 * m + 1) (args (S ⬝ wt m (load ⬝ K)) ++ rA (S ⬝ wt m (load ⬝ K)) ::
      rB (S ⬝ wt m (load ⬝ K)) :: (y :: r').map (sub (load ⬝ K))) _ := .step (hdS_wt m) h
  have h3 := load_routes (x := S ⬝ wt m (load ⬝ K)) rfl h1
  have h4 : ReadIn (11 + 3 * m) (enter load ((S ⬝ wt m K) :: y :: r'))
      (args (rB (S ⬝ wt m (load ⬝ K))) ++ l) := by
    show ReadIn _ (args load ++ K :: (S ⬝ sub (load ⬝ K) (wt m K)) :: (y :: r').map _) _
    rw [sub_wt]
    have e : 5 + 3 * m + 1 + 5 = 11 + 3 * m := by omega
    rw [e] at h3
    exact h3
  exact ⟨_, .cons (push_read S x r) (h2.append (.cons h4 (.nil _)))⟩

/-! ## The bit is well defined -/

/-- **No stack holds both bits.** -/
theorem holds_excl {l : List Term} (h : Holds true l) (h' : Holds false l) : False := by
  obtain ⟨t, a, r, s⟩ := holds_op h .keep
  obtain ⟨t', a', r', s'⟩ := holds_op h' .keep
  obtain ⟨-, rfl⟩ := ReadsW.det r r'
  obtain ⟨x, p⟩ := (probes s).1
  obtain ⟨x', p'⟩ := (probes s').1
  have := (ReadsW.det p p').1
  simp [gap, act] at this

/-- On the bit, storing and loading `false` is `clear`. -/
theorem ld_false (m : Nat) (b : Bool) : mact (.ld false m) b = act .clear b := rfl

/-- On the bit, storing and loading `true` is `clear`, then `flip`. -/
theorem ld_true (m : Nat) (b : Bool) : mact (.ld true m) b = act .flip (act .clear b) := rfl

end ParityLoad
