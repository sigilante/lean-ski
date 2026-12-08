import Ski.Fold
open Term HnfS

/-!
# A numeral that carries a running result, in pure S (UNIV-P4-FEEDBACK §67)

Notes: `notes/UNIV-P4-FEEDBACK.md` §67, `notes/checks/univ/fb72_unit.py`.

**Setting.**  Plain head reduction (`Ski.Fuel.step?`) of concrete terms.  `Hd n t t'` of `ParityStack`: `n` head steps
lead from `t` to `t'`, and every term before `t'` has head `S`.

**The unit** is `unit N g = S (S N g)`, with (`unit_rule`) `unit N g B A →² N A (g A) (B A)`: the stale argument `B` is
passed over, the running result goes from `A` to `g A`, and the rest `N` is ready for the next turn.  `num gs Z` nests the
units of the list `gs`, first one outermost, on a base `Z`.

**Main theorems.**  `N`, `g`, `Z`, `A`, `B`, `U` and all further arguments are any terms unless said otherwise.
* `law`: `num [g₁, …, gₙ] Z B A r` arrives in exactly `2 n` head steps at `Z` applied to the last two results, to one
  leftover per unit, and to `r`.  The last result is `gₙ (⋯ (g₁ A))`, the nested tape of the word `gₙ ⋯ g₁` with `A` at its
  end (`acc_eq`); the one before it is the result without `gₙ` (`prev_concat`); the leftovers are listed by `left`.
  `law_replicate`: `n` equal units give `g (⋯ (g A))`, `n` times.
* `start`: with the base `S Rdr`, the term `build w B U` (the units of `w` from last to first, then `B` and `U`) arrives in
  exactly `2 n + 1` steps at the parity reader on the tape of `w` with `U` at its end.
* `switch_unit`: for every program `p` of `ParitySwitch`, head reduction of one term builds the tape of `p keep e`, reads
  `p keep`, and then reads `e` in `29` steps if the bit of `p` is `1` and in `18` if it is `0`.  `mixed_unit`: the same for
  the programs of `ParityLoad` that mix in store, wait and load.  `flips_unit`: `n` flips show `n mod 2`.
  `switch_unit_K`: with `K` at the end of the tape, as first arrivals of `K`.

**Purity.**  The numeral is pure S if its codes and its base are (`pure_num`), so `build w B U` is the pure-S term
`num ⋯ B` applied to the end `U` of the tape (`pure_build`).  The end `U` is copied into the further arguments of the reader
(the leftovers), so for `U = K` the tail of the reader is not pure, and the theorems `switch_keep_hr` and `mixed_keep_hr`,
which ask for a pure tail, do not apply.  They are not needed: the reader reads these programs with the empty tail, and a
head run carries any further arguments along (`Hd.apps`).  So nothing is asked of `U`, `B` or the leftovers.

**What this is not.**  The units are given; no machine here makes them.  The result is a tape, not again a numeral of this
kind, so one round does not feed the next.  With a given list of codes this is a change of form from a numeral to a tape,
followed by one reading of that tape; it says nothing about universality.
-/

namespace UnitNum
open S10 ParityReader ParitySwitch ParityStack

/-! ## The unit -/

/-- `unit N g = S (S N g)`. -/
def unit (N g : Term) : Term := S ⬝ (S ⬝ N ⬝ g)

/-- **The unit.**  The stale `b` is passed over, the running result goes from `a` to `g a`. -/
theorem unit_rule (N g b a : Term) : Hd 2 (unit N g ⬝ b ⬝ a) (N ⬝ a ⬝ (g ⬝ a) ⬝ (b ⬝ a)) := .of_runH rfl

/-- The numeral with the units `gs`, first one outermost, on the base `Z`. -/
def num : List Term → Term → Term
  | [], Z => Z
  | g :: gs, Z => unit (num gs Z) g

/-- The running result after the units `gs`, from `a`. -/
def acc : List Term → Term → Term
  | [], a => a
  | g :: gs, a => acc gs (g ⬝ a)

/-- The result before the last one; `b` if there is no unit. -/
def prev : List Term → Term → Term → Term
  | [], b, _ => b
  | g :: gs, _, a => prev gs a (g ⬝ a)

/-- The leftovers, last one first: each result applied to the next, from `b` applied to `a`. -/
def left : List Term → Term → Term → List Term
  | [], _, _ => []
  | g :: gs, b, a => left gs a (g ⬝ a) ++ [b ⬝ a]

theorem left_length : ∀ (gs : List Term) (b a : Term), (left gs b a).length = gs.length
  | [], _, _ => rfl
  | g :: gs, _, a => by simp [left, left_length gs a (g ⬝ a)]

theorem tape_snoc : ∀ (w : List Term) (g a : Term), tape (w ++ [g]) a = tape w (g ⬝ a)
  | [], _, _ => rfl
  | c :: w, g, a => by simp only [List.cons_append, tape, tape_snoc w g a]

/-- The last result is a nested tape: the codes from last to first, with `a` at the end. -/
theorem acc_eq : ∀ (gs : List Term) (a : Term), acc gs a = tape gs.reverse a
  | [], _ => rfl
  | g :: gs, a => by rw [acc, acc_eq gs, List.reverse_cons, tape_snoc]

/-- The result before the last one is the result without the last code. -/
theorem prev_concat : ∀ (gs : List Term) (g b a : Term), prev (gs ++ [g]) b a = acc gs a
  | [], _, _, _ => rfl
  | c :: gs, g, _, a => prev_concat gs g a (c ⬝ a)

/-- **The law.**  `n` units take exactly `2 n` head steps, and hand the base the last two results. -/
theorem law (Z : Term) : ∀ (gs : List Term) (b a : Term) (r : List Term),
    Hd (2 * gs.length) (List.foldl Term.app (num gs Z ⬝ b ⬝ a) r)
      ((left gs b a ++ r).foldl Term.app (Z ⬝ prev gs b a ⬝ acc gs a))
  | [], _, _, _ => .refl _
  | g :: gs, b, a, r => by
    have h1 := (unit_rule (num gs Z) g b a).apps r
    have h2 := law Z gs a (g ⬝ a) ((b ⬝ a) :: r)
    have h := h1.trans h2
    simp only [left, List.append_assoc, List.singleton_append]
    exact h.cast (by simp only [List.length_cons]; omega)

/-- `n` equal units: the result is `g` applied `n` times. -/
theorem law_replicate (Z g b a : Term) (n : Nat) (r : List Term) :
    Hd (2 * n) (List.foldl Term.app (num (List.replicate n g) Z ⬝ b ⬝ a) r)
      ((left (List.replicate n g) b a ++ r).foldl Term.app
        (Z ⬝ prev (List.replicate n g) b a ⬝ tape (List.replicate n g) a)) := by
  have h := law Z (List.replicate n g) b a r
  rw [acc_eq, List.reverse_replicate] at h
  exact h.cast (by rw [List.length_replicate])

/-! ## Purity -/

theorem pure_num {Z : Term} (hZ : PureS Z) : ∀ {gs : List Term}, (∀ g ∈ gs, PureS g) → PureS (num gs Z)
  | [], _ => hZ
  | g :: _, h => .app .S (.app (.app .S (pure_num hZ fun c hc => h c (List.mem_cons_of_mem _ hc)))
      (h g (List.mem_cons_self ..)))

/-! ## Starting the reader -/

/-- The numeral that builds the tape of `w` and starts the parity reader on it. -/
def maker (w : List Term) : Term := num w.reverse (S ⬝ Rdr)

/-- `maker w` on a first argument `b` and the end `U` of the tape. -/
def build (w : List Term) (b U : Term) : Term := maker w ⬝ b ⬝ U

/-- The part of `build` before the end of the tape is pure S. -/
theorem pure_build {w : List Term} (hw : ∀ c ∈ w, PureS c) {b : Term} (hb : PureS b) : PureS (maker w ⬝ b) :=
  .app (pure_num (.app .S pure_Rdr) fun c hc => hw c (List.mem_reverse.mp hc)) hb

/-- **The start.**  In exactly `2 n + 1` head steps the reader is at the head, on the tape of `w`. -/
theorem start (w : List Term) (b U : Term) :
    ∃ r, Hd (2 * w.length + 1) (build w b U) (List.foldl Term.app (Rdr ⬝ tape w U) r) := by
  have h := law (S ⬝ Rdr) w.reverse b U []
  rw [acc_eq, List.reverse_reverse, List.length_reverse, List.append_nil] at h
  have h1 : Hd 1 (S ⬝ Rdr ⬝ prev w.reverse b U ⬝ tape w U)
      (Rdr ⬝ tape w U ⬝ (prev w.reverse b U ⬝ tape w U)) := .of_runH rfl
  exact ⟨(prev w.reverse b U ⬝ tape w U) :: left w.reverse b U, h.trans (h1.apps _)⟩

/-- A word and one more cell `c` read by the reader with the empty tail: the same on `build`, for every end `U`. -/
theorem build_read {w st s : List Term} {t₀ g : Nat} {ts : List Nat} {c : Term} (h : Run [] w t₀ ts st)
    (hc : ReadsW st [c] [g] s) (hw : ∀ d ∈ w, PureS d) (hp : PureS c) (b U : Term) :
    ∃ r r', Hd (2 * (w.length + 1) + 1 + (t₀ + ts.sum)) (build (w ++ [c]) b U) (List.foldl Term.app (c ⬝ U) r) ∧
      Hd g (List.foldl Term.app (c ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨q, h0⟩ := start (w ++ [c]) b U
  rw [tape_snoc] at h0
  have h1 := h.terms (fun v hv => absurd hv (List.not_mem_nil)) hw (c ⬝ U)
  have h2 := hc.terms (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    exact hd ▸ hp) U
  have e1 := (Hd.of_iter h1.1 h1.2).apps q
  have e2 := (Hd.of_iter h2.1 h2.2).apps q
  simp only [List.foldl_cons, List.foldl_nil, ← List.foldl_append] at e1
  simp only [tape, ← List.foldl_append] at e2
  refine ⟨_, _, (h0.trans e1).cast ?_, e2.cast (by simp)⟩
  simp

/-! ## The switch -/

/-- **A numeral that builds a program and runs it.**  For every program `p` of the switch, every `b` and every end `U` of the
tape, head reduction of the one term `build (p keep e) b U` reaches the cell `e` after building the tape and reading
`p keep`, and then takes `29` steps to `U` if the bit of `p` is `1`, and `18` if it is `0`. -/
theorem switch_unit (p : List Op) (b U : Term) :
    ∃ M r r', Hd (2 * ((prog (p ++ [.keep])).length + 1) + 1 + M) (build (prog (p ++ [.keep]) ++ [e]) b U)
        (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if bit p then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨t₀, ts, st, h, s, hp⟩ := switch_keep p []
  obtain ⟨r, r', h1, h2⟩ := build_read h hp (pure_prog _) pure_e b U
  exact ⟨_, r, r', h1, h2⟩

/-- The same for programs that mix `keep`, `flip`, `clear` and store–wait–load. -/
theorem mixed_unit (p : List ParityLoad.Ins) (b U : Term) :
    ∃ M r r', Hd (2 * ((ParityLoad.mtape p ++ blk .keep).length + 1) + 1 + M)
        (build (ParityLoad.mtape p ++ blk .keep ++ [e]) b U) (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if ParityLoad.mbit false p then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨ts, st, h, s, hp⟩ := ParityLoad.mixed_keep [] p
  have hw : ∀ c ∈ ParityLoad.mtape p ++ blk .keep, PureS c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ParityLoad.pure_mtape p c h
    · exact pure_blk .keep c h
  obtain ⟨r, r', h1, h2⟩ := build_read h hp hw pure_e b U
  exact ⟨_, r, r', h1, h2⟩

/-- A head run through `S`-headed terms to a term with head `K` is the first arrival of `K`. -/
theorem firstK_of_hd {n : Nat} {t v : Term} (h : Hd n t v) (hv : hdK v = true) : FirstK t n := by
  obtain ⟨h1, h2⟩ := h.iter
  refine ⟨⟨v, h1, hv⟩, fun k hk => ?_⟩
  obtain ⟨u, hu, hs⟩ := h2 k hk
  exact ⟨u, hu, hdK_of_hdS hs⟩

/-- **With `K` at the end of the tape.**  The head reaches `e K` after some `N` steps, all terms before having head `S`, and
`K` first comes to the head exactly `29` steps later if the bit of `p` is `1`, and `18` if it is `0`. -/
theorem switch_unit_K (p : List Op) (b : Term) :
    ∃ N r, Hd N (build (prog (p ++ [.keep]) ++ [e]) b K) (List.foldl Term.app (e ⬝ K) r) ∧
      FirstK (build (prog (p ++ [.keep]) ++ [e]) b K) (N + if bit p then 29 else 18) := by
  obtain ⟨M, r, r', h1, h2⟩ := switch_unit p b K
  exact ⟨_, r, h1, firstK_of_hd (h1.trans h2) (hdK_foldl r' rfl)⟩

theorem flips_replicate : ∀ n : Nat, flips (List.replicate n .flip) = n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, flips, flips_replicate n]

theorem bit_flips (n : Nat) : bit (List.replicate n .flip) = decide (n % 2 = 1) := by
  rw [bit_noclear _ (fun h => by cases (List.mem_replicate.mp h).2), flips_replicate]

/-- `n` flips show `n mod 2`. -/
theorem flips_unit (n : Nat) (b U : Term) :
    ∃ N r r', Hd N (build (prog (List.replicate n .flip ++ [.keep]) ++ [e]) b U) (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if n % 2 = 1 then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨M, r, r', h1, h2⟩ := switch_unit (List.replicate n .flip) b U
  rw [bit_flips] at h2
  exact ⟨_, r, r', h1, by simpa only [decide_eq_true_eq] using h2⟩

end UnitNum
