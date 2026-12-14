import Ski.Fold
open Term HnfS

/-!
# A numeral that carries a running result, in pure S (UNIV-P4-FEEDBACK §67)

Notes: `notes/UNIV-P4-FEEDBACK.md` §67, `notes/checks/univ/fb72_unit.py`.

**Setting.**  Plain head reduction (`Ski.Fuel.step?`) of concrete terms.  `Hd n t t'` of `ParityStack`: `n` head steps
lead from `t` to `t'`, and every term before `t'` has head `S`.  `FirstK t N` of `ParityReader`: `K` first comes to the head
at step `N`; there is at most one such `N` (`firstK_uniq`).

**The unit** is `unit N g = S (S N g)`, with (`unit_rule`) `unit N g B A →² N A (g A) (B A)`: the stale argument `B` is
passed over, the running result goes from `A` to `g A`, and the rest `N` is ready for the next turn.  `num gs Z` nests the
units of the list `gs`, first one outermost, on a base `Z`.  The unit is the letter of `Fold`: `unit N g = Fold.node N g`, and
`unit_rule` is `Fold.node_rule`.  The two files differ in the place of the rest: in `num` it is the first place `N`, in a
register of `Fold` the second place `g`.

**Building.**  `N`, `g`, `Z`, `A`, `B`, `U` and all further arguments are any terms unless said otherwise.
* `law`: `num [g₁, …, gₙ] Z B A r` arrives in exactly `2 n` head steps at `Z` applied to the last two results, to one
  leftover per unit, and to `r`.  The last result is `gₙ (⋯ (g₁ A))`, the nested tape of the word `gₙ ⋯ g₁` with `A` at its
  end (`acc_eq`); the one before it is the result without `gₙ` (`prev_concat`); the leftovers are listed by `left`.
  `law_replicate`: `n` equal units give `g (⋯ (g A))`, `n` times.

**Building a program of the parity reader and reading it.**
* `start`: with the base `S Rdr`, the term `build w B U` (the units of `w` from last to first, then `B` and `U`) arrives in
  exactly `2 n + 1` steps at the parity reader on the tape of `w` with `U` at its end, `n` the length of `w`.
* `switch_unit_K`, the read-out theorem.  For a program `p` of `ParitySwitch` let `N` be the step at which `K` first comes to
  the head of `build (p keep) B K`.  Then `build (p keep e) B K` is at `e K` after `N + 2` steps (the `2` is the one more
  unit), and `K` first comes to its head at step `N + 2 + 29` if the bit of `p` is `1`, and `N + 2 + 18` if it is `0`.
  `mixed_unit_K`: the same for the programs of `ParityLoad` that mix in store, wait and load.  `flips_unit_K`: `n` flips
  show `n mod 2`.  The step `N` has to be named: the head can be at `e K` again later (computed).
* `switch_unit`, `mixed_unit`, `flips_unit`: the same for every end `U`.  The step at which `e U` is reached is given by the
  run of the reader on `p keep` (unique by `Run.det`), and `29` or `18` steps later `U` is at the head.  If the head of `U` is
  not `S`, this is the first arrival of `U`.  For `U` with head `S` it need not be, and then the two numbers need not tell
  the bit: for `U = S` and bit `1` the second part holds with both (`ambiguous_S`).  Other ends with head `S` are not treated.

**Building a nest of units and running it.**  For suitable cells the result is again a nest of terms `S (S t y)`.  The base
`starter G a = S (E G a)` runs it: `starter G a s R →⁶ R (G R) (a R) ⋯` (`starter_rule`).
* `makes_reg`: for every register `reg T Y w` of `Fold` there is a numeral that builds it from `Y`, in exactly `2` head steps
  per cell, `2 (n + 1)` cells for `n` letters, and hands it to the base, as second argument.
* `fold_unit`: with the base `starter G (code k)` the automaton of `Fold` then runs over the register `R` just built.  The
  base hands over `R (G R) (code k R) ⋯`, and two steps later the first handler is at the head with state `k` on top.  In
  all, `4 n + 12 + costs k w` steps lead to `T` with the state after `w` on top.
* `count_unit`: if all `n` letters offer `p - 1`, then from state `0` the run ends in state `(p - n mod p) mod p`
  (`Fold.lab`), which determines `n mod p` (`Fold.lab_inj`), after exactly `12 + 18 n - 3 ⌈n / p⌉` steps, for every `p ≥ 1`.  `count_unit_K`: for `T = K` this is the first arrival of `K`.
* `down_unit`: a countdown.  A numeral with `2 m` units builds `m` nested units `S (S (S S) y)` on `Y`, and the base
  `starter G a` runs them, in `4` steps each: `Y` is at the head after exactly `8 m + 6` steps.  `down_unit_K`: for `Y = K`
  this is the first arrival of `K`.
In `fold_unit` and `count_unit` (in `down_unit`), if the head of `T` (of `Y`) is not `S`, this is its first arrival; otherwise
it need not be (compare `Fold.not_first`).

**Purity.**  The numeral is pure S if its codes and its base are (`pure_num`), so for pure `w` and `B` the term `build w B U`
is a pure-S term applied to the end `U` of the tape (`pure_build`).  The end `U` is copied into the further arguments of the
reader (the leftovers), so for `U = K` the tail of the reader is not pure, and the theorems `switch_keep_hr` and
`mixed_keep_hr`, which ask for a pure tail, do not apply.  They are not needed: the reader reads these programs with the
empty tail, and a head run carries any further arguments along (`Hd.apps`).  So nothing is asked of `U`, `B` or the leftovers.
The numeral of `fold_unit` is pure S if `T`, `G` and the idle terms are (`pure_regNum`); in `count_unit_K` the marker `K` is
in the numeral.  The numeral of `down_unit` is pure S if `G` and `a` are (`pure_downNum`).

**What this is not.**  The units are given; no machine here makes them, and a numeral has two units for each letter or
step of the nest it builds (and two for the end of a register).  What is proved is two rounds, the second run on what the
first has built.  No third round is proved, and no iteration is claimed.  A cell is applied to what is built so far, so in a
nest of terms `S (S t y)` built in this way the rest is in the second place, never in the first, which is the place of the
rest in `num`.  Nothing here says anything about universality.
-/

namespace UnitNum
open S10 ParityReader ParitySwitch ParityStack

/-! ## The unit -/

/-- `unit N g = S (S N g)`, the letter `Fold.node N g`. -/
def unit (N g : Term) : Term := S ⬝ (S ⬝ N ⬝ g)

/-- **The unit** (`Fold.node_rule`).  The stale `b` is passed over, the running result goes from `a` to `g a`. -/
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

/-- The leftovers `b A₀, A₀ A₁, …, Aₙ₋₂ Aₙ₋₁`, listed last first; `A₀ = a`, and `Aᵢ` is the result after `i` units. -/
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

/-- A word read by the reader with the empty tail: the same on `build`, for every end `U`. -/
theorem build_run {w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run [] w t₀ ts st) (hw : ∀ d ∈ w, PureS d)
    (b U : Term) : ∃ r, Hd (2 * w.length + 1 + (t₀ + ts.sum)) (build w b U) (List.foldl Term.app U r) := by
  obtain ⟨q, h0⟩ := start w b U
  have h1 := h.terms (fun v hv => absurd hv (List.not_mem_nil)) hw U
  have e1 := (Hd.of_iter h1.1 h1.2).apps q
  simp only [List.foldl_cons, List.foldl_nil, ← List.foldl_append] at e1
  exact ⟨_, h0.trans e1⟩

/-- The same with one more cell `c`. -/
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

/-! ## First arrivals of `K` -/

/-- `K` first comes to the head at one step only. -/
theorem firstK_uniq {t : Term} {a b : Nat} (h : FirstK t a) (h' : FirstK t b) : a = b := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · obtain ⟨v, hv, hk⟩ := h.1
    obtain ⟨u, hu, hk'⟩ := h'.2 a l
    rw [hv] at hu; cases hu; rw [hk] at hk'; cases hk'
  · exact l
  · obtain ⟨v, hv, hk⟩ := h'.1
    obtain ⟨u, hu, hk'⟩ := h.2 b l
    rw [hv] at hu; cases hu; rw [hk] at hk'; cases hk'

/-- A head run through `S`-headed terms to a term with head `K` is the first arrival of `K`. -/
theorem firstK_of_hd {n : Nat} {t v : Term} (h : Hd n t v) (hv : hdK v = true) : FirstK t n := by
  obtain ⟨h1, h2⟩ := h.iter
  refine ⟨⟨v, h1, hv⟩, fun k hk => ?_⟩
  obtain ⟨u, hu, hs⟩ := h2 k hk
  exact ⟨u, hu, hdK_of_hdS hs⟩

/-- `build_run` and `build_read` with `K` at the end of the tape, as first arrivals. -/
theorem build_K {w st s : List Term} {t₀ g : Nat} {ts : List Nat} {c : Term} (h : Run [] w t₀ ts st)
    (hc : ReadsW st [c] [g] s) (hw : ∀ d ∈ w, PureS d) (hp : PureS c) (b : Term) :
    ∃ N r, FirstK (build w b K) N ∧ Hd (N + 2) (build (w ++ [c]) b K) (List.foldl Term.app (c ⬝ K) r) ∧
      FirstK (build (w ++ [c]) b K) (N + 2 + g) := by
  obtain ⟨r₀, h0⟩ := build_run h hw b K
  obtain ⟨r, r', h1, h2⟩ := build_read h hc hw hp b K
  have h1' := h1.cast (m := 2 * w.length + 1 + (t₀ + ts.sum) + 2) (by omega)
  exact ⟨_, r, firstK_of_hd h0 (hdK_foldl r₀ rfl), h1', firstK_of_hd (h1'.trans h2) (hdK_foldl r' rfl)⟩

/-! ## The switch -/

/-- **A numeral that builds a program and reads out its bit.**  `N` is the first arrival of `K` without the cell `e`.  With
it, `e K` is reached at step `N + 2`, and `K` first comes to the head `29` steps later if the bit of `p` is `1`, and `18` steps
later if it is `0`. -/
theorem switch_unit_K (p : List Op) (b : Term) :
    ∃ N r, FirstK (build (prog (p ++ [.keep])) b K) N ∧
      Hd (N + 2) (build (prog (p ++ [.keep]) ++ [e]) b K) (List.foldl Term.app (e ⬝ K) r) ∧
      FirstK (build (prog (p ++ [.keep]) ++ [e]) b K) (N + 2 + if bit p then 29 else 18) := by
  obtain ⟨t₀, ts, st, h, s, hp⟩ := switch_keep p []
  exact build_K h hp (pure_prog _) pure_e b

/-- **The same for every end `U`.**  The step at which `e U` is reached is given by the run of the reader on `p keep`.  If the
head of `U` is not `S`, the second part ends at the first arrival of `U`; for `U` with head `S` see `ambiguous_S`. -/
theorem switch_unit (p : List Op) (b U : Term) :
    ∃ t₀ ts st, Run [] (prog (p ++ [.keep])) t₀ ts st ∧ ∃ r r',
      Hd (2 * ((prog (p ++ [.keep])).length + 1) + 1 + (t₀ + ts.sum)) (build (prog (p ++ [.keep]) ++ [e]) b U)
        (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if bit p then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨t₀, ts, st, h, s, hp⟩ := switch_keep p []
  exact ⟨_, _, _, h, build_read h hp (pure_prog _) pure_e b U⟩

theorem pure_mixed (p : List ParityLoad.Ins) : ∀ c ∈ ParityLoad.mtape p ++ blk .keep, PureS c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ParityLoad.pure_mtape p c h
  · exact pure_blk .keep c h

/-- `switch_unit_K` for programs that mix `keep`, `flip`, `clear` and store–wait–load. -/
theorem mixed_unit_K (p : List ParityLoad.Ins) (b : Term) :
    ∃ N r, FirstK (build (ParityLoad.mtape p ++ blk .keep) b K) N ∧
      Hd (N + 2) (build (ParityLoad.mtape p ++ blk .keep ++ [e]) b K) (List.foldl Term.app (e ⬝ K) r) ∧
      FirstK (build (ParityLoad.mtape p ++ blk .keep ++ [e]) b K)
        (N + 2 + if ParityLoad.mbit false p then 29 else 18) := by
  obtain ⟨ts, st, h, s, hp⟩ := ParityLoad.mixed_keep [] p
  exact build_K h hp (pure_mixed p) pure_e b

/-- `switch_unit` for the same programs; the reader takes `18` steps to the first cell. -/
theorem mixed_unit (p : List ParityLoad.Ins) (b U : Term) :
    ∃ ts st, Run [] (ParityLoad.mtape p ++ blk .keep) 18 ts st ∧ ∃ r r',
      Hd (2 * ((ParityLoad.mtape p ++ blk .keep).length + 1) + 1 + (18 + ts.sum))
        (build (ParityLoad.mtape p ++ blk .keep ++ [e]) b U) (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if ParityLoad.mbit false p then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  obtain ⟨ts, st, h, s, hp⟩ := ParityLoad.mixed_keep [] p
  exact ⟨_, _, h, build_read h hp (pure_mixed p) pure_e b U⟩

theorem flips_replicate : ∀ n : Nat, flips (List.replicate n .flip) = n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, flips, flips_replicate n]

theorem bit_flips (n : Nat) : bit (List.replicate n .flip) = decide (n % 2 = 1) := by
  rw [bit_noclear _ (fun h => by cases (List.mem_replicate.mp h).2), flips_replicate]

/-- **`n` flips show `n mod 2`**, with `K` at the end of the tape. -/
theorem flips_unit_K (n : Nat) (b : Term) :
    ∃ N r, FirstK (build (prog (List.replicate n .flip ++ [.keep])) b K) N ∧
      Hd (N + 2) (build (prog (List.replicate n .flip ++ [.keep]) ++ [e]) b K) (List.foldl Term.app (e ⬝ K) r) ∧
      FirstK (build (prog (List.replicate n .flip ++ [.keep]) ++ [e]) b K) (N + 2 + if n % 2 = 1 then 29 else 18) := by
  have h := switch_unit_K (List.replicate n .flip) b
  rw [bit_flips] at h
  simpa only [decide_eq_true_eq] using h

/-- The same for every end `U`, with the caveat of `switch_unit` for `U` with head `S`. -/
theorem flips_unit (n : Nat) (b U : Term) :
    ∃ t₀ ts st, Run [] (prog (List.replicate n .flip ++ [.keep])) t₀ ts st ∧ ∃ r r',
      Hd (2 * ((prog (List.replicate n .flip ++ [.keep])).length + 1) + 1 + (t₀ + ts.sum))
        (build (prog (List.replicate n .flip ++ [.keep]) ++ [e]) b U) (List.foldl Term.app (e ⬝ U) r) ∧
      Hd (if n % 2 = 1 then 29 else 18) (List.foldl Term.app (e ⬝ U) r) (List.foldl Term.app U r') := by
  have h := switch_unit (List.replicate n .flip) b U
  rw [bit_flips] at h
  simpa only [decide_eq_true_eq] using h

/-! ## Ends with head `S` -/

theorem hdS_form : ∀ t : Term, hdS t = true → ∃ r, t = List.foldl Term.app S r
  | S, _ => ⟨[], rfl⟩
  | K, h => by simp [hdS] at h
  | I, h => by simp [hdS] at h
  | .app f x, h => by
    obtain ⟨r, hr⟩ := hdS_form f h
    exact ⟨r ++ [x], by rw [List.foldl_append, ← hr]; rfl⟩

theorem hd_prefix {n : Nat} {a b : Term} (h : Hd n a b) : ∀ m, m < n → ∃ v, Hd m a v ∧ hdS v = true := by
  induction h with
  | refl _ => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | step h1 h2 _ ih =>
    intro m hm
    cases m with
    | zero => exact ⟨_, .refl _, h2⟩
    | succ m =>
      obtain ⟨v, hv, hs⟩ := ih m (Nat.lt_of_succ_lt_succ hm)
      exact ⟨v, .step h1 h2 hv, hs⟩

/-- **With the end `S`, arrival after `18` steps does not show that the bit is `0`**: if it is `1`, then from the same term `e S ⋯` the end `S` is at the head
after `29` and also after `18` steps. -/
theorem ambiguous_S (p : List Op) (hp : bit p = true) (b : Term) :
    ∃ t₀ ts st, Run [] (prog (p ++ [.keep])) t₀ ts st ∧ ∃ r r' r'',
      Hd (2 * ((prog (p ++ [.keep])).length + 1) + 1 + (t₀ + ts.sum)) (build (prog (p ++ [.keep]) ++ [e]) b S)
        (List.foldl Term.app (e ⬝ S) r) ∧
      Hd 29 (List.foldl Term.app (e ⬝ S) r) (List.foldl Term.app S r') ∧
      Hd 18 (List.foldl Term.app (e ⬝ S) r) (List.foldl Term.app S r'') := by
  obtain ⟨t₀, ts, st, h, r, r', h1, h2⟩ := switch_unit p b S
  rw [hp] at h2
  obtain ⟨v, hv, hs⟩ := hd_prefix h2 18 (by decide)
  obtain ⟨r'', rfl⟩ := hdS_form v hs
  exact ⟨t₀, ts, st, h, r, r', r'', h1, h2, hv⟩

/-! ## Running what was built -/

/-- The unit is the letter of `Fold`. -/
theorem unit_eq_node (N g : Term) : unit N g = Fold.node N g := rfl

/-- The base that runs the result on two arguments. -/
def starter (G a : Term) : Term := S ⬝ (Fold.E G ⬝ a)

/-- **The base.**  The result `R` comes to the head; its second argument is `a R`. -/
theorem starter_rule (G a s R : Term) :
    Hd 6 (starter G a ⬝ s ⬝ R) (R ⬝ (G ⬝ R) ⬝ (a ⬝ R) ⬝ (G ⬝ R ⬝ (R ⬝ (G ⬝ R)) ⬝ (a ⬝ R)) ⬝ (s ⬝ R)) := .of_runH rfl

/-- A numeral builds the tape of `w` on `Y` and hands it to the base, as second argument. -/
theorem makes (Z : Term) (w : List Term) (b Y : Term) :
    ∃ s l, Hd (2 * w.length) (num w.reverse Z ⬝ b ⬝ Y) (List.foldl Term.app (Z ⬝ s ⬝ tape w Y) l) := by
  have h := law Z w.reverse b Y []
  rw [acc_eq, List.reverse_reverse, List.length_reverse] at h
  exact ⟨_, _, h⟩

/-- The same with the base `starter G a`: the tape is run on `G R` and `a R`, `R` the tape. -/
theorem makes_starts (G a : Term) (w : List Term) (b Y : Term) :
    ∃ l, Hd (2 * w.length + 6) (num w.reverse (starter G a) ⬝ b ⬝ Y)
      (List.foldl Term.app (tape w Y ⬝ (G ⬝ tape w Y) ⬝ (a ⬝ tape w Y)) l) := by
  obtain ⟨s, l, h⟩ := makes (starter G a) w b Y
  exact ⟨_ :: _ :: l, h.trans ((starter_rule G a s (tape w Y)).apps l)⟩

/-! ## A register of `Fold`, built and run -/

/-- The cells of a register: two for each letter, and two for the end. -/
def regCells (T : Term) : List Fold.Letter → List Term
  | [] => [S, S ⬝ T]
  | (m, Z) :: w => S :: (S ⬝ Fold.handler m Z) :: regCells T w

theorem regCells_length (T : Term) : ∀ w, (regCells T w).length = 2 * (w.length + 1)
  | [] => rfl
  | (m, Z) :: w => by simp only [regCells, List.length_cons, regCells_length T w]; omega

/-- A register is a nested tape with `Y` at its end. -/
theorem reg_tape (T Y : Term) : ∀ w, Fold.reg T Y w = tape (regCells T w) Y
  | [] => rfl
  | (m, Z) :: w => by simp only [Fold.reg, regCells, tape, Fold.node, reg_tape T Y w]

/-- The numeral that builds the register of `w` with end handler `T`, on the base `Z`. -/
def regNum (T : Term) (w : List Fold.Letter) (Z : Term) : Term := num (regCells T w).reverse Z

/-- **A numeral builds any register of `Fold`**, in exactly two head steps per cell, and hands it to the base. -/
theorem makes_reg (Z T Y b : Term) (w : List Fold.Letter) :
    ∃ s l, Hd (2 * (2 * (w.length + 1))) (regNum T w Z ⬝ b ⬝ Y) (List.foldl Term.app (Z ⬝ s ⬝ Fold.reg T Y w) l) := by
  obtain ⟨s, l, h⟩ := makes Z (regCells T w) b Y
  rw [← reg_tape, regCells_length] at h
  exact ⟨s, l, h⟩

/-- **Built, then run.**  The numeral builds the register, the base starts the automaton of `Fold` on it in state `k`, and
the run arrives at `T` with the state after `w` on top. -/
theorem fold_unit (T Y G b : Term) (k : Nat) (w : List Fold.Letter) :
    ∃ v, Hd (4 * w.length + 12 + Fold.costs k w) (regNum T w (starter G (Fold.code k)) ⬝ b ⬝ Y) v ∧
      Fold.At (Fold.run k w) T Y v := by
  obtain ⟨l, h⟩ := makes_starts G (Fold.code k) (regCells T w) b Y
  rw [← reg_tape, regCells_length] at h
  have h1 := (Fold.node_rule (Fold.hnd T w) (Fold.rst T Y w) (G ⬝ Fold.reg T Y w) (Fold.code k ⬝ Fold.reg T Y w)).apps l
  rw [← Fold.reg_eq] at h1
  obtain ⟨v, h2, ha⟩ := Fold.word T Y w (k := k) ⟨Fold.reg T Y w, _ :: l, rfl⟩
  exact ⟨v, ((h.trans h1).trans h2).cast (by omega), ha⟩

/-- **Built, then counted modulo `p = q + 1`.**  For `n` letters that offer `q`, the run from state `0` over the register just
built arrives at `T` with the code of `(p - n mod p) mod p` (`Fold.lab`) on top, in exactly `12 + 18 n - 3 ⌈n / p⌉` head steps from the numeral. -/
theorem count_unit (T Y G b : Term) (q : Nat) (w : List Fold.Letter) (h : ∀ l ∈ w, l.1 = q) :
    ∃ N v, Hd N (regNum T w (starter G (Fold.code 0)) ⬝ b ⬝ Y) v ∧
      Fold.At (Fold.lab (q + 1) (w.length % (q + 1))) T Y v ∧
      N + 3 * ((w.length + q) / (q + 1)) = 12 + 18 * w.length := by
  obtain ⟨v, h1, ha⟩ := fold_unit T Y G b 0 w
  rw [Fold.mod_p_zero q w h] at ha
  have h2 := Fold.mod_p_cost q w h
  exact ⟨_, v, h1, ha, by omega⟩

/-- The same with `K` as the handler of the end: the arrival is the first arrival of `K`. -/
theorem count_unit_K (Y G b : Term) (q : Nat) (w : List Fold.Letter) (h : ∀ l ∈ w, l.1 = q) :
    ∃ N v, FirstK (regNum K w (starter G (Fold.code 0)) ⬝ b ⬝ Y) N ∧
      Hd N (regNum K w (starter G (Fold.code 0)) ⬝ b ⬝ Y) v ∧
      Fold.At (Fold.lab (q + 1) (w.length % (q + 1))) K Y v ∧
      N + 3 * ((w.length + q) / (q + 1)) = 12 + 18 * w.length := by
  obtain ⟨N, v, h1, ha, hN⟩ := count_unit K Y G b q w h
  refine ⟨N, v, firstK_of_hd h1 ?_, h1, ha, hN⟩
  obtain ⟨u, r, rfl⟩ := ha
  exact hdK_foldl r rfl

theorem pure_starter {G a : Term} (hG : PureS G) (ha : PureS a) : PureS (starter G a) :=
  .app .S (.app (.app .S (.app (.app .S (.app .S (.app .S .S))) hG)) ha)

theorem pure_regCells {T : Term} (hT : PureS T) : ∀ {w : List Fold.Letter}, (∀ l ∈ w, PureS l.2) →
    ∀ c ∈ regCells T w, PureS c
  | [], _, c, hc => by
    simp only [regCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .S
    · exact .app .S hT
  | (m, Z) :: w, h, c, hc => by
    simp only [regCells, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact .S
    · exact .app .S (.app .S (.app .S (.app (Fold.pure_code (m + 1)) (h _ (List.mem_cons_self ..)))))
    · exact pure_regCells hT (fun l hl => h l (List.mem_cons_of_mem _ hl)) c hc

/-- The numeral of `fold_unit` is pure S if `T`, `G` and the idle terms are. -/
theorem pure_regNum {T G : Term} (hT : PureS T) (hG : PureS G) (k : Nat) {w : List Fold.Letter}
    (h : ∀ l ∈ w, PureS l.2) : PureS (regNum T w (starter G (Fold.code k))) :=
  pure_num (pure_starter hG (Fold.pure_code k)) fun c hc => pure_regCells hT h c (List.mem_reverse.mp hc)

/-! ## A countdown, built and run -/

/-- The cells of `m` nested units `S (S (S S) y)`. -/
def downCells : Nat → List Term
  | 0 => []
  | m + 1 => S :: (S ⬝ (S ⬝ S)) :: downCells m

theorem downCells_length : ∀ m, (downCells m).length = 2 * m
  | 0 => rfl
  | m + 1 => by simp only [downCells, List.length_cons, downCells_length m]; omega

/-- One turn of the countdown: the rest `y` of the nest comes to the head. -/
theorem down (y b a : Term) :
    Hd 4 (unit (S ⬝ S) y ⬝ b ⬝ a) (y ⬝ a ⬝ (b ⬝ a) ⬝ (a ⬝ (y ⬝ a) ⬝ (b ⬝ a))) := .of_runH rfl

/-- The nest runs down to its end `Y`, in four head steps a turn. -/
theorem downs (Y : Term) : ∀ (m : Nat) (b a : Term) (r : List Term), ∃ b' a' r',
    Hd (4 * m) (List.foldl Term.app (tape (downCells m) Y ⬝ b ⬝ a) r) (List.foldl Term.app (Y ⬝ b' ⬝ a') r')
  | 0, b, a, r => ⟨b, a, r, .refl _⟩
  | m + 1, b, a, r => by
    have h1 := (down (tape (downCells m) Y) b a).apps r
    obtain ⟨b', a', r', h2⟩ := downs Y m a (b ⬝ a) ((a ⬝ (tape (downCells m) Y ⬝ a) ⬝ (b ⬝ a)) :: r)
    exact ⟨b', a', r', (h1.trans h2).cast (by omega)⟩

/-- The numeral that builds the nest of `m` units and runs it. -/
def downNum (m : Nat) (G a : Term) : Term := num (downCells m).reverse (starter G a)

/-- **Built, then counted down**: `4 m` steps to build the nest, `6` to start it, `4 m` to run it. -/
theorem down_unit (m : Nat) (G a b Y : Term) :
    ∃ b' a' r, Hd (8 * m + 6) (downNum m G a ⬝ b ⬝ Y) (List.foldl Term.app (Y ⬝ b' ⬝ a') r) := by
  obtain ⟨l, h⟩ := makes_starts G a (downCells m) b Y
  rw [downCells_length] at h
  obtain ⟨b', a', r, h'⟩ := downs Y m _ _ l
  exact ⟨b', a', r, (h.trans h').cast (by omega)⟩

/-- With `K` at the end of the nest, `K` first comes to the head at step `8 m + 6`. -/
theorem down_unit_K (m : Nat) (G a b : Term) : FirstK (downNum m G a ⬝ b ⬝ K) (8 * m + 6) := by
  obtain ⟨b', a', r, h⟩ := down_unit m G a b K
  exact firstK_of_hd h (hdK_foldl r rfl)

theorem pure_downCells : ∀ m, ∀ c ∈ downCells m, PureS c
  | 0, _, h => by simp [downCells] at h
  | m + 1, c, h => by
    simp only [downCells, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact .S
    · exact .app .S (.app .S .S)
    · exact pure_downCells m c h

theorem pure_downNum (m : Nat) {G a : Term} (hG : PureS G) (ha : PureS a) : PureS (downNum m G a) :=
  pure_num (pure_starter hG ha) fun c hc => pure_downCells m c (List.mem_reverse.mp hc)

end UnitNum
