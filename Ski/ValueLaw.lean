import Ski.CcHalve
open Term
open SteeredLoop (on)

/-!
# ValueLaw: time is conserved: no fixed pure-S caller doubles or triples a compact count whose base it does not control

SCOPE.  For the compact borrow counter of format 1 (`Cc ds W`, places over `S R`, state `Y (Q X)`), no fixed pure-S
caller (a context with any number of copies of the count) brings, for every count of value `n ≥ 1` and every base
`W`, the state `Y (Q (Cc ds' W))` of a count of value `2n`, `2n + 1`, `3n`, `3n + 1` or `3n + 2` to the head (at any
time, under any trailing arguments, for any place list `ds'`), if the caller must work for a base `W` it does not
control.  The base `K` is enough; a design that fixes its own place list for each `n` is refuted at base `K` as well.
The law behind this (`conserve`): with `K` marking the copies of the count, the time at which a state is reached plus
that state's exact remaining running time equals the time at which the context first fires a copy plus the count's
exact running time; since a count runs at least 14 steps per unit of value and a unary count of value `n` runs
exactly `14 n`, the values a fixed context can reach from the unary count of value `n` are at most `n + P`, with `P` fixed by the context (from a general place list the proved bound is `1.5 n + P`), and every
constant shift `n ↦ n + P` is reached.  The hypothesis a design must break is the uncontrolled base: the law needs
the run to end at a stuck base, so the caller must choose a base that gives control back.

EXACT TIMES.  `work ds = costd 14 (rds ds)`, and `work ds + 7 |ds| = 21 · val ds` (`work_eq`), so
`14 · val ds ≤ work ds` (`work_ge`).  From the state `Y (Q (Cc ds W))`, anything behind, `W` is at the head after
exactly `work ds + 11` head steps (`state_to_base`); from the fired count `Cc (k :: ds) W`, after exactly
`work (k :: ds)` (`fired_to_base_exact`).  Closed kernel pins on the `S`-headed head run `runH`: the base `K` is at
the head after exactly 14, 25, 35, 46 and 28 steps from `Cc [0] K`, `Y (Q (Cc [0] K))`, `Cc [1] K`,
`Y (Q (Cc [1] K))` and `Cc [0, 0] K` (`pin_*`), and the run stops there (`pin_*_stop`).

THE LAW.  `conserve`, in words: in ANY term `m` in which `K` marks the copies of the count `Cc (k :: ds) K`, if the
real run has the state of `Cc ds' K` at the head at time `c`, then the marked run of `m` is `K`-headed at some time
`j`, and `c + work ds' + 11 = j + work (k :: ds)`: time already spent plus work still to do is conserved.  The time
`j` depends only on `m` (`marked_time_unique`).  `bound`: `14 · val ds' + 7 |ds| + c + 11 ≤ j + 21 · val ds`.

THE REFUTATIONS.  `Ctx1` is a pure-S context with ONE hole (any number of copies of the count); the state under any
pure caller with pure trailing arguments is a filled `Ctx1` (`state_is_fill1`, with `on_fill`).  `no_growth`: for
every `C : Ctx1` and every `f` with `f n − n` unbounded, not for all `ds`, `W` with `val ds ≥ 1` is the state of a
count of value `f (val ds)` at the head of the run of `C[Cc ds W]`; refuted with the base `K` and the lists
`replicate n 0`.  Corollaries `no_double`, `no_double1`, `no_triple`, `no_triple1`, `no_triple2`.  `no_growth_rep`:
a design that fixes its own lists `rep n` of value `n` (base `K`) is refuted when `2 f n − 3 n` is unbounded:
`no_double_rep`, `no_triple_rep`.

SHARPNESS.  `shift_uniform`: for every fixed place list `p`, ONE context has the state of `Cc (p ++ ds) W` (value
`val p + val ds`) at the head at time 0, for every count and every base; `shift_reached` is the weak form (the
context chosen after `ds` and `W`).  `growth_one`: one context reaches the value `n + 1` for every count and every
base, so the refuted specification is satisfiable for bounded growth and "f n − n unbounded" cannot be weakened to
"f n ≠ n".  Growth that is bounded but not constant (for example `n + (n mod 2)`) is neither refuted nor shown
reached.

NOT COVERED.  A base the design chooses (the results refute base-agnostic subroutines, not designs; whether a
returning base can double is open); pure bases (with a pure-S base the run need not end, and the time argument does
not apply; the transfer from a pure base to `K` is not proved); starting terms with run-time trailing arguments (a
state reached inside a run carries history-dependent arguments, which are not a fixed context); targets nested under
a design's own caller (only the state `Y (Q X')` at the head is covered); format 2 (`Y (Q (M X))`); for a design's
own representation the bound is only `2 f(n) ≤ 3n + P`, not `n + P`.

RELATION TO `CcHalve`.  Same scope: a fixed pure-S caller that must work for a base it does not control, format 1.
Different hypotheses: `CcHalve.sealed` needs `NoReturn` (the fired count never gives control back) and reads
`I`-headed outcomes; `conserve` needs a stuck base (`K`) and the exact running times, and reads the `S`-headed state.
Shared from `CcHalve`: `hd`, `hd_on`, `hdK_on`, `hd_cmp`, `Cc_hdS`, `isPure`, `pure_of`, `pure_Y`, `pure_Q`.
No claim about universality.

AFTER REVIEW (statement fidelity, mechanical check, hand check of every proof).  Every declaration elaborates with no
`sorry` and no `native_decide`; axioms are `propext` and `Quot.sound` at most; no `Classical.choice`; every `omega`
closes a linear goal or `False` from linear hypotheses.  The exact times were recounted by hand from `descend_c`,
`borrow_c` and `zero_calls` and pinned independently by the kernel on the S-headed head run: the K base is at the
head after exactly 14, 25, 35, 46 and 28 steps from `Cc [0] K`, `Y (Q (Cc [0] K))`, `Cc [1] K`, `Y (Q (Cc [1] K))`
and `Cc [0, 0] K`, and not one step earlier.  Negative controls reject: conservation with 10 or 12 in place of 11,
the pins one step early, the successor (f n = n + 1) for `no_growth`, and f n = ⌊3n/2⌋ for `no_growth_rep`.  The
refuted specification is satisfiable for bounded growth (`growth_one`: one context reaches value n + 1 for every
count and base), so the refutations are not vacuous.  `conserve` covers every order of the state's time and the first
firing; a copy of the count must fire before the run ends.  The proof needs neither a preimage lemma nor the
by-inspection claim that no other state is at the head inside a segment: the target may be any head term of the form
`Y (Q (Cc ds' K))`.  SCOPE: the theorems refute a fixed pure-S caller that must work for a base `W` it does not
control; the base `K` (a stuck atom, not pure S) is enough.  A caller that chooses its own base, one that is required
to work only for pure-S bases, one that starts from a state carrying run-time trailing arguments, or one that targets
the state under its own caller is not covered.  For a design's own place lists the bound is 1.5 n + P, not n + P.
Only format 1 is covered.  `shift_uniform`, `growth_one`, `state_is_fill1`, `on_fill` and the closed pins were
contributed by the review and have had no second reading.
-/

namespace ValueLaw
open ParityStack (Hd runH)
open ParityReader (hdS hdK)
open BorrowCounter
open CompactCounter
open SelfStop (er)
open FirstCall (lockstep hd_det hd_mid)
open CcHalve (hd hd_on hdK_on Cc_hdS isPure pure_of pure_Y pure_Q)

/-! ## Heads -/

theorem hdS_of_hdK : ∀ {t : Term}, hd t = K → hdS t = false
  | .K, _ => rfl
  | .app f _, h => hdS_of_hdK (t := f) h

theorem hdS_of_hdK' : ∀ {t : Term}, hdK t = true → hdS t = false
  | t, h => by
    cases hs : hdS t
    · rfl
    · rw [ParityReader.hdK_of_hdS hs] at h; cases h

/-- the image of a term is `K`-headed only if the count is `K`-headed -/
theorem hd_er (t : Term) : ∀ {x : Term}, hd (er t I x) = K → hd t = K
  | .S, h => by cases h
  | .K, h => h
  | .I, h => by cases h
  | .app f _, h => hd_er t (x := f) h

/-! ## Exact times to the base -/

/-- the steps of all borrow rounds of a count -/
def work (ds : List Nat) : Nat := costd 14 (rds ds)

theorem work_eq (ds : List Nat) : work ds + 7 * ds.length = 21 * val ds := rds_cost 14 ds

theorem length_le_val : ∀ ds : List Nat, ds.length ≤ val ds
  | [] => Nat.le_refl 0
  | k :: ds => by
    have := length_le_val ds
    have := Nat.one_le_two_pow (n := k)
    simp only [List.length_cons, val]; omega

theorem work_ge (ds : List Nat) : 14 * val ds ≤ work ds := by
  have := work_eq ds; have := length_le_val ds; omega

theorem below_length : ∀ k : Nat, (below k).length = k
  | 0 => rfl
  | k + 1 => by simp only [below, List.length_append, below_length k, List.length_cons, List.length_nil]

/-- **State to base, exact.**  From the state of `Cc ds W`, anything behind, `W` is at the head after `work ds + 11`. -/
theorem state_to_base (ds : List Nat) (W : Term) (r : List Term) :
    ∃ l, Hd (work ds + 11) (on (Y ⬝ (Q ⬝ Cc ds W)) r) (on W l) := by
  have h := (chain_run_d (fun X => Y ⬝ (Q ⬝ X)) 14 9 borrow_c (chain_rds _ ds W)).trans (zero_calls W)
  obtain ⟨l, -, h'⟩ := h.under r
  exact ⟨_, h'⟩

/-- **Fired count to base, exact.**  The count `Cc (k :: ds) W` at the head, anything behind: `W` at the head after
exactly `work (k :: ds)` steps (11 fewer than from its state: the call is skipped). -/
theorem fired_to_base_exact (k : Nat) (ds : List Nat) (W : Term) (r : List Term) :
    ∃ l, Hd (work (k :: ds)) (on (Cc (k :: ds) W) r) (on W l) := by
  have h1 : To (7 * k + 3) (2 * k + 2) (Cc (k :: ds) W) (Y ⬝ (Q ⬝ Cc (below k ++ ds) W)) := by
    have := descend_c k (V ⬝ Kc k) (Cc ds W)
    rw [fullc_eq] at this
    show To _ _ _ (Y ⬝ (Q ⬝ Cd (S ⬝ R) (below k ++ ds) W))
    rw [Cd_append]; exact this
  have h2 := chain_run_d (fun X => Y ⬝ (Q ⬝ X)) 14 9 borrow_c (chain_rds _ (below k ++ ds) W)
  have h := (h1.trans h2).trans (zero_calls W)
  obtain ⟨l, -, h'⟩ := h.under r
  refine ⟨l ++ r, ?_⟩
  have e : 7 * k + 3 + costd 14 (rds (below k ++ ds)) + 11 = work (k :: ds) := by
    have a1 := work_eq (below k ++ ds)
    have a2 := work_eq (k :: ds)
    have a3 := val_below k
    have a4 := below_length k
    simp only [work, val_append, List.length_append, List.length_cons, val] at a1 a2 ⊢
    omega
  rw [← e]; exact h'

/-! ### Closed pins: the base `K` at the head at exactly these times, and the head run stops there -/

theorem pin_fired0 : (runH 14 (Cc [0] K)).map hdK = some true := by decide
theorem pin_fired0_stop : runH 15 (Cc [0] K) = none := by decide
theorem pin_state0 : (runH 25 (Y ⬝ (Q ⬝ Cc [0] K))).map hdK = some true := by decide
theorem pin_state0_stop : runH 26 (Y ⬝ (Q ⬝ Cc [0] K)) = none := by decide
theorem pin_fired1 : (runH 35 (Cc [1] K)).map hdK = some true := by decide
theorem pin_fired1_stop : runH 36 (Cc [1] K) = none := by decide
theorem pin_state1 : (runH 46 (Y ⬝ (Q ⬝ Cc [1] K))).map hdK = some true := by decide
theorem pin_state1_stop : runH 47 (Y ⬝ (Q ⬝ Cc [1] K)) = none := by decide
theorem pin_fired00 : (runH 28 (Cc [0, 0] K)).map hdK = some true := by decide

/-! ## THE LAW: time spent plus work left is conserved -/

/-- **Conservation.**  `K` marks the copies of the count in ANY term `m`.  If the real run of `m[Cc (k :: ds) K]`
has the state of `Cc ds' K` at the head at time `c`, then the marked run is `K`-headed at some time `j`
and `c + work ds' + 11 = j + work (k :: ds)`. -/
theorem conserve (m : Term) (k : Nat) (ds ds' : List Nat) {c : Nat} {l : List Term}
    (h : Hd c (er (Cc (k :: ds) K) I m) (on (Y ⬝ (Q ⬝ Cc ds' K)) l)) :
    ∃ j m', Hd j m m' ∧ hdK m' = true ∧ c + work ds' + 11 = j + work (k :: ds) := by
  let t := Cc (k :: ds) K
  obtain ⟨l1, h1⟩ := state_to_base ds' K l
  have hr : Hd (c + (work ds' + 11)) (er t I m) (on K l1) := h.trans h1
  have s1 : hdS (on K l1) = false := hdS_of_hdK (by rw [hd_on]; rfl)
  rcases lockstep t _ m _ hr with ⟨m', -, e⟩ | ⟨j, m', -, hj, hK⟩
  · -- the end of the real run is not an image: an image is never `K`-headed (the count is `S`-headed)
    have : hd (er t I m') = K := by rw [e, hd_on]; rfl
    have ht := hd_er t this
    have hs : hdS t = true := Cc_hdS k ds K
    rw [hdS_of_hdK ht] at hs; cases hs
  · refine ⟨j, m', hj, hK, ?_⟩
    obtain ⟨ms, rfl⟩ := hdK_on hK
    have hj' : Hd j (er t I m) (on t (ms.map (er t I))) := by
      have := SelfStop.er_hd (C := t) I hj
      rwa [ForLoop.er_on] at this
    obtain ⟨l2, h2⟩ := fired_to_base_exact k ds K (ms.map (er t I))
    have hr' : Hd (j + work (k :: ds)) (er t I m) (on K l2) := hj'.trans h2
    have s2 : hdS (on K l2) = false := hdS_of_hdK (by rw [hd_on]; rfl)
    have := (CcHalve.hd_cmp hr hr' s1 s2).1
    omega

/-- the marked run is `K`-headed at most at one time -/
theorem marked_time_unique {m m₁ m₂ : Term} {j₁ j₂ : Nat} (h₁ : Hd j₁ m m₁) (h₂ : Hd j₂ m m₂)
    (k₁ : hdK m₁ = true) (k₂ : hdK m₂ = true) : j₁ = j₂ :=
  (CcHalve.hd_cmp h₁ h₂ (hdS_of_hdK' k₁) (hdS_of_hdK' k₂)).1

/-- **The value bound.**  Under the same hypotheses: `14 · val ds' + 7 |ds| + c + 11 ≤ j + 21 · val ds`. -/
theorem bound (m : Term) (ds ds' : List Nat) (hne : ds ≠ []) {c : Nat} {l : List Term}
    (h : Hd c (er (Cc ds K) I m) (on (Y ⬝ (Q ⬝ Cc ds' K)) l)) :
    ∃ j m', Hd j m m' ∧ hdK m' = true ∧ 14 * val ds' + 7 * ds.length + c + 11 ≤ j + 21 * val ds := by
  obtain ⟨k, ds₀, rfl⟩ : ∃ k e, ds = k :: e := by
    cases ds with | nil => exact absurd rfl hne | cons k e => exact ⟨k, e, rfl⟩
  obtain ⟨j, m', hj, hK, e⟩ := conserve m k ds₀ ds' h
  refine ⟨j, m', hj, hK, ?_⟩
  have := work_ge ds'; have := work_eq (k :: ds₀)
  omega

/-! ## Contexts with one hole, and the refutations -/

/-- a pure-S context with one hole (any number of copies of the count); not `CcHalve.Ctx`, which has three holes -/
inductive Ctx1
  | S | h
  | app (f x : Ctx1)

/-- fill the hole -/
def fill (X : Term) : Ctx1 → Term
  | .S => Term.S
  | .h => X
  | .app f x => fill X f ⬝ fill X x

theorem er_fill (X : Term) : ∀ C : Ctx1, er X I (fill K C) = fill X C
  | .S => rfl
  | .h => rfl
  | .app f x => by
    show er X I (fill K f) ⬝ er X I (fill K x) = _
    rw [er_fill X f, er_fill X x]; rfl

theorem val_rep : ∀ n : Nat, val (List.replicate n 0) = n
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, val, val_rep n, Nat.pow_zero]; omega

/-- **NO GROWTH.**  No one-hole pure-S context `C` brings, for every count `Cc ds W` of value `n ≥ 1` and every base
`W`, the state of a count of value `f n` to the head, if `f n − n` is unbounded.  Refuted with the base `K` and the
lists `replicate n 0`. -/
theorem no_growth (C : Ctx1) (f : Nat → Nat) (hf : ∀ P, ∃ n, 1 ≤ n ∧ n + P < f n) :
    ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
      ∃ c ds' l, val ds' = f (val ds) ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) := by
  intro H
  obtain ⟨c₀, ds₀, l₀, -, h₀⟩ := H [0] K (by decide)
  rw [← er_fill] at h₀
  obtain ⟨j₀, m₀, hj₀, hK₀, -⟩ := bound (fill K C) [0] ds₀ (by simp) h₀
  obtain ⟨n, hn, hfn⟩ := hf j₀
  have hv : val (List.replicate n 0) = n := val_rep n
  obtain ⟨c, ds', l, hv', h⟩ := H (List.replicate n 0) K (by omega)
  rw [← er_fill] at h
  have hne : List.replicate n 0 ≠ [] := by
    cases n with | zero => omega | succ n => simp
  obtain ⟨j, m', hj, hK, hb⟩ := bound (fill K C) _ ds' hne h
  have := marked_time_unique hj hj₀ hK hK₀
  rw [hv', hv, List.length_replicate] at hb
  omega

theorem no_double (C : Ctx1) : ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = 2 * val ds ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) :=
  no_growth C (fun n => 2 * n) (fun P => ⟨P + 1, by omega, by omega⟩)

theorem no_double1 (C : Ctx1) : ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = 2 * val ds + 1 ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) :=
  no_growth C (fun n => 2 * n + 1) (fun P => ⟨P + 1, by omega, by omega⟩)

theorem no_triple (C : Ctx1) : ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = 3 * val ds ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) :=
  no_growth C (fun n => 3 * n) (fun P => ⟨P + 1, by omega, by omega⟩)

theorem no_triple1 (C : Ctx1) : ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = 3 * val ds + 1 ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) :=
  no_growth C (fun n => 3 * n + 1) (fun P => ⟨P + 1, by omega, by omega⟩)

theorem no_triple2 (C : Ctx1) : ¬ ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = 3 * val ds + 2 ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) :=
  no_growth C (fun n => 3 * n + 2) (fun P => ⟨P + 1, by omega, by omega⟩)

/-- **Any representation.**  A design that fixes its own lists `rep n` (value `n`) and promises the target only for
them (base `K`) is refuted when `2 f n − 3 n` is unbounded. -/
theorem no_growth_rep (C : Ctx1) (f : Nat → Nat) (hf : ∀ P, ∃ n, 1 ≤ n ∧ 3 * n + P < 2 * f n) :
    ¬ ∃ rep : Nat → List Nat, (∀ n, 1 ≤ n → val (rep n) = n) ∧ ∀ n, 1 ≤ n →
      ∃ c ds' l, val ds' = f n ∧ Hd c (fill (Cc (rep n) K) C) (on (Y ⬝ (Q ⬝ Cc ds' K)) l) := by
  rintro ⟨rep, hr, H⟩
  have ne : ∀ n, 1 ≤ n → rep n ≠ [] := fun n hn e => by
    have := hr n hn; rw [e] at this; simp [val] at this; omega
  obtain ⟨c₀, ds₀, l₀, -, h₀⟩ := H 1 (Nat.le_refl 1)
  rw [← er_fill] at h₀
  obtain ⟨j₀, m₀, hj₀, hK₀, -⟩ := bound (fill K C) _ ds₀ (ne 1 (Nat.le_refl 1)) h₀
  obtain ⟨n, hn, hfn⟩ := hf j₀
  obtain ⟨c, ds', l, hv', h⟩ := H n hn
  rw [← er_fill] at h
  obtain ⟨j, m', hj, hK, hb⟩ := bound (fill K C) _ ds' (ne n hn) h
  have := marked_time_unique hj hj₀ hK hK₀
  have := length_le_val (rep n)
  have hl : 1 ≤ (rep n).length := by
    cases e : rep n with | nil => exact absurd e (ne n hn) | cons _ _ => simp
  rw [hv', hr n hn] at hb
  omega

theorem no_double_rep (C : Ctx1) : ¬ ∃ rep : Nat → List Nat, (∀ n, 1 ≤ n → val (rep n) = n) ∧ ∀ n, 1 ≤ n →
    ∃ c ds' l, val ds' = 2 * n ∧ Hd c (fill (Cc (rep n) K) C) (on (Y ⬝ (Q ⬝ Cc ds' K)) l) :=
  no_growth_rep C (fun n => 2 * n) (fun P => ⟨P + 1, by omega, by omega⟩)

theorem no_triple_rep (C : Ctx1) : ¬ ∃ rep : Nat → List Nat, (∀ n, 1 ≤ n → val (rep n) = n) ∧ ∀ n, 1 ≤ n →
    ∃ c ds' l, val ds' = 3 * n ∧ Hd c (fill (Cc (rep n) K) C) (on (Y ⬝ (Q ⬝ Cc ds' K)) l) :=
  no_growth_rep C (fun n => 3 * n) (fun P => ⟨P + 1, by omega, by omega⟩)

/-! ## Sharpness: every constant shift is reached -/

/-- embed a pure-S term as a hole-free context -/
def emb : Term → Ctx1
  | .app f x => .app (emb f) (emb x)
  | _ => .S

theorem fill_emb (X : Term) : ∀ {t : Term}, HnfS.PureS t → fill X (emb t) = t
  | _, .S => rfl
  | _, .app hf hx => by
    show fill X (emb _) ⬝ fill X (emb _) = _; rw [fill_emb X hf, fill_emb X hx]

theorem pure_pc (k : Nat) : HnfS.PureS (pc k) :=
  .app (pure_Kc k) (.app (.app .S (.app .S .S)) (pure_Kc k))

/-- the context that puts the places `p` on top of the hole -/
def top : List Nat → Ctx1
  | [] => .h
  | k :: p => .app (emb (pc k)) (top p)

theorem fill_top (X : Term) : ∀ p : List Nat, fill X (top p) = Cd (S ⬝ R) p X
  | [] => rfl
  | k :: p => by
    show fill X (emb (pc k)) ⬝ fill X (top p) = _
    rw [fill_emb X (pure_pc k), fill_top X p]; rfl

/-- **Every constant shift is reached, uniformly**: for every fixed list `p`, ONE context `Y (Q (p[·]))` has the
state of `Cc (p ++ ds) W` at the head at time 0, for every count and every base. -/
theorem shift_uniform (p : List Nat) :
    ∃ C : Ctx1, ∀ (ds : List Nat) (W : Term),
      Hd 0 (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc (p ++ ds) W)) []) := by
  refine ⟨.app (emb Y) (.app (emb Q) (top p)), fun ds W => ?_⟩
  show Hd 0 (fill (Cc ds W) (emb Y) ⬝ (fill (Cc ds W) (emb Q) ⬝ fill (Cc ds W) (top p))) _
  rw [fill_emb _ pure_Y, fill_emb _ pure_Q, fill_top]
  show Hd 0 _ (Y ⬝ (Q ⬝ Cd (S ⬝ R) (p ++ ds) W))
  rw [Cd_append]; exact .refl _

/-- the weak form of `shift_uniform` (the context is chosen after `p`, `ds` and `W`), with the value
`val (p ++ ds) = val p + val ds` -/
theorem shift_reached (p ds : List Nat) (W : Term) :
    ∃ C : Ctx1, Hd 0 (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc (p ++ ds) W)) []) ∧ val (p ++ ds) = val p + val ds := by
  obtain ⟨C, hC⟩ := shift_uniform p
  exact ⟨C, hC ds W, val_append p ds⟩

/-- **Growth by one is reached**: one context brings the state of a count of value `n + 1` to the head for every
count of value `n ≥ 1` and every base.  So the hypothesis "f n − n unbounded" of `no_growth` is load-bearing. -/
theorem growth_one : ∃ C : Ctx1, ∀ (ds : List Nat) (W : Term), 1 ≤ val ds →
    ∃ c ds' l, val ds' = val ds + 1 ∧ Hd c (fill (Cc ds W) C) (on (Y ⬝ (Q ⬝ Cc ds' W)) l) := by
  obtain ⟨C, hC⟩ := shift_uniform [0]
  refine ⟨C, fun ds W _ => ⟨0, [0] ++ ds, [], ?_, hC ds W⟩⟩
  rw [val_append]; simp only [val, Nat.pow_zero]; omega

/-! ## The state under a pure caller is a filled one-hole context -/

theorem on_fill (H : Term → Term) : ∀ (r : List Term), (∀ x ∈ r, HnfS.PureS x) → ∀ C : Ctx1,
    (∀ X, fill X C = H X) → ∃ C' : Ctx1, ∀ X : Term, fill X C' = on (H X) r
  | [], _, C, hC => ⟨C, hC⟩
  | x :: r, hr, C, hC => by
    have hx : HnfS.PureS x := hr x (List.mem_cons_self ..)
    obtain ⟨C', hC'⟩ := on_fill (fun X => H X ⬝ x) r (fun y hy => hr y (List.mem_cons_of_mem _ hy))
      (.app C (emb x)) (fun X => by show fill X C ⬝ fill X (emb x) = _; rw [hC X, fill_emb X hx])
    exact ⟨C', hC'⟩

/-- the state `Y (Q X)` under ANY pure caller `G`, with any pure trailing arguments, is a filled one-hole context -/
theorem state_is_fill1 (G : Term) (hG : HnfS.PureS G) (r : List Term) (hr : ∀ x ∈ r, HnfS.PureS x) :
    ∃ C : Ctx1, ∀ X : Term, fill X C = on (G ⬝ (Y ⬝ (Q ⬝ X))) r := by
  refine on_fill (fun X => G ⬝ (Y ⬝ (Q ⬝ X))) r hr (.app (emb G) (.app (emb Y) (.app (emb Q) .h))) (fun X => ?_)
  show fill X (emb G) ⬝ (fill X (emb Y) ⬝ (fill X (emb Q) ⬝ X)) = _
  rw [fill_emb X hG, fill_emb X pure_Y, fill_emb X pure_Q]

end ValueLaw
