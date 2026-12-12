import Ski.SlotRound
import Ski.Adjacency
import Ski.SelfWrite
import Ski.Rebase
open Term HnfS

/-!
# FreeRound: SlotRound's round for any slot, the loop it would give (conditional), the marked self-copy, the cc-nest, SelfWrite's round in rows

Notes: `notes/UNIV-P4-FEEDBACK.md` §302–§311 (here §306, §310, §311).  Integrated from
kernel-checked drafts (`Self.lean`, `Free.lean`, `Dead.lean`, `Nest.lean`; namespaces `QuineP` … `QuineP4`; and
`SW.lean`, `Graft.lean`; namespaces `QuineQs`, `QuineQg`), all now `FreeRound`.  No script, no search, no
enumeration; every run is a hand prediction checked by `rfl`, or a composition of library runs.  Statements are
unchanged from the drafts.  (`FreeRound.reassemble` is `S S S a b ⇒ a b (S a b)`; the different
`reassemble` of the other draft is `Predecessor.reassemble`.)

PROVED (`tw`, `un` from `PausedCounter`; every term named arbitrary unless a hypothesis says otherwise).
* `free_round` (hypotheses `2 ≤ k`, `k < n`; ANY slot term `W`, any `P`, `y`): `∃ X l, ∀ r`, from `tw P (n + 1)` on
  `S (tw S k) W :: y :: r`, after exactly `34 k - 4` steps `W ⬝ X` is at the head on `l ++ r`.  `free_exit` (hypotheses
  `1 ≤ k`, `n ≤ k`): `∃ l, ∀ r`, from `tw M (n + 1)` on the same entries, after exactly
  `5 + (if n = k then 10 k + 2 else 10 n + 5)` steps `M` is at the head on `l ++ r`.
* CONDITIONAL loop theorems.  `loop_of_piece`: IF `hW` (for every `k ≥ 2`, `x`, `r`: `W k ⬝ x` on `r` reaches `tw M (N + 1)`
  on `S (tw S (k + 1)) (W (k + 1)) :: y :: l` for some `n`, `y`, `l`), THEN from `tw M (N + 1)` on `S (tw S k) (W k) ::
  y :: r` (`2 ≤ k`, `N ≤ k + d`) `M` comes to the head.  `loop_of_L`: the same with the hypothesis `hL` on one closed
  `L` (`L κ (S (tw S k)) x` reaches `T3 L κ (S (tw S (k + 1)))`, `κ = S (S (S (tw M (N + 1))))`).  The hypotheses `hW` and
  `hL` are NOT constructed anywhere: no family `W k` and no `L` satisfying them is given or known.
* THE MARKED COPY (atom model).  `K` is an opaque atom standing for the argument copy of the self-code.  `NoMeet t`: no
  node `f ⬝ K` with `K` in `f`.  `nm_step`, `nm_hd` (head steps keep `NoMeet`), `never_meets`, `never_KK`, `dd_never`
  (from `S α β K` on entries without `K`, `α`, `β` without `K`: no `K ⬝ K` and no `f ⬝ K` with `K` in `f` in any term of
  the run), `wrapped_start`.  These hold in the MARKED-COPY (atom) model only: a clean copy of the code re-assembled from
  its own children is not marked, and such re-assembly occurs (`Predecessor.reassembly_example`).
* `front_step`, `front_two`: a step whose three entries lie in a prefix of length `≥ 3` in front of a suffix `s` leaves at
  least two entries in front of `s`, and if exactly two, the second is `b ⬝ (the first)`.
* The cc-nest (`nest c k`, `k` wraps by `cc`): `pass2`, `nest_pass` (`∃ l, l.length = k ∧ ∀ r`, `nest c k ⬝ a ⬝ d` on `r`
  reaches `c ⬝ a ⬝ d` on `l ++ r` in exactly `3 k` steps), `test_of_nest` (`∃ l, ∀ r`, `S H (b H) s` on `r`,
  `H = nest (S (S U)) k`, reaches `U` on `s ⬝ (b ⬝ H ⬝ s) :: (l ++ r)` in exactly `3 k + 3` steps), `front_fired`,
  `bottomA`, `top_open`, `mode1`, `inc_junk` (`S (S (S (S Y) S)) T3 (S T)` reaches `Y` on
  `[S (un T), un T ⬝ (S (un T)), S T ⬝ un T]` in exactly 4 steps, any `Y`, `T`).
* Pinned runs (rfl, symbolic): `g5`, `gv1`, `gH`, `gH1`, `gH2`, `reassemble`, `reassemble3`, `skeleton`, `fire_any`,
  `skeleton_gen`, `call3`, `dead_wrapper` (8 steps; its end term is pinned, nothing more), `dead_dd` (3 steps).
* SelfWrite's round in rows: `r1`, `r3`, `r9`, `r12`, `r15`, `r19`, `r22`, `r23` (from `c ⬝ X ⬝ r`, `c` = `SelfWrite.c`,
  `X`, `r` arbitrary) and `w6`, `w7` are instances of the library's own round (`SelfWrite.joint`, `OpenLetter`), each
  checked by `rfl` [SUPERSEDED for `w6`, `w7`: see AFTER REVIEW below: they are independent `rfl` runs, NOT proved
  instances of the library's round]; definitions `B2`, `B3`, `B4`, `G`, `H`, `A2`, `D`, `E`, `F`, `Z`; `c_eq`, `new_eq` (`rfl`).
* `test_then_walk` (hypothesis `k < n`): `∃ l0, ∀ r, ∃ r'` (the `∃ l0` is vacuous), from `ct M n k ⬝ (g ⬝ (S ⬝ nest c N Mf d) ⬝ (S ⬝ l c' M') ⬝ G)
  ⬝ z` on `r` (`nest` = `OpenLetter.nest`), after exactly `14 k + 4 + (12 + 12 d)` steps
  `c ⬝ (S ⬝ l c' M') ⬝ (S ⬝ N ⬝ (S ⬝ l c' M'))` is at the head on `r'`.
* Helpers: `hasK`, `hasK_app`, `Has`, `nm_head`, `not_true_false`, `nm_swap`, `nm_sub`, `nm_clean`, `nm_on`, `clean_ne_K`.

BY HAND, NOT PROVED HERE (§306, §310, §311): that the D D quine is ruled out beyond the marked-copy model [SUPERSEDED: see AFTER REVIEW
below: `NoQuine.never_arg` excludes the `D D` plan for the generic start]; the wrapper
regress around `dead_wrapper`; the readings (P1)/(P2) of SelfWrite's table; the dead end of the nest at the increment
and the openings (a)–(c) of §311.

WHAT THIS IS NOT.  Not a family `W k` satisfying `hW`, and not a loop: `loop_of_piece` and `loop_of_L` are implications
whose hypotheses are open.  No claim of universality.  The self-reproducing continuation (SlotRound's open piece) is
not built; as stated for every `σ = S T` and every `x` it is impossible for pure-S `w` (`NoQuine.no_open_piece`); for
the pure-S arguments the loop supplies, which `w` may fire, it is neither built nor excluded.
Source: notes §303–§311 (here §306, §310, §311).
AFTER REVIEW (§313; this block corrects the prose above where they differ).  `free_round`: `X` is existential, fixed
before `r`.  `loop_of_piece` / `loop_of_L` are implications on hypotheses nobody has constructed; `hW` does NOT express
"fixed program" (`W : Nat → Term` is arbitrary), it fails for every constant pure-S family (`NoQuine.hW_const`) and, by
hand, cannot be prepaid (it is demanded for all `k ≥ 2`); in `hL`, `L` is any term.  `w6`, `w7` are independent `rfl`
runs, not proved instances of the library's round.  In `test_then_walk` the `∃ l0` is vacuous and "with the test's
handle and junk behind" is not stated.  `dead_dd`'s docstring was FALSE ("`T` on `β D σ`"): after 5 steps `T` is at
the head on `[β σ (β D σ), …]` (corrected below).  LATER: `NoQuine.never_arg` excludes the `D D` plan for the generic
start, beyond the marked-copy model.
-/



namespace FreeRound
open GrowthWall (hd args)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)

/-- The term contains the data atom `K`. -/
def hasK : Term → Bool
  | K => true
  | a ⬝ b => hasK a || hasK b
  | _ => false

theorem hasK_app (a b : Term) : hasK (a ⬝ b) = true ↔ hasK a = true ∨ hasK b = true := by
  show (hasK a || hasK b) = true ↔ _
  exact Iff.of_eq (Bool.or_eq_true _ _)

/-- No node `f ⬝ K` with `K` inside `f`. -/
def NoMeet : Term → Prop
  | a ⬝ b => NoMeet a ∧ NoMeet b ∧ (b = K → hasK a = false)
  | _ => True

/-- `p` occurs in `t` as a subterm. -/
def Has (p : Term) : Term → Prop
  | a ⬝ b => a ⬝ b = p ∨ Has p a ∨ Has p b
  | t => t = p

theorem nm_head : ∀ (l : List Term) (h : Term), NoMeet (on h l) → NoMeet h
  | [], _, g => g
  | x :: l, h, g => (nm_head l (h ⬝ x) g).1

theorem not_true_false {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

/-- Replace the head part by another one that contains `K` only if the old one did. -/
theorem nm_swap : ∀ (l : List Term) (h h' : Term), NoMeet (on h l) → NoMeet h' →
    (hasK h' = true → hasK h = true) → NoMeet (on h' l)
  | [], _, _, _, g', _ => g'
  | x :: l, h, h', g, g', i => by
    have gx := nm_head l (h ⬝ x) g
    refine nm_swap l (h ⬝ x) (h' ⬝ x) g ⟨g', gx.2.1, fun e => ?_⟩ ?_
    · have := gx.2.2 e
      exact not_true_false (fun t => by rw [i t] at this; cases this)
    · intro t
      rcases (hasK_app h' x).1 t with t | t
      · exact (hasK_app h x).2 (.inl (i t))
      · exact (hasK_app h x).2 (.inr t)

/-- **One head step keeps `NoMeet`.** -/
theorem nm_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : NoMeet t) : NoMeet u := by
  obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries hs h
  have g0 : NoMeet (S ⬝ a ⬝ b ⬝ c) := nm_head r (S ⬝ a ⬝ b ⬝ c) g
  obtain ⟨⟨⟨-, ga, -⟩, gb, -⟩, gc, i⟩ := g0
  have ia : c = K → hasK a = false := fun e =>
    not_true_false (fun t => by
      have := i e
      rw [(hasK_app _ _).2 (.inl ((hasK_app _ _).2 (.inr t)))] at this; cases this)
  have ib : c = K → hasK b = false := fun e =>
    not_true_false (fun t => by
      have := i e
      rw [(hasK_app _ _).2 (.inr t)] at this; cases this)
  refine nm_swap r (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) g ⟨⟨ga, gc, ia⟩, ⟨gb, gc, ib⟩, fun e => by cases e⟩ ?_
  intro t
  rcases (hasK_app _ _).1 t with t | t
  · rcases (hasK_app a c).1 t with t | t
    · exact (hasK_app _ _).2 (.inl ((hasK_app _ _).2 (.inl ((hasK_app _ _).2 (.inr t)))))
    · exact (hasK_app _ _).2 (.inr t)
  · rcases (hasK_app b c).1 t with t | t
    · exact (hasK_app _ _).2 (.inl ((hasK_app _ _).2 (.inr t)))
    · exact (hasK_app _ _).2 (.inr t)

/-- **Head runs keep `NoMeet`.** -/
theorem nm_hd {n : Nat} {t u : Term} (h : Hd n t u) : NoMeet t → NoMeet u := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (nm_step h2 h1 g)

theorem nm_sub {p : Term} : ∀ {t : Term}, NoMeet t → Has p t → NoMeet p
  | S, g, h => by cases h; exact g
  | K, g, h => by cases h; exact g
  | I, g, h => by cases h; exact g
  | a ⬝ b, g, h => by
    rcases h with h | h | h
    · subst h; exact g
    · exact nm_sub g.1 h
    · exact nm_sub g.2.1 h

/-- **THE SELF-DATA NEVER MEETS ITSELF.**  From a `NoMeet` start, no term of the head run has a subterm `f ⬝ K` with
`K` inside `f`. -/
theorem never_meets {n : Nat} {t u f : Term} (h : Hd n t u) (gt : NoMeet t) (hf : hasK f = true) :
    ¬ Has (f ⬝ K) u := fun hh => by
  have := (nm_sub (nm_hd h gt) hh).2.2 rfl
  rw [hf] at this; cases this

/-- In particular `K ⬝ K` (the data applied to the data) is never a subterm. -/
theorem never_KK {n : Nat} {t u : Term} (h : Hd n t u) (gt : NoMeet t) : ¬ Has (K ⬝ K) u :=
  never_meets h gt rfl

theorem nm_clean : ∀ {t : Term}, hasK t = false → NoMeet t
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial
  | a ⬝ b, h => by
    have h' : (hasK a || hasK b) = false := h
    rw [Bool.or_eq_false_iff] at h'
    exact ⟨nm_clean h'.1, nm_clean h'.2, fun _ => h'.1⟩

/-- A `NoMeet` head part on entries none of which is the bare data. -/
theorem nm_on : ∀ (l : List Term) (h : Term), NoMeet h → (∀ x ∈ l, NoMeet x ∧ x ≠ K) → NoMeet (on h l)
  | [], _, g, _ => g
  | x :: l, h, g, hl =>
    nm_on l (h ⬝ x) ⟨g, (hl x (List.mem_cons_self ..)).1, fun e => absurd e (hl x (List.mem_cons_self ..)).2⟩
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem clean_ne_K {x : Term} (h : hasK x = false) : x ≠ K := fun e => by subst e; cases h

/-- **THE D D CANDIDATE, ARGUMENT COPY MARKED.**  `α`, `β` and the entries behind (the wrapped counter, `x`, …) without
`K`: no term of the head run of `S α β K` on those entries has `K ⬝ K`, or any `f ⬝ K` with `K` in `f`, as a subterm. -/
theorem dd_never {n : Nat} {α β u : Term} {l : List Term} (hα : hasK α = false) (hβ : hasK β = false)
    (hl : ∀ x ∈ l, hasK x = false) (h : Hd n (on (S ⬝ α ⬝ β ⬝ K) l) u) :
    ¬ Has (K ⬝ K) u ∧ ∀ f, hasK f = true → ¬ Has (f ⬝ K) u := by
  have hab : hasK (S ⬝ α ⬝ β) = false := by
    show ((false || hasK α) || hasK β) = false
    rw [hα, hβ]; rfl
  have g : NoMeet (on (S ⬝ α ⬝ β ⬝ K) l) :=
    nm_on l _ ⟨nm_clean hab, trivial, fun _ => hab⟩ (fun x hx => ⟨nm_clean (hl x hx), clean_ne_K (hl x hx)⟩)
  exact ⟨never_KK h g, fun f hf => never_meets h g hf⟩

/-- The admissible self-application `F (q K)` (code on a WRAPPED data copy) is `NoMeet`, on clean entries. -/
theorem wrapped_start {F q : Term} {l : List Term} (hF : hasK F = false) (hq : hasK q = false)
    (hl : ∀ x ∈ l, hasK x = false) : NoMeet (on (F ⬝ (q ⬝ K)) l) :=
  nm_on l _ ⟨nm_clean hF, ⟨nm_clean hq, trivial, fun _ => hq⟩, fun e => by cases e⟩
    (fun x hx => ⟨nm_clean (hl x hx), clean_ne_K (hl x hx)⟩)

/-! ## The front lemma -/

/-- **FRONT, one step.**  If the three entries of the step lie in a prefix `P` in front of a suffix `s`, the new entry
list is `args a ++ c :: (b ⬝ c) :: P₂` in front of the same `s`. -/
theorem front_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) {P s : List Term}
    (hL : args t = P ++ s) (h3 : 3 ≤ P.length) :
    ∃ a b c P₂, P = a :: b :: c :: P₂ ∧ args u = (args a ++ c :: (b ⬝ c) :: P₂) ++ s := by
  obtain ⟨a, b, c, r, rfl, -, -, hu⟩ := Adjacency.step_entries hs h
  rw [Adjacency.args_onS] at hL
  match P, h3, hL with
  | x :: y :: z :: P₂, _, hL =>
    simp only [List.cons_append, List.cons.injEq] at hL
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
    exact ⟨_, _, _, P₂, rfl, by rw [hu]; simp⟩

/-- **FRONT LEMMA.**  After such a step at least two entries stand in front of `s`; if exactly two, the second is an
application to the first. -/
theorem front_two {t u : Term} (hs : hdS t = true) (h : step? t = some u) {P s : List Term}
    (hL : args t = P ++ s) (h3 : 3 ≤ P.length) {P' : List Term} (hu : args u = P' ++ s) :
    2 ≤ P'.length ∧ ∀ e₁ e₂, P' = [e₁, e₂] → ∃ b, e₂ = b ⬝ e₁ := by
  obtain ⟨a, b, c, P₂, rfl, hu'⟩ := front_step hs h hL h3
  rw [hu] at hu'
  have e := List.append_cancel_right hu'
  subst e
  refine ⟨by simp; omega, fun e₁ e₂ he => ?_⟩
  have hlen : (args a ++ c :: (b ⬝ c) :: P₂).length = 2 := by rw [he]; rfl
  simp at hlen
  have ha : args a = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hp : P₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ha, hp] at he
  simp at he
  exact ⟨b, by rw [← he.1, ← he.2]⟩

end FreeRound




namespace FreeRound
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SlotLaw (xv)
open SlotRound (fire_vis fall)

/-- **THE ROUND WITH A FREE SLOT.** -/
theorem free_round (P W y : Term) {k n : Nat} (hk : 2 ≤ k) (hn : k < n) : ∃ X l, ∀ r,
    Hd (34 * k - 4) (on (tw P (n + 1)) (S ⬝ tw S k ⬝ W :: y :: r)) (on (W ⬝ X) (l ++ r)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, h2⟩ := fire_vis (tw P n) (tw S (i + 2)) W y
  change Hd 5 (tw P (n + 1) ⬝ (S ⬝ tw S (i + 2) ⬝ W) ⬝ y) _ at h2
  obtain ⟨Q, l3, h3⟩ := SlotLaw.slot_law P (S ⬝ tw S (i + 2) ⬝ W)
    (W ⬝ (S ⬝ tw P n ⬝ (S ⬝ tw S (i + 2) ⬝ W))) (k := i + 2) (n := n) (by omega) hn
  rw [if_neg (by omega)] at h3
  obtain ⟨j1, j2, j3, j4, j5, h4⟩ := fall (tw S i) W Q
    (S ⬝ tw P (n - 2) ⬝ (S ⬝ tw S (i + 2) ⬝ W ⬝ xv Q)) (xv Q ⬝ (S ⬝ tw S (i + 2) ⬝ W ⬝ xv Q))
  refine ⟨xv Q, [j1, j2, j3, j4, j5, S ⬝ tw P (n - 2) ⬝ (S ⬝ tw S (i + 2) ⬝ W ⬝ xv Q),
    xv Q ⬝ (S ⬝ tw S (i + 2) ⬝ W ⬝ xv Q)] ++ (l3 ++ [y, j]), fun r => ?_⟩
  have a2 := over h2 r
  have a3 := h3 ([y, j] ++ r)
  have a4 := over h4 (l3 ++ ([y, j] ++ r))
  have a := (a2.trans a3).trans a4
  have e : 5 + (34 * (i + 2) - 21) + 12 = 34 * (i + 2) - 4 := by omega
  rw [e] at a
  simpa [List.append_assoc] using a

/-- **THE EXIT WITH A FREE SLOT.** -/
theorem free_exit (M W y : Term) {k n : Nat} (hk : 1 ≤ k) (hn : n ≤ k) : ∃ l, ∀ r,
    Hd (5 + (if n = k then 10 * k + 2 else 10 * n + 5)) (on (tw M (n + 1)) (S ⬝ tw S k ⬝ W :: y :: r))
      (on M (l ++ r)) := by
  obtain ⟨j, h2⟩ := fire_vis (tw M n) (tw S k) W y
  change Hd 5 (tw M (n + 1) ⬝ (S ⬝ tw S k ⬝ W) ⬝ y) _ at h2
  obtain ⟨l3, h3⟩ := SlotLaw.exit_law M (S ⬝ tw S k ⬝ W)
    (W ⬝ (S ⬝ tw M n ⬝ (S ⬝ tw S k ⬝ W))) (k := k) (n := n) hk hn
  refine ⟨l3 ++ [y, j], fun r => ?_⟩
  have a2 := over h2 r
  have a3 := h3 ([y, j] ++ r)
  have a := a2.trans a3
  simpa [List.append_assoc] using a

/-- **THE LOOP FROM THE PIECE (conditional).**  Hypothesis `hW`: for every `k ≥ 2`, every `x` and every list below, the
slot `W k` on `x` leads to the input on the next visitor `S (tw S (k + 1)) (W (k + 1))` (then one entry, then junk).
Conclusion: from the input of `N + 1` units on the visitor of count `k ≥ 2`, the exit `M` comes to the head. -/
theorem loop_of_piece (M : Term) (N : Nat) (W : Nat → Term)
    (hW : ∀ k x r, 2 ≤ k → ∃ n y l, Hd n (on (W k ⬝ x) r) (on (tw M (N + 1)) (S ⬝ tw S (k + 1) ⬝ W (k + 1) :: y :: l))) :
    ∀ (d k : Nat), 2 ≤ k → N ≤ k + d → ∀ y r, ∃ n l,
      Hd n (on (tw M (N + 1)) (S ⬝ tw S k ⬝ W k :: y :: r)) (on M l)
  | 0, k, hk, hd, y, r => by
    obtain ⟨l, h⟩ := free_exit M (W k) y (k := k) (n := N) (by omega) (by omega)
    exact ⟨_, _, h r⟩
  | d + 1, k, hk, hd, y, r => by
    rcases Nat.lt_or_ge k N with h | h
    · obtain ⟨X, l, h1⟩ := free_round M (W k) y (k := k) (n := N) hk h
      obtain ⟨n2, y2, l2, h2⟩ := hW k X (l ++ r) hk
      obtain ⟨n3, l3, h3⟩ := loop_of_piece M N W hW d (k + 1) (by omega) (by omega) y2 l2
      exact ⟨_, l3, ((h1 r).trans h2).trans h3⟩
    · obtain ⟨l, h1⟩ := free_exit M (W k) y (k := k) (n := N) (by omega) h
      exact ⟨_, _, h1 r⟩

/-! ## Entry gadgets: states from which the input is fired on a visitor `σ' W` (σ' = `S T'`), all symbolic -/

/-- The forced predecessor: `S (S U) σ' W`. -/
theorem g5 (U s W : Term) : Hd 2 (S ⬝ (S ⬝ U) ⬝ s ⬝ W) (on U [s ⬝ W, W ⬝ (s ⬝ W)]) := .of_runH rfl

/-- With one free junk entry `e` between: `S (S (S U) σ') e W`. -/
theorem gv1 (U s e W : Term) :
    Hd 3 (S ⬝ (S ⬝ (S ⬝ U) ⬝ s) ⬝ e ⬝ W) (on U [s ⬝ W, W ⬝ (s ⬝ W), e ⬝ W]) := .of_runH rfl

/-- The slot born as `d ⬝ E` behind `E` (the admissible self-application when `E` is a wrapped copy of `d`). -/
theorem gH (U s d E : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s)) ⬝ d ⬝ E)
      (on U [s ⬝ (d ⬝ E), d ⬝ E ⬝ (s ⬝ (d ⬝ E)), E ⬝ (d ⬝ E)]) := .of_runH rfl

/-- The wrapper `q d` born first, then the slot `d (q d)`. -/
theorem gH1 (U s q d : Term) :
    Hd 5 (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ q ⬝ d)
      (on U [s ⬝ (d ⬝ (q ⬝ d)), d ⬝ (q ⬝ d) ⬝ (s ⬝ (d ⬝ (q ⬝ d))), q ⬝ d ⬝ (d ⬝ (q ⬝ d))]) := .of_runH rfl

/-- The wrapper's code `ρ` at place 2 behind `S`, the counter term `Γ = S (S (S (S U) σ'))` behind it, the data `d`
behind that: the slot is `d (ρ Γ d)`. -/
theorem gH2 (U s ρ d : Term) :
    Hd 6 (S ⬝ S ⬝ ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d)
      (on U [s ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d)),
        d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d) ⬝ (s ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d))),
        ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d))]) := .of_runH rfl

/-- The re-assembly pattern (two `S` are lost): `S S S a b ⇒ a b (S a b)`. -/
theorem reassemble (a b : Term) : Hd 2 (S ⬝ S ⬝ S ⬝ a ⬝ b) (a ⬝ b ⬝ (S ⬝ a ⬝ b)) := .of_runH rfl

/-- The same one level up: `S S S S S a b ⇒ a b (S S S a b)`. -/
theorem reassemble3 (a b : Term) :
    Hd 4 (S ⬝ S ⬝ S ⬝ S ⬝ S ⬝ a ⬝ b) (a ⬝ b ⬝ (S ⬝ S ⬝ S ⬝ a ⬝ b)) := .of_runH rfl

end FreeRound


/-! ## LINE 1 (COORDINATOR 1): the skeleton `T3 L κ σ'`, `κ = S (S (S U))`, `ω = L κ`; the reduced piece -/

namespace FreeRound
open SlotRound (T3)
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)

/-- **The skeleton.**  `T3 L κ s` (front stack `[cc, L, κ]`, the wrapped counter `s` behind): 7 steps to the input on the
visitor `s (ω s)`, `ω = L κ`.  Births: `ω = L ⬝ κ` behind `κ`, `κ ⬝ ω = Yw U ω` behind `ω`, `ω ⬝ s` behind `s`. -/
theorem skeleton (U L s : Term) :
    Hd 7 (T3 ⬝ L ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ s)
      (on U [s ⬝ (L ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ s),
        L ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ s ⬝ (s ⬝ (L ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ s)),
        L ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ (S ⬝ (S ⬝ (S ⬝ U)) ⬝ (L ⬝ (S ⬝ (S ⬝ (S ⬝ U))))) ⬝ s]) := .of_runH rfl

/-- **THE LOOP FROM THE REDUCED PIECE (conditional).**  Hypothesis `hL`: the code `L` on `κ`, on the wrapped count `k ≥ 2`
and on ANY `x`, over any list, leads to `T3 L κ` on the wrapped count `k + 1` (then junk).  Nothing here builds `hL`. -/
theorem loop_of_L (M : Term) (N : Nat) (L : Term)
    (hL : ∀ k x r, 2 ≤ k → ∃ n l, Hd n (on (L ⬝ (S ⬝ (S ⬝ (S ⬝ tw M (N + 1)))) ⬝ (S ⬝ tw S k) ⬝ x) r)
      (on (T3 ⬝ L ⬝ (S ⬝ (S ⬝ (S ⬝ tw M (N + 1)))) ⬝ (S ⬝ tw S (k + 1))) l)) :
    ∀ (k : Nat), 2 ≤ k → ∀ y r, ∃ n l,
      Hd n (on (tw M (N + 1))
        (S ⬝ tw S k ⬝ (L ⬝ (S ⬝ (S ⬝ (S ⬝ tw M (N + 1)))) ⬝ (S ⬝ tw S k)) :: y :: r)) (on M l) := by
  intro k hk y r
  refine loop_of_piece M N (fun k => L ⬝ (S ⬝ (S ⬝ (S ⬝ tw M (N + 1)))) ⬝ (S ⬝ tw S k)) ?_ N k hk (by omega) y r
  intro k x r hk
  obtain ⟨n, l, h⟩ := hL k x r hk
  have h2 := over (skeleton (tw M (N + 1)) L (S ⬝ tw S (k + 1))) l
  exact ⟨_, _, _, h.trans h2⟩

/-- The input's first unit on ANY visitor `v` (not only `S T' W`): 4 steps to `v` on the handle `S P0 v` and `y`. -/
theorem fire_any (P0 v y : Term) :
    Hd 4 (un P0 ⬝ v ⬝ y) (on v [S ⬝ P0 ⬝ v, y, S ⬝ P0 ⬝ v ⬝ (v ⬝ (S ⬝ P0 ⬝ v)) ⬝ y]) := .of_runH rfl

end FreeRound

namespace FreeRound
open SlotRound (T3)
open ParityStack (Hd)
open SteeredLoop (on)

/-- The skeleton's first four steps for ANY third entry `c`: `T3 L c s ⇒ c ω s (ω (c ω) s)`, `ω = L c`: the code
argument `ω = L ⬝ c` is born behind `c`, and `c` is then CALLED on `ω` and `s`. -/
theorem skeleton_gen (L c s : Term) :
    Hd 4 (T3 ⬝ L ⬝ c ⬝ s) (on c [L ⬝ c, s, L ⬝ c ⬝ (c ⬝ (L ⬝ c)) ⬝ s]) := .of_runH rfl

/-- `L = S p₁ p₂` with the data `d` as third child: the call `L d σ x` keeps `d` bare at place 3 and wraps it. -/
theorem call3 (p₁ p₂ d s x : Term) :
    Hd 1 (S ⬝ p₁ ⬝ p₂ ⬝ d ⬝ s ⬝ x) (on p₁ [d, p₂ ⬝ d, s, x]) := .of_runH rfl

end FreeRound



namespace FreeRound
open ParityStack (Hd)
open SteeredLoop (on)

theorem dead_wrapper (U s β ρ d x : Term) :
    Hd 8 (S ⬝ S ⬝ β ⬝ (S ⬝ S ⬝ ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d) ⬝ x)
      (on U [s ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d)),
        d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d) ⬝ (s ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d))),
        ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d ⬝ (d ⬝ (ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d)),
        x,
        β ⬝ (S ⬝ S ⬝ ρ ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ U) ⬝ s))) ⬝ d) ⬝ x]) := .of_runH rfl

/-- The literal plan `w = D D`, `D = S S β`: after 3 steps the wrapped counter `S T` is the FIRST ENTRY (after 5 steps `T` is at
the head on `[β σ (β D σ), …]`: review, one rfl in a separate file). -/
theorem dead_dd (T β x : Term) :
    Hd 3 (S ⬝ S ⬝ β ⬝ (S ⬝ S ⬝ β) ⬝ (S ⬝ T) ⬝ x)
      (on S [S ⬝ T, β ⬝ (S ⬝ T), β ⬝ (S ⬝ S ⬝ β) ⬝ (S ⬝ T), x]) := .of_runH rfl

end FreeRound



namespace FreeRound
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SlotRound (T3)

def nest (c : Term) : Nat → Term
  | 0 => c
  | k + 1 => KeepWalk.cc ⬝ nest c k

theorem pass2 (y a d : Term) : Hd 3 (KeepWalk.cc ⬝ y ⬝ a ⬝ d) (on (y ⬝ a ⬝ d) [a ⬝ (y ⬝ a) ⬝ d]) := .of_runH rfl

/-- The nest passes a block of two entries to its bottom; the junk (one entry per wrap) stands behind the block. -/
theorem nest_pass (c a d : Term) : ∀ k : Nat, ∃ l : List Term, l.length = k ∧ ∀ r,
    Hd (3 * k) (on (nest c k ⬝ a ⬝ d) r) (on (c ⬝ a ⬝ d) (l ++ r))
  | 0 => ⟨[], rfl, fun r => .refl _⟩
  | k + 1 => by
    obtain ⟨l, hl, h⟩ := nest_pass c a d k
    refine ⟨l ++ [a ⬝ (nest c k ⬝ a) ⬝ d], by simp [hl], fun r => ?_⟩
    have h1 : Hd 3 (on (nest c (k + 1) ⬝ a ⬝ d) r) _ := over (pass2 (nest c k) a d) r
    have h2 := h ([a ⬝ (nest c k ⬝ a) ⬝ d] ++ r)
    have e : 3 + 3 * k = 3 * (k + 1) := by omega
    have hh := h1.trans h2
    rw [e] at hh
    simpa [List.append_assoc] using hh

theorem front_fired (H b s : Term) : Hd 1 (S ⬝ H ⬝ (b ⬝ H) ⬝ s) (H ⬝ s ⬝ (b ⬝ H ⬝ s)) := .of_runH rfl

theorem bottomA (U s W : Term) : Hd 2 (S ⬝ (S ⬝ U) ⬝ s ⬝ W) (on U [s ⬝ W, W ⬝ (s ⬝ W)]) := .of_runH rfl

/-- **The test from a nest over `S (S U)`**: the front copy of the wrap is fired on the wrapped counter. -/
theorem test_of_nest (U b s : Term) (k : Nat) : ∃ l : List Term, ∀ r,
    Hd (3 * k + 3) (on (S ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ (b ⬝ nest (S ⬝ (S ⬝ U)) k) ⬝ s) r)
      (on U (s ⬝ (b ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ s) :: (l ++ r))) := by
  obtain ⟨l, -, h⟩ := nest_pass (S ⬝ (S ⬝ U)) s (b ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ s) k
  refine ⟨(b ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ s ⬝ (s ⬝ (b ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ s))) :: l, fun r => ?_⟩
  have h0 := (front_fired (nest (S ⬝ (S ⬝ U)) k) b s).apps r
  have h1 := h r
  have h2 := over (bottomA U s (b ⬝ nest (S ⬝ (S ⬝ U)) k ⬝ s)) (l ++ r)
  have a := (h0.trans h1).trans h2
  have e : 1 + 3 * k + 2 = 3 * k + 3 := by omega
  rw [e] at a
  simpa [List.append_assoc] using a

/-- The top opener `T3 cc`: the nest is called on its own wrap and the counter. -/
theorem top_open (H s x : Term) :
    Hd 4 (T3 ⬝ KeepWalk.cc ⬝ H ⬝ s ⬝ x)
      (on H [KeepWalk.cc ⬝ H, s, KeepWalk.cc ⬝ H ⬝ (H ⬝ (KeepWalk.cc ⬝ H)) ⬝ s, x]) := .of_runH rfl

/-- The passive increment in front of any `Y`: the leftovers `T' σ'` and `σ T'` stand directly behind `σ'`. -/
theorem inc_junk (Y T : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ (S ⬝ Y) ⬝ S)) ⬝ T3 ⬝ (S ⬝ T))
      (on Y [S ⬝ un T, un T ⬝ (S ⬝ un T), S ⬝ T ⬝ un T]) := .of_runH rfl

/-- The bottom `S S Φ` on a block `[H, s]`: the wrap `Φ H` is born and its front copy fired on `s`. -/
theorem mode1 (Φ H s : Term) : Hd 2 (S ⬝ S ⬝ Φ ⬝ H ⬝ s) (H ⬝ s ⬝ (Φ ⬝ H ⬝ s)) := .of_runH rfl

end FreeRound

/-! Q: SelfWrite's joint (`SelfWrite.joint`), row by row: head S on the listed entries.  Each row a hand prediction, rfl. -/
namespace FreeRound
open ParityStack (Hd)
open SteeredLoop (on)
open OpenLetter (g)
open SelfWrite (c m new)
open RaceRound (U)

def B4 : Term := U S (S ⬝ m)
def B3 : Term := U S B4
def B2 : Term := U (S ⬝ S) B3
theorem c_eq : c = U g B2 := rfl
section
variable (X r : Term)
def G := g ⬝ X
def H := S ⬝ S ⬝ G X
def A2 := S ⬝ (S ⬝ H X) ⬝ new X
def D := new X ⬝ (S ⬝ new X) ⬝ A2 X
def E := S ⬝ (S ⬝ H X) ⬝ D X
def F := S ⬝ (S ⬝ H X) ⬝ (S ⬝ new X)
def Z := G X ⬝ (S ⬝ new X) ⬝ F X
theorem new_eq : new X = S ⬝ H X ⬝ (S ⬝ (S ⬝ H X)) := rfl

theorem r1 : Hd 1 (c ⬝ X ⬝ r) (on S [B2, X, G X, r]) := .of_runH rfl
theorem r3 : Hd 3 (c ⬝ X ⬝ r) (on S [B3, G X, H X, X ⬝ G X, r]) := .of_runH rfl
theorem r9 : Hd 9 (c ⬝ X ⬝ r) (on S [S ⬝ S, S, new X, A2 X, H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) := .of_runH rfl
theorem r12 : Hd 12 (c ⬝ X ⬝ r) (on S [new X, A2 X, new X ⬝ (S ⬝ new X) ⬝ A2 X, H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) :=
  .of_runH rfl
theorem r15 : Hd 15 (c ⬝ X ⬝ r) (on S [D X, G X ⬝ D X, E X, A2 X ⬝ D X, H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) :=
  .of_runH rfl
theorem r19 : Hd 19 (c ⬝ X ⬝ r) (on S [new X, F X, G X ⬝ (S ⬝ new X) ⬝ F X, A2 X, E X, G X ⬝ D X ⬝ E X, A2 X ⬝ D X,
    H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) := .of_runH rfl
theorem r22 : Hd 22 (c ⬝ X ⬝ r) (on S [Z X, G X ⬝ Z X, S ⬝ (S ⬝ H X) ⬝ Z X, F X ⬝ Z X, A2 X, E X, G X ⬝ D X ⬝ E X, A2 X ⬝ D X,
    H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) := .of_runH rfl
/-- Row 23 = the joint: the opener on the OLD state X, first entry the NEW state `S (new X)`. -/
theorem r23 : Hd 23 (c ⬝ X ⬝ r) (on g [X, S ⬝ new X, F X, S ⬝ (S ⬝ H X) ⬝ Z X, G X ⬝ Z X ⬝ (S ⬝ (S ⬝ H X) ⬝ Z X), F X ⬝ Z X, A2 X,
    E X, G X ⬝ D X ⬝ E X, A2 X ⬝ D X, H X ⬝ (S ⬝ H X), G X ⬝ H X, X ⬝ G X, r]) := .of_runH rfl
end
open RaceRound (l)
/-- The walk's last level (`OpenLetter.acts_as_old`): the stored code `c` (data inside the bottom letter `l c N = S (S S c) (S N)`)
stands BARE at entry 1 at step 6, and is applied to the passed new state `t` at step 7. -/
theorem w6 (c N s' G : Term) : Hd 6 (g ⬝ (S ⬝ l c N) ⬝ (S ⬝ s') ⬝ G)
    (on S [S, c, S ⬝ s', S ⬝ N ⬝ (S ⬝ s'), S ⬝ (S ⬝ l c N) ⬝ (S ⬝ s'),
      S ⬝ (S ⬝ l c N) ⬝ (S ⬝ l c N ⬝ (S ⬝ (S ⬝ l c N))) ⬝ (S ⬝ s'), G]) := .of_runH rfl
theorem w7 (c N s' G : Term) : Hd 7 (g ⬝ (S ⬝ l c N) ⬝ (S ⬝ s') ⬝ G)
    (on S [S ⬝ s', c ⬝ (S ⬝ s'), S ⬝ N ⬝ (S ⬝ s'), S ⬝ (S ⬝ l c N) ⬝ (S ⬝ s'),
      S ⬝ (S ⬝ l c N) ⬝ (S ⬝ l c N ⬝ (S ⬝ (S ⬝ l c N))) ⬝ (S ⬝ s'), G]) := .of_runH rfl
end FreeRound

/-! Q: the graft point. A failed Rebase test placed in front of SelfWrite's walk is transparent: the walk then runs as before
with the test's handle and junk behind. Composition of `Rebase.cond_lt` and `OpenLetter.nest_acts`. -/
namespace FreeRound
open ParityStack (Hd)
open SteeredLoop (on)
open OpenLetter (g nest_acts)
open RaceRound (l)
open Rebase (ct cond_lt)

theorem test_then_walk (M c N : Term) (Mf : Nat → Term) (c' M' G z : Term) (d : Nat) {k n : Nat} (h : k < n) :
    ∃ l0 : List Term, ∀ r, ∃ r', Hd (14 * k + 4 + (12 + 12 * d))
      (on (ct M n k ⬝ (g ⬝ (S ⬝ OpenLetter.nest c N Mf d) ⬝ (S ⬝ l c' M') ⬝ G) ⬝ z) r)
      (on (c ⬝ (S ⬝ l c' M') ⬝ (S ⬝ N ⬝ (S ⬝ l c' M'))) r') := by
  obtain ⟨l0, h1⟩ := cond_lt M (g ⬝ (S ⬝ OpenLetter.nest c N Mf d) ⬝ (S ⬝ l c' M') ⬝ G) z h
  refine ⟨l0, fun r => ?_⟩
  obtain ⟨r', h2⟩ := nest_acts c N Mf c' M' d G (_ :: (l0 ++ r))
  exact ⟨r', (h1 r).trans h2⟩
end FreeRound
