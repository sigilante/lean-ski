import Ski.GateLaw
import Ski.Adjacency
import Ski.Taint
open Term HnfS

/-!
# FirstTouch: who receives an untouched entry first; ASCENT for ranks of leaf occurrences; the two cases of the Dilemma

Notes: `notes/UNIV-P4-FEEDBACK.md` §319 (the Poet's FIRST-TOUCH, ASCENT and the Dilemma), §320.  No script, no search,
no enumeration.  Everything is proved for all terms; four one- or two-step runs are kernel-checked (`.of_runH rfl`,
every piece symbolic).

VOCABULARY.  Entries of `t` are `args t` (`GrowthWall`); every `Hd` step is `S a b c r → a c (b c) r`.  "`Θ` ENDS IN
`A`" is `GateLaw.RSuf Θ A`: `A` is reached from `Θ` by going to the right part of applications (`Θ = A`, or `Θ = f g`
with `g` ending in `A`).  AN UNTOUCHED ENTRY is named by its place counted from the END of the entry list: a fixed
suffix `B :: s`.  `FT A B s t`: the entries of `t` end in `Θ :: B :: s` with `Θ` ending in `A`.

PROVED.
* T1, FIRST-TOUCH (`ft_cases`, `ft_step`, `first_touch`; NO opacity: `A`, `B`, `s` are arbitrary terms).  From an `FT`
  term one head step gives an `FT` term, or the term is the FUSION term `S a Θ B s` (next: `a B (Θ B) s`,
  `fusion_next`), or it is the CARRY term `S Θ B c s₁`, `s = c :: s₁` (next: `Θ c (B c) s₁`, `carry_next`); `Θ` ends in
  `A` in both.  Runs: the last term is `FT`, or some term of the run is a fusion or carry term and every term up to it
  is `FT` (`until_run`: the general form).  `ft_start`: a start with adjacent entries `A`, `B` is `FT`.  While `FT`
  holds `B` is never the first entry (`Θ` stands in front of it); the carry is the step taken when `B` is second.
* T3, THE HOLDER LEFT OF THE COUNTER (`touch_left`).  `tn` any taint with `tn (a b) ↔ tn a ∨ tn b` and `¬ tn S`; the
  holder `H` tainted; start entries `L ++ H :: σ :: s`; nothing assumed about `σ`, `s`, `L`, or the head.  For every
  head run, one of: (0) `σ` is untouched at the end and its neighbour ends in `H`; (i) `L = []`: the carry at step 0,
  `S H σ c s₁ → H c (σ c) s₁`; (ii) `L = [a]`: the fusion at step 0, `S a H σ s → a σ (H σ) s`; (iii) `L` has at
  least two entries: a fusion `S a Θ σ s → a σ (Θ σ) s` at a step `j ≥ 1`, `Θ` ending in `H`, with `a` TAINTED, and
  `σ` untouched at every term up to it.  So at a fusion the `a` that receives the bare counter is clean only
  in case (ii) (when the start's `a` is clean), and then the other receiver of the counter is `H` itself.  Why (iii): the
  neighbour of the counter reaches place 2 from place 3 or later only after being the step's `c`; the new neighbour is
  then `b c`, and the copy of `c` handed to `a` stays in front of it (`S` erases nothing).  `ftp_step`, `ft0_step`, `run_left`: the invariants.
* T2, ASCENT (`LT`, `LStep`, `LHd`, `er`, `lrm`, `LMono`; `lift_step`, `ascent`, `ascent_args`).  LABELLED TERMS: every
  leaf OCCURRENCE carries a rank (a natural number); the labelled step copies leaves with their ranks; `er` erases
  ranks; `lrm` is the rank of the rightmost leaf; `LMono`: every application `F G` has `lrm F ≤ lrm G`.  Every head
  run of `er T` is the erasure of a labelled run from `T` (`ascent`; conversely `lhd_er`), and `LMono` is kept: FIRING
  IS INCLUDED, nothing is inert, the ranks are arbitrary.  `ascent_args`: in every spine `E x₁ … x_m` at any depth of
  any term of the run, `lrm E ≤ lrm x_i`.  `lhd_ranks`: no new rank appears.  THREE RANKS: `start3 w σ X r` ranks the
  leaves of `w` 0, of `σ` 1, of `X` 2, of every entry of `r` 3; `ascent3`, and `no_descent`: no term of the run from
  `w σ X r` has an application `F G` with `F` ending in a leaf from `X` and `G` ending in a leaf from `w` or `σ`.
  THE HOLDER RIGHT OF THE COUNTER is this statement with `X := H`.
* `round_no_descent`: `SlotRound.round` ends at `w σ' X` on `l ++ r` (`σ' = S (tw S (k + 1))`, any `w`); in every head
  run from there, no application has a function part ending in a leaf of `X` and an argument ending in a leaf of `w`
  or of `σ'`.
* Kernel-checked steps: `touch_carry`, `touch_fusion` (cases (i), (ii)); `touch_tainted` (`S S b H σ ⇒ H σ (b H σ)`,
  2 steps: case (iii), the fusion's `a` is the holder itself); `wrap_called` (`S H σ y → H y (σ y)`: an escape, below).

THE CLASS.  `touch_left`: the holder is an ENTRY of the main spine directly in front of the counter entry, and is
recognised by a taint that `S` does not have (for instance "contains the atom `K`"); the conclusion is about the FIRST
step that consumes the counter entry, and about that step only.  `no_descent`: a start `w σ X r` read with the four
ranks; "material from `X`" means: a term whose RIGHTMOST leaf descends from a leaf of `X`.

THE DILEMMA (§319) IS NOT PROVED AS A NO-GO.  What is proved are its two structural halves, for the classes above.
In terms of its hypotheses: h1 (holder and counter are two adjacent entries) is the start shape of `touch_left` and
of `start3`; h2 (the unit put on the counter is clean) is read as "the `a` of the first touch is clean", and
`touch_left` then leaves case (ii) only; h3 (neither is fired before the increment) is NOT a hypothesis of any
theorem here: `no_descent` holds with firing, and `touch_left` describes the first touch whatever is fired.

ESCAPES (not excluded by anything here).
* AFTER the first touch nothing is claimed.  `wrap_called`: a holder wrapped as `S H` and fused with the old counter
  (case (ii): `S a (S H) σ s → a σ (S H σ) s`) hands the next argument to `H` bare when the fused entry is fired:
  `S H σ y → H y (σ y)`.  Fusion is not the end of the holder.
* Payload INSIDE the counter (for instance in its bottom, at its right end): all leaves of `σ` have one rank, and no
  entry is a holder; neither statement applies.
* The holder IS the counter; a third entry; a holder that is not an entry (inside the head part, or inside `X`).
* Material from `X` that does not END in an `X`-leaf (an `X`-part applied to something ending in a `w`- or `σ`-leaf
  is not `X`-ended) is not constrained by `no_descent`; and a new counter that ENDS in an `X`-leaf or a junk leaf may
  be taken as an argument by `X`-ended terms.
* A counter fired before it is incremented (the carry `σ c`, or `σ` at the head): `touch_left` lists the carry only at
  step 0 with `L = []`, but what a fused or carried counter does later is not covered.
* A holder with no taint (a pure-S holder among pure-S code): `touch_left` needs `tn H`; `first_touch` still gives
  fusion or carry with `Θ` ending in `H`, without the statement about `a`.

WHAT THIS IS NOT.  Not an impossibility theorem for a loop by a fixed program, and not the Dilemma: no statement says
that a holder which was fused can never be given the new counter.  `no_descent` says nothing about applications
INSIDE one block, about function parts ending in `w`- or `σ`-leaves, or about a start with another order of the
blocks.  The ranks are by origin of leaf occurrences along the labelled run, not a property of the erased term.
Nothing about machines or universality.
AFTER REVIEW (§322; this block corrects the prose above where they differ).  NOT "the two structural halves" of the
Dilemma: what is proved are two statements about its horns: on the left, a CLEAN receiver at the counter's first touch
forces start shape (ii) [so with h2, `touch_left` leaves (0) no touch, (i) the carry at step 0, or (ii)]; on the right,
`no_descent`.  In case (iii) "a tainted" does not mean the holder is in control: the taint may come from the entries in
front, or `a = q H` with `q` clean: `q_gets_both`: `S (S S) q H σ` reaches `q H σ (H (q H) σ)` in 3 steps: a clean `q`
receives both the holder and the bare counter at the first touch.  The lift of runs to labelled runs is proved for
`LMono` starts only.  `first_touch`'s first disjunct says only that the last term has the pattern.  STRONGER, added
below: `no_descent_strong`: no application has a function part CONTAINING a leaf of `X` or `r` and an argument ending in
a leaf of `w` or `σ`; a subterm ending in a `w`- or `σ`-leaf contains only such leaves.  THE ESCAPE `wrap_called` IS
CLOSED for a counter made on the left: `post_fusion`: the term after a case-(ii) fusion, `a` on `σ :: Θ σ :: s`, is
itself a `start3` shape with `X := Θ σ`, so nothing containing a leaf of the fused entry is ever applied to anything
ending in a leaf of `a` or of the bare `σ`; `lead_after_fusion` pins the lead's entries (new counter at place 1, fused
entry at place 4).  WHAT REMAINS (hand): the fused entry incrementing ITS OWN copy of the old counter ("Lemma B":
a closed `B` with `B H σ` reaching the input on the new counter with slot `G H σ⁺`), which nothing here forbids; or a
counter rebuilt with its rightmost leaf taken from the right side.  The statements are about ORIGINS of leaf
occurrences, not about erased terms.
-/

namespace FirstTouch
open GrowthWall (hd args hd_on args_on on_hd_args hdS_hd)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open GateLaw (RSuf)
open Adjacency (step_entries args_onS hd1)

/-! ## T1: FIRST-TOUCH -/

/-- If `Θ` ends in `A`, so does `b Θ`. -/
theorem rsuf_app {Θ A : Term} (b : Term) (h : RSuf Θ A) : RSuf (b ⬝ Θ) A := by
  induction h with
  | refl => exact .right .refl
  | right _ ih => exact .right ih

/-- `FT A B s t`: the entry list of `t` ends in `B :: s`, and the entry directly in front of that `B` ends in `A`. -/
def FT (A B : Term) (s : List Term) (t : Term) : Prop := ∃ L Θ, args t = L ++ Θ :: B :: s ∧ RSuf Θ A

/-- The fusion term: `S a Θ B s`, `Θ` ending in `A`. -/
def Fusion (A B : Term) (s : List Term) (t : Term) : Prop := ∃ a Θ, t = on S (a :: Θ :: B :: s) ∧ RSuf Θ A

/-- The carry term: `S Θ B c s₁` with `s = c :: s₁`, `Θ` ending in `A`. -/
def Carry (A B : Term) (s : List Term) (t : Term) : Prop :=
  ∃ Θ c s₁, s = c :: s₁ ∧ t = on S (Θ :: B :: c :: s₁) ∧ RSuf Θ A

theorem ft_start (A B : Term) (L s : List Term) (h : Term) : FT A B s (on h (L ++ A :: B :: s)) := by
  refine ⟨args h ++ L, A, ?_, .refl⟩
  rw [args_on, List.append_assoc]

theorem fusion_ft {A B : Term} {s : List Term} {t : Term} (h : Fusion A B s t) : FT A B s t := by
  obtain ⟨a, Θ, rfl, hΘ⟩ := h
  exact ⟨[a], Θ, args_onS _, hΘ⟩

theorem carry_ft {A B : Term} {s : List Term} {t : Term} (h : Carry A B s t) : FT A B s t := by
  obtain ⟨Θ, c, s₁, rfl, rfl, hΘ⟩ := h
  exact ⟨[], Θ, args_onS _, hΘ⟩

/-- The fusion step: `S a Θ B s → a B (Θ B) s`. -/
theorem fusion_next (a Θ B : Term) (s : List Term) :
    Hd 1 (on S (a :: Θ :: B :: s)) (on a (B :: (Θ ⬝ B) :: s)) := hd1 a Θ B s

/-- The carry step: `S Θ B c s₁ → Θ c (B c) s₁`. -/
theorem carry_next (Θ B c : Term) (s₁ : List Term) :
    Hd 1 (on S (Θ :: B :: c :: s₁)) (on Θ (c :: (B ⬝ c) :: s₁)) := hd1 Θ B c s₁

/-- Where the pair `Θ, B` stands in the step `S a b c r → a c (b c) r`: behind the first three entries; `Θ` is `c`;
`Θ` is `b` and `B` is `c`; or `Θ` is `a` and `B` is `b`. -/
theorem ft_cases {t u : Term} (hs : hdS t = true) (h : step? t = some u) {L s : List Term} {Θ B : Term}
    (hL : args t = L ++ Θ :: B :: s) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧ u = on a (c :: (b ⬝ c) :: r) ∧
      ((∃ L₀, L = a :: b :: c :: L₀ ∧ r = L₀ ++ Θ :: B :: s) ∨
       (L = [a, b] ∧ c = Θ ∧ r = B :: s) ∨
       (L = [a] ∧ b = Θ ∧ c = B ∧ r = s) ∨
       (L = [] ∧ a = Θ ∧ b = B ∧ s = c :: r)) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := step_entries hs h
  refine ⟨a, b, c, r, ht, hu, ?_⟩
  rw [ht, args_onS] at hL
  match L, hL with
  | [], hL =>
    simp only [List.nil_append, List.cons.injEq] at hL
    obtain ⟨e1, e2, e3⟩ := hL
    exact .inr (.inr (.inr ⟨rfl, e1, e2, e3.symm⟩))
  | [x], hL =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hL
    obtain ⟨e1, e2, e3, e4⟩ := hL
    subst e1
    exact .inr (.inr (.inl ⟨rfl, e2, e3, e4⟩))
  | [x, y], hL =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hL
    obtain ⟨e1, e2, e3, e4⟩ := hL
    subst e1; subst e2
    exact .inr (.inl ⟨rfl, e3, e4⟩)
  | x :: y :: z :: L₀, hL =>
    simp only [List.cons_append, List.cons.injEq] at hL
    obtain ⟨e1, e2, e3, e4⟩ := hL
    subst e1; subst e2; subst e3
    exact .inl ⟨L₀, rfl, e4⟩

/-- **FIRST-TOUCH, one step.**  From a term in which the entry in front of the untouched `B` ends in `A`, a head step
keeps that, or the term is the fusion term, or it is the carry term. -/
theorem ft_step {A B : Term} {s : List Term} {t u : Term} (hs : hdS t = true) (h : step? t = some u)
    (hF : FT A B s t) : FT A B s u ∨ Fusion A B s t ∨ Carry A B s t := by
  obtain ⟨L, Θ, hL, hΘ⟩ := hF
  obtain ⟨a, b, c, r, ht, hu, hc⟩ := ft_cases hs h hL
  rcases hc with ⟨L₀, -, e⟩ | ⟨-, e1, e2⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩
  · refine .inl ⟨args a ++ c :: (b ⬝ c) :: L₀, Θ, ?_, hΘ⟩
    rw [hu, args_on, e]; simp
  · refine .inl ⟨args a ++ [Θ], b ⬝ Θ, ?_, rsuf_app b hΘ⟩
    rw [hu, args_on, e1, e2]; simp
  · subst e1; subst e2; subst e3
    exact .inr (.inl ⟨a, b, ht, hΘ⟩)
  · subst e1; subst e2
    exact .inr (.inr ⟨a, c, r, e3, ht, hΘ⟩)

/-- One step back along a run: head runs are deterministic. -/
theorem hd_succ_inv {i : Nat} {t t₁ w : Term} (h : Hd (i + 1) t w) (h1 : step? t = some t₁) : Hd i t₁ w := by
  cases h with
  | step h1' _ h2 =>
    have e := Option.some.inj (h1'.symm.trans h1)
    rw [← e]; exact h2

/-- Runs with an invariant `P` that each step keeps unless the term is an `R` term: `P` holds at the end, or some term
of the run is an `R` term and `P` holds at every term up to and including it. -/
theorem until_run {P R : Term → Prop} (hstep : ∀ t u, hdS t = true → step? t = some u → P t → P u ∨ R t) :
    ∀ {n : Nat} {t v : Term}, Hd n t v → P t →
      P v ∨ ∃ j w, j < n ∧ Hd j t w ∧ R w ∧ ∀ i w', i ≤ j → Hd i t w' → P w' := by
  intro n t v h
  induction h with
  | refl _ => exact .inl
  | @step n t t₁ t' h1 hs _ ih =>
    intro hP
    rcases hstep t t₁ hs h1 hP with h | h
    · rcases ih h with h | ⟨j, w, hj, hw, hc, hall⟩
      · exact .inl h
      · refine .inr ⟨j + 1, w, Nat.succ_lt_succ hj, .step h1 hs hw, hc, ?_⟩
        intro i w' hi hw'
        cases i with
        | zero => cases hw'; exact hP
        | succ i => exact hall i w' (Nat.le_of_succ_le_succ hi) (hd_succ_inv hw' h1)
    · refine .inr ⟨0, t, Nat.succ_pos n, .refl _, h, ?_⟩
      intro i w' hi hw'
      cases i with
      | zero => cases hw'; exact hP
      | succ i => exact absurd hi (Nat.not_succ_le_zero i)

/-- **FIRST-TOUCH, runs.**  Along a head run from an `FT` term: the last term is `FT` (the entry in front of the
untouched `B` ends in `A`), or some term `w` of the run is the fusion term or the carry term, and every term of the
run up to `w` is `FT`. -/
theorem first_touch {A B : Term} {s : List Term} {n : Nat} {t v : Term} (h : Hd n t v) (hF : FT A B s t) :
    FT A B s v ∨ ∃ j w, j < n ∧ Hd j t w ∧ (Fusion A B s w ∨ Carry A B s w) ∧
      ∀ i w', i ≤ j → Hd i t w' → FT A B s w' :=
  until_run (fun _ _ hs h1 hP => ft_step hs h1 hP) h hF

/-! ## T3, the holder LEFT of the counter: who receives the bare counter at its first touch -/

section taint
variable {tn : Term → Prop}

theorem rsuf_tn (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {Θ H : Term} (h : RSuf Θ H) : tn H → tn Θ := by
  induction h with
  | refl => exact id
  | right _ ih => exact fun t => ih ((happ _ _).2 (.inr t))

theorem tn_on_head (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) : ∀ (l : List Term) (h : Term), tn h → tn (on h l)
  | [], _, t => t
  | x :: l, h, t => tn_on_head happ l (h ⬝ x) ((happ _ _).2 (.inl t))

theorem tn_on_mem (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) :
    ∀ (l : List Term) (h : Term) {x : Term}, x ∈ l → tn x → tn (on h l)
  | y :: l, h, x, hx, t => by
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact tn_on_head happ l (h ⬝ x) ((happ _ _).2 (.inr t))
    · exact tn_on_mem happ l (h ⬝ y) hx t

theorem tn_on_elim (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) :
    ∀ (l : List Term) (h : Term), tn (on h l) → tn h ∨ ∃ x ∈ l, tn x
  | [], _, t => .inl t
  | y :: l, h, t => by
    rcases tn_on_elim happ l (h ⬝ y) t with t | ⟨x, hx, t⟩
    · rcases (happ _ _).1 t with t | t
      · exact .inl t
      · exact .inr ⟨y, List.mem_cons_self .., t⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, t⟩

/-- The neighbour of the untouched `σ` ends in `H`, and the part of the term in front of the neighbour is tainted. -/
def FTp (tn : Term → Prop) (H σ : Term) (s : List Term) (t : Term) : Prop :=
  ∃ L Θ, args t = L ++ Θ :: σ :: s ∧ RSuf Θ H ∧ tn (on (hd t) L)

/-- The holder `H` itself is still the neighbour of the untouched `σ`, behind at least two entries. -/
def FT0 (H σ : Term) (s : List Term) (t : Term) : Prop := ∃ L, args t = L ++ H :: σ :: s ∧ 2 ≤ L.length

/-- The tainted fusion term: `S a Θ σ s` with `Θ` ending in `H` and `a` tainted. -/
def FusionT (tn : Term → Prop) (H σ : Term) (s : List Term) (t : Term) : Prop :=
  ∃ a Θ, t = on S (a :: Θ :: σ :: s) ∧ RSuf Θ H ∧ tn a

theorem ftp_step (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hS : ¬ tn S) {H σ : Term} (tH : tn H) {s : List Term}
    {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hF : FTp tn H σ s t) :
    FTp tn H σ s u ∨ FusionT tn H σ s t := by
  obtain ⟨L, Θ, hL, hΘ, hp⟩ := hF
  rw [hdS_hd hs] at hp
  obtain ⟨a, b, c, r, ht, hu, hc⟩ := ft_cases hs h hL
  have hdu : hd u = hd a := by rw [hu, hd_on]
  rcases hc with ⟨L₀, e0, e⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, -, -, -⟩
  · refine .inl ⟨args a ++ c :: (b ⬝ c) :: L₀, Θ, ?_, hΘ, ?_⟩
    · rw [hu, args_on, e]; simp
    · rw [hdu, ← Adjacency.on_spine]
      rw [e0] at hp
      rcases tn_on_elim happ _ _ hp with t0 | ⟨x, hx, tx⟩
      · exact absurd t0 hS
      · rcases List.mem_cons.1 hx with e | hx
        · subst e; exact tn_on_head happ _ _ tx
        · rcases List.mem_cons.1 hx with e | hx
          · subst e
            exact tn_on_mem happ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((happ _ _).2 (.inl tx))
          · rcases List.mem_cons.1 hx with e | hx
            · subst e; exact tn_on_mem happ _ _ (List.mem_cons_self ..) tx
            · exact tn_on_mem happ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) tx
  · refine .inl ⟨args a ++ [Θ], b ⬝ Θ, ?_, rsuf_app b hΘ, ?_⟩
    · rw [hu, args_on, e1, e2]; simp
    · rw [hdu, ← Adjacency.on_spine]
      exact tn_on_mem happ _ _ (List.mem_cons_self ..) (rsuf_tn happ hΘ tH)
  · subst e1; subst e2; subst e3
    rw [e0] at hp
    rcases (happ _ _).1 hp with t0 | ta
    · exact absurd t0 hS
    · exact .inr ⟨a, b, ht, hΘ, ta⟩
  · rw [e0] at hp
    exact absurd hp hS

theorem ft0_step (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {H σ : Term} (tH : tn H) {s : List Term}
    {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hF : FT0 H σ s t) :
    FT0 H σ s u ∨ FTp tn H σ s u := by
  obtain ⟨L, hL, h2⟩ := hF
  obtain ⟨a, b, c, r, ht, hu, hc⟩ := ft_cases hs h hL
  have hdu : hd u = hd a := by rw [hu, hd_on]
  rcases hc with ⟨L₀, e0, e⟩ | ⟨e0, e1, e2⟩ | ⟨e0, -, -, -⟩ | ⟨e0, -, -, -⟩
  · refine .inl ⟨args a ++ c :: (b ⬝ c) :: L₀, ?_, ?_⟩
    · rw [hu, args_on, e]; simp
    · rw [List.length_append]
      exact Nat.le_trans (Nat.le_add_left 2 L₀.length) (Nat.le_add_left _ _)
  · refine .inr ⟨args a ++ [H], b ⬝ H, ?_, .right .refl, ?_⟩
    · rw [hu, args_on, e1, e2]; simp
    · rw [hdu, ← Adjacency.on_spine]
      exact tn_on_mem happ _ _ (List.mem_cons_self ..) tH
  · rw [e0] at h2; exact absurd h2 (Nat.not_succ_le_self 1)
  · rw [e0] at h2; exact absurd h2 (Nat.not_succ_le_zero 1)

theorem ft_of_left {H σ : Term} {s : List Term} {t : Term} (h : FT0 H σ s t ∨ FTp tn H σ s t) : FT H σ s t := by
  rcases h with ⟨L, hL, -⟩ | ⟨L, Θ, hL, hΘ, -⟩
  · exact ⟨L, H, hL, .refl⟩
  · exact ⟨L, Θ, hL, hΘ⟩

/-- Runs from a term at which the holder is the neighbour behind at least two entries, or the part in front of the
neighbour is tainted: that is kept, or some term of the run is the tainted fusion term (and it is kept up to it). -/
theorem run_left (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hS : ¬ tn S) {H σ : Term} (tH : tn H) {s : List Term}
    {n : Nat} {t v : Term} (h : Hd n t v) (hF : FT0 H σ s t ∨ FTp tn H σ s t) :
    (FT0 H σ s v ∨ FTp tn H σ s v) ∨ ∃ j w, j < n ∧ Hd j t w ∧ FusionT tn H σ s w ∧
      ∀ i w', i ≤ j → Hd i t w' → (FT0 H σ s w' ∨ FTp tn H σ s w') := by
  refine until_run (P := fun t => FT0 H σ s t ∨ FTp tn H σ s t) ?_ h hF
  intro t u hs h1 hF
  rcases hF with hF | hF
  · exact .inl (ft0_step happ tH hs h1 hF)
  · rcases ftp_step happ hS tH hs h1 hF with h | h
    · exact .inl (.inr h)
    · exact .inr h

/-- **THE FIRST TOUCH OF THE COUNTER, HOLDER ON ITS LEFT.**  `tn` is a taint (`happ`) that is false on `S`; the holder
`H` is tainted; the start has the entries `L ++ H :: σ :: s` (nothing is assumed about `σ`, `s`, `L` or the head).
For every head run from the start, one of:
* the counter is untouched at the end: the entries of `v` end in `Θ :: σ :: s` with `Θ` ending in `H`;
* `L = []`: the carry at step 0, `S H σ c s₁ → H c (σ c) s₁` (the holder is the first entry);
* `L = [a]`: the fusion at step 0, `S a H σ s → a σ (H σ) s`;
* `L` has at least two entries: a fusion at a step `j ≥ 1`, `S a Θ σ s → a σ (Θ σ) s`, with `Θ` ending in `H` and
  `a` TAINTED; at every term up to that one the counter is untouched (`FT`). -/
theorem touch_left (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hS : ¬ tn S) {H σ : Term} (tH : tn H)
    {L s : List Term} {t₀ : Term} (h0 : args t₀ = L ++ H :: σ :: s) {n : Nat} {v : Term} (h : Hd n t₀ v) :
    (∃ L' Θ, args v = L' ++ Θ :: σ :: s ∧ RSuf Θ H) ∨
    (L = [] ∧ 0 < n ∧ ∃ c s₁, s = c :: s₁ ∧ t₀ = on S (H :: σ :: c :: s₁)) ∨
    (0 < n ∧ ∃ a, L = [a] ∧ t₀ = on S (a :: H :: σ :: s)) ∨
    (2 ≤ L.length ∧ ∃ j a Θ, 0 < j ∧ j < n ∧ Hd j t₀ (on S (a :: Θ :: σ :: s)) ∧ RSuf Θ H ∧ tn a ∧
      ∀ i w', i ≤ j → Hd i t₀ w' → FT H σ s w') := by
  cases h with
  | refl _ => exact .inl ⟨L, H, h0, .refl⟩
  | @step n _ t₁ _ h1 hs h2 =>
    obtain ⟨a, b, c, r, ht, hu, hc⟩ := ft_cases hs h1 h0
    have fin : FT0 H σ s t₁ ∨ FTp tn H σ s t₁ → 2 ≤ L.length →
        (∃ L' Θ, args v = L' ++ Θ :: σ :: s ∧ RSuf Θ H) ∨
        (L = [] ∧ 0 < n + 1 ∧ ∃ c s₁, s = c :: s₁ ∧ t₀ = on S (H :: σ :: c :: s₁)) ∨
        (0 < n + 1 ∧ ∃ a, L = [a] ∧ t₀ = on S (a :: H :: σ :: s)) ∨
        (2 ≤ L.length ∧ ∃ j a Θ, 0 < j ∧ j < n + 1 ∧ Hd j t₀ (on S (a :: Θ :: σ :: s)) ∧ RSuf Θ H ∧ tn a ∧
          ∀ i w', i ≤ j → Hd i t₀ w' → FT H σ s w') := by
      intro hF hlen
      rcases run_left happ hS tH h2 hF with h | ⟨j, w, hj, hw, ⟨a', Θ, rfl, hΘ, ta⟩, hall⟩
      · obtain ⟨L', Θ, hL', hΘ⟩ := ft_of_left h
        exact .inl ⟨L', Θ, hL', hΘ⟩
      · refine .inr (.inr (.inr ⟨hlen, j + 1, a', Θ, Nat.succ_pos j, Nat.succ_lt_succ hj, .step h1 hs hw, hΘ, ta, ?_⟩))
        intro i w' hi hw'
        cases i with
        | zero => cases hw'; exact ⟨L, H, h0, .refl⟩
        | succ i => exact ft_of_left (hall i w' (Nat.le_of_succ_le_succ hi) (hd_succ_inv hw' h1))
    have hdu : hd t₁ = hd a := by rw [hu, hd_on]
    rcases hc with ⟨L₀, e0, e⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · refine fin (.inl ⟨args a ++ c :: (b ⬝ c) :: L₀, ?_, ?_⟩) (by rw [e0]; exact Nat.le_add_left 2 _)
      · rw [hu, args_on, e]; simp
      · rw [List.length_append]
        exact Nat.le_trans (Nat.le_add_left 2 L₀.length) (Nat.le_add_left _ _)
    · refine fin (.inr ⟨args a ++ [H], b ⬝ H, ?_, .right .refl, ?_⟩) (by rw [e0]; exact Nat.le_refl 2)
      · rw [hu, args_on, e1, e2]; simp
      · rw [hdu, ← Adjacency.on_spine]
        exact tn_on_mem happ _ _ (List.mem_cons_self ..) tH
    · subst e1; subst e2; subst e3
      exact .inr (.inr (.inl ⟨Nat.succ_pos n, a, e0, ht⟩))
    · subst e1; subst e2
      exact .inr (.inl ⟨e0, Nat.succ_pos n, c, r, e3, ht⟩)

end taint

/-! ## T2: ASCENT for arbitrary ranks of leaf occurrences -/

/-- Labelled terms: every leaf occurrence carries a rank. -/
inductive LT
  | S (k : Nat)
  | K (k : Nat)
  | I (k : Nat)
  | app : LT → LT → LT

/-- Erase the ranks. -/
def er : LT → Term
  | .S _ => Term.S
  | .K _ => Term.K
  | .I _ => Term.I
  | .app F G => er F ⬝ er G

/-- The rank of the rightmost leaf. -/
def lrm : LT → Nat
  | .S k => k
  | .K k => k
  | .I k => k
  | .app _ G => lrm G

/-- Every application `F G` has `lrm F ≤ lrm G`. -/
def LMono : LT → Prop
  | .app F G => lrm F ≤ lrm G ∧ LMono F ∧ LMono G
  | _ => True

/-- A labelled spine. -/
def lon (H : LT) (L : List LT) : LT := L.foldl LT.app H

/-- The labelled head step `S a b c r → a c (b c) r`: the leaves are copied with their ranks. -/
inductive LStep : LT → LT → Prop
  | mk (k : Nat) (A B C : LT) (R : List LT) : LStep (lon (.S k) (A :: B :: C :: R)) (lon A (C :: .app B C :: R))

/-- `n` labelled head steps. -/
inductive LHd : Nat → LT → LT → Prop
  | refl (T : LT) : LHd 0 T T
  | step {n : Nat} {T T₁ T' : LT} : LStep T T₁ → LHd n T₁ T' → LHd (n + 1) T T'

/-- Labelled subterms. -/
inductive LOcc (P : LT) : LT → Prop
  | refl : LOcc P P
  | left {F : LT} (X : LT) : LOcc P F → LOcc P (.app F X)
  | right (F : LT) {X : LT} : LOcc P X → LOcc P (.app F X)

theorem er_lon : ∀ (L : List LT) (H : LT), er (lon H L) = on (er H) (L.map er)
  | [], _ => rfl
  | X :: L, H => er_lon L (.app H X)

/-- A labelled term over a spine is a labelled spine. -/
theorem lt_inv : ∀ (l : List Term) (h : Term) (T : LT), er T = on h l →
    ∃ H L, T = lon H L ∧ er H = h ∧ L.map er = l
  | [], _, T, e => ⟨T, [], rfl, e, rfl⟩
  | x :: l, h, T, e => by
    obtain ⟨H', L, rfl, e1, e2⟩ := lt_inv l (h ⬝ x) T e
    cases H' with
    | app H X =>
      have e1' : er H ⬝ er X = h ⬝ x := e1
      injection e1' with e3 e4
      refine ⟨H, X :: L, rfl, e3, ?_⟩
      show er X :: L.map er = x :: l
      rw [e4, e2]
    | S k => have e1' : Term.S = h ⬝ x := e1; cases e1'
    | K k => have e1' : Term.K = h ⬝ x := e1; cases e1'
    | I k => have e1' : Term.I = h ⬝ x := e1; cases e1'

theorem lmono_head : ∀ (R : List LT) (H : LT), LMono (lon H R) → LMono H
  | [], _, m => m
  | X :: R, H, m => (lmono_head R (.app H X) m).2.1

/-- Replace the head part by one whose rightmost rank is not larger. -/
theorem lmono_swap : ∀ (R : List LT) (H H' : LT), LMono (lon H R) → LMono H' → lrm H' ≤ lrm H → LMono (lon H' R)
  | [], _, _, _, m', _ => m'
  | X :: R, H, H', m, m', le =>
    have mx := lmono_head R (.app H X) m
    lmono_swap R (.app H X) (.app H' X) m ⟨Nat.le_trans le mx.1, m', mx.2.2⟩ (Nat.le_refl _)

/-- One head step of the erased term is one labelled step, and it keeps `LMono`. -/
theorem lift_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (T : LT) (e : er T = t) (m : LMono T) :
    ∃ U, LStep T U ∧ er U = u ∧ LMono U := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := step_entries hs h
  rw [ht] at e
  obtain ⟨H, L, rfl, e1, e2⟩ := lt_inv _ _ T e
  cases H with
  | app F X => have e1' : er F ⬝ er X = Term.S := e1; cases e1'
  | K k => have e1' : Term.K = Term.S := e1; cases e1'
  | I k => have e1' : Term.I = Term.S := e1; cases e1'
  | S k =>
    match L, e2 with
    | [], e2 => cases e2
    | [_], e2 => simp at e2
    | [_, _], e2 => simp at e2
    | A :: B :: C :: R, e2 =>
      have e2' : er A :: er B :: er C :: R.map er = a :: b :: c :: r := e2
      simp only [List.cons.injEq] at e2'
      obtain ⟨ea, eb, ec, er'⟩ := e2'
      have m0 : LMono (.app (.app (.app (.S k) A) B) C) := lmono_head R _ m
      obtain ⟨hBC, ⟨hAB, ⟨-, -, mA⟩, mB⟩, mC⟩ := m0
      refine ⟨lon A (C :: .app B C :: R), .mk k A B C R, ?_, ?_⟩
      · rw [hu, er_lon, ← ea, ← eb, ← ec, ← er']; rfl
      · exact lmono_swap R (.app (.app (.app (.S k) A) B) C) (.app (.app A C) (.app B C)) m
          ⟨Nat.le_refl _, ⟨Nat.le_trans hAB hBC, mA, mC⟩, ⟨hBC, mB, mC⟩⟩ (Nat.le_refl _)

/-- **ASCENT.**  Every head run of the erased term is the erasure of a labelled run, and `LMono` is kept along it:
in every term of the run, every application `F G` has `lrm F ≤ lrm G`.  Firing is included: nothing is inert. -/
theorem ascent : ∀ {n : Nat} {t v : Term}, Hd n t v → ∀ T : LT, er T = t → LMono T →
    ∃ V, LHd n T V ∧ er V = v ∧ LMono V := by
  intro n t v h
  induction h with
  | refl _ => exact fun T e m => ⟨T, .refl T, e, m⟩
  | step h1 hs _ ih =>
    intro T e m
    obtain ⟨U, hU, eU, mU⟩ := lift_step hs h1 T e m
    obtain ⟨V, hV, eV, mV⟩ := ih U eU mU
    exact ⟨V, .step hU hV, eV, mV⟩

theorem lmono_occ {P T : LT} (h : LOcc P T) (m : LMono T) : LMono P := by
  induction h with
  | refl => exact m
  | left _ _ ih => exact ih m.2.1
  | right _ _ ih => exact ih m.2.2

/-- In an `LMono` spine every entry ends at least as high as the head part. -/
theorem lmono_spine : ∀ (L : List LT) (E : LT), LMono (lon E L) → ∀ x ∈ L, lrm E ≤ lrm x
  | X :: L, E, m, x, hx => by
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact (lmono_head L (.app E x) m).1
    · exact Nat.le_trans (lmono_head L (.app E X) m).1 (lmono_spine L (.app E X) m x hx)

/-- **ASCENT, the argument form.**  In every term of the run, in every spine `E x₁ … x_m` at any depth, each `x_i`
ends in a leaf whose rank is at least the rank of the leaf in which `E` ends. -/
theorem ascent_args {n : Nat} {v : Term} {T : LT} (h : Hd n (er T) v) (m : LMono T) :
    ∃ V, LHd n T V ∧ er V = v ∧ ∀ E L, LOcc (lon E L) V → ∀ x ∈ L, lrm E ≤ lrm x := by
  obtain ⟨V, hV, eV, mV⟩ := ascent h T rfl m
  exact ⟨V, hV, eV, fun E L ho => lmono_spine L E (lmono_occ ho mV)⟩

/-- Give every leaf of `t` the rank `k`. -/
def cst (k : Nat) : Term → LT
  | Term.S => .S k
  | Term.K => .K k
  | Term.I => .I k
  | f ⬝ g => .app (cst k f) (cst k g)

theorem er_cst (k : Nat) : ∀ t : Term, er (cst k t) = t
  | Term.S => rfl
  | Term.K => rfl
  | Term.I => rfl
  | f ⬝ g => by show er (cst k f) ⬝ er (cst k g) = f ⬝ g; rw [er_cst k f, er_cst k g]

theorem lrm_cst (k : Nat) : ∀ t : Term, lrm (cst k t) = k
  | Term.S => rfl
  | Term.K => rfl
  | Term.I => rfl
  | _ ⬝ g => lrm_cst k g

theorem lmono_cst (k : Nat) : ∀ t : Term, LMono (cst k t)
  | Term.S => trivial
  | Term.K => trivial
  | Term.I => trivial
  | f ⬝ g => ⟨by rw [lrm_cst, lrm_cst]; exact Nat.le_refl k, lmono_cst k f, lmono_cst k g⟩

/-- The callback start `w σ X r` with the ranks 0 (`w`), 1 (`σ`), 2 (`X`), 3 (every entry of `r`). -/
def start3 (w σ X : Term) (r : List Term) : LT := lon (.app (.app (cst 0 w) (cst 1 σ)) (cst 2 X)) (r.map (cst 3))

theorem er_start3 (w σ X : Term) (r : List Term) : er (start3 w σ X r) = on w (σ :: X :: r) := by
  show er (lon _ _) = on (w ⬝ σ ⬝ X) r
  rw [er_lon]
  show on (er (cst 0 w) ⬝ er (cst 1 σ) ⬝ er (cst 2 X)) _ = _
  rw [er_cst, er_cst, er_cst, List.map_map]
  congr 1
  induction r with
  | nil => rfl
  | cons x r ih => show er (cst 3 x) :: _ = x :: r; rw [er_cst, ih]

theorem lmono_tail3 : ∀ (r : List Term) (E : LT), LMono E → lrm E ≤ 3 → LMono (lon E (r.map (cst 3)))
  | [], _, m, _ => m
  | x :: r, E, m, le =>
    lmono_tail3 r (.app E (cst 3 x)) ⟨by rw [lrm_cst]; exact le, m, lmono_cst 3 x⟩ (by show lrm (cst 3 x) ≤ 3; rw [lrm_cst]; exact Nat.le_refl 3)

theorem lmono_start3 (w σ X : Term) (r : List Term) : LMono (start3 w σ X r) := by
  refine lmono_tail3 r _ ⟨?_, ⟨?_, lmono_cst 0 w, lmono_cst 1 σ⟩, lmono_cst 2 X⟩ ?_
  · show lrm (cst 1 σ) ≤ lrm (cst 2 X); rw [lrm_cst, lrm_cst]; exact Nat.le_succ 1
  · rw [lrm_cst, lrm_cst]; exact Nat.le_succ 0
  · show lrm (cst 2 X) ≤ 3; rw [lrm_cst]; exact Nat.le_succ 2

/-- **ASCENT WITH THREE RANKS** (four with the rest).  In every term of every head run from `w σ X r`, read with the
ranks of the leaf occurrences copied along the run (0 from `w`, 1 from `σ`, 2 from `X`, 3 from `r`): in every spine
`E x₁ … x_m`, at any depth, every `x_i` ends in a leaf of rank at least the rank of the leaf in which `E` ends. -/
theorem ascent3 (w σ X : Term) (r : List Term) {n : Nat} {v : Term} (h : Hd n (on w (σ :: X :: r)) v) :
    ∃ V, LHd n (start3 w σ X r) V ∧ er V = v ∧ ∀ E L, LOcc (lon E L) V → ∀ x ∈ L, lrm E ≤ lrm x := by
  rw [← er_start3] at h
  exact ascent_args h (lmono_start3 w σ X r)

/-- **X-MATERIAL NEVER TAKES σ-MATERIAL AS AN ARGUMENT.**  With the ranks of `ascent3`: no term of the run has an
application `F G` in which `F` ends in a leaf from `X` (rank 2) and `G` ends in a leaf from `w` or `σ` (rank ≤ 1). -/
theorem no_descent (w σ X : Term) (r : List Term) {n : Nat} {v : Term} (h : Hd n (on w (σ :: X :: r)) v) :
    ∃ V, LHd n (start3 w σ X r) V ∧ er V = v ∧ ∀ F G, LOcc (.app F G) V → lrm F = 2 → 2 ≤ lrm G := by
  obtain ⟨V, hV, eV, hA⟩ := ascent3 w σ X r h
  refine ⟨V, hV, eV, fun F G ho e => ?_⟩
  have := hA F [G] ho G (List.mem_cons_self ..)
  rw [e] at this; exact this

/-! ## Where the ranks come from: the labelled step makes no new rank -/

/-- Some leaf of the labelled term has rank `k`. -/
def HasR (k : Nat) : LT → Prop
  | .S j => j = k
  | .K j => j = k
  | .I j => j = k
  | .app F G => HasR k F ∨ HasR k G

theorem hasr_lon_head {k : Nat} : ∀ (L : List LT) (H : LT), HasR k H → HasR k (lon H L)
  | [], _, h => h
  | X :: L, H, h => hasr_lon_head L (.app H X) (.inl h)

theorem hasr_lon_mem {k : Nat} : ∀ (L : List LT) (H : LT) {x : LT}, x ∈ L → HasR k x → HasR k (lon H L)
  | Y :: L, H, x, hx, h => by
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact hasr_lon_head L (.app H x) (.inr h)
    · exact hasr_lon_mem L (.app H Y) hx h

theorem hasr_lon_elim {k : Nat} : ∀ (L : List LT) (H : LT), HasR k (lon H L) → HasR k H ∨ ∃ x ∈ L, HasR k x
  | [], _, h => .inl h
  | Y :: L, H, h => by
    rcases hasr_lon_elim L (.app H Y) h with h | ⟨x, hx, h⟩
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨Y, List.mem_cons_self .., h⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem lstep_ranks {k : Nat} {T U : LT} (h : LStep T U) (hk : HasR k U) : HasR k T := by
  cases h with
  | mk j A B C R =>
    have hk' : HasR k (lon (.app (.app A C) (.app B C)) R) := hk
    show HasR k (lon (.app (.app (.app (.S j) A) B) C) R)
    rcases hasr_lon_elim R _ hk' with h | ⟨x, hx, h⟩
    · refine hasr_lon_head R _ ?_
      rcases h with (h | h) | (h | h)
      · exact .inl (.inl (.inr h))
      · exact .inr h
      · exact .inl (.inr h)
      · exact .inr h
    · exact hasr_lon_mem R _ hx h

/-- Every rank that occurs in a term of the labelled run occurs in its start. -/
theorem lhd_ranks {k : Nat} {n : Nat} {T V : LT} (h : LHd n T V) : HasR k V → HasR k T := by
  induction h with
  | refl _ => exact id
  | step h1 _ ih => exact fun hk => lstep_ranks h1 (ih hk)

/-- A labelled step erases to a head step. -/
theorem lstep_er {T U : LT} (h : LStep T U) : step? (er T) = some (er U) ∧ hdS (er T) = true := by
  cases h with
  | mk j A B C R =>
    rw [er_lon, er_lon]
    exact ⟨Adjacency.step_of (er A) (er B) (er C) (R.map er), ParityReader.hdS_foldl _ rfl⟩

/-- A labelled run erases to a head run of the same length. -/
theorem lhd_er {n : Nat} {T V : LT} (h : LHd n T V) : Hd n (er T) (er V) := by
  induction h with
  | refl _ => exact .refl _
  | step h1 _ ih => exact .step (lstep_er h1).1 (lstep_er h1).2 ih

/-! ## The proved round, read with the ranks -/

/-- **AFTER THE PROVED ROUND.**  `SlotRound.round` ends at `w σ' X` on `l ++ r` (`σ' = S (tw S (k + 1))`, any `w`).
In every head run from there, with the ranks 0 (`w`), 1 (`σ'`), 2 (`X`), 3 (`l ++ r`) copied along the run: no
application has a function part ending in a leaf of `X` and an argument ending in a leaf of `w` or of `σ'`. -/
theorem round_no_descent (P w : Term) {k n : Nat} (hk : 1 ≤ k) (hn : k + 3 ≤ n) : ∃ X l, ∀ r,
    Hd (34 * k + 37) (on (SlotRound.Zl (PausedCounter.tw P n) w ⬝ (S ⬝ PausedCounter.tw S k)) r)
      (on (w ⬝ (S ⬝ PausedCounter.tw S (k + 1)) ⬝ X) (l ++ r)) ∧
    ∀ {m : Nat} {v : Term}, Hd m (on (w ⬝ (S ⬝ PausedCounter.tw S (k + 1)) ⬝ X) (l ++ r)) v →
      ∃ V, LHd m (start3 w (S ⬝ PausedCounter.tw S (k + 1)) X (l ++ r)) V ∧ er V = v ∧
        ∀ F G, LOcc (.app F G) V → lrm F = 2 → 2 ≤ lrm G := by
  obtain ⟨X, l, h⟩ := SlotRound.round P w hk hn
  exact ⟨X, l, fun r => ⟨h r, fun hv => no_descent w _ X (l ++ r) hv⟩⟩

/-! ## Kernel-checked single steps (every piece symbolic): the three first touches, and one escape -/

/-- Case `L = []`: the carry at step 0. -/
theorem touch_carry (H σ c : Term) : Hd 1 (S ⬝ H ⬝ σ ⬝ c) (H ⬝ c ⬝ (σ ⬝ c)) := .of_runH rfl

/-- Case `L = [a]`: the fusion at step 0. -/
theorem touch_fusion (a H σ : Term) : Hd 1 (S ⬝ a ⬝ H ⬝ σ) (a ⬝ σ ⬝ (H ⬝ σ)) := .of_runH rfl

/-- Case `L = [S, b]`: the fusion at step 1; its `a` is the holder itself. -/
theorem touch_tainted (b H σ : Term) : Hd 2 (S ⬝ S ⬝ b ⬝ H ⬝ σ) (H ⬝ σ ⬝ (b ⬝ H ⬝ σ)) := .of_runH rfl

/-- ESCAPE (the fused entry is not dead).  A holder wrapped as `S H`, fused with the old counter, hands the NEXT
argument `y` to `H` bare: `S H σ y → H y (σ y)`. -/
theorem wrap_called (H σ y : Term) : Hd 1 (S ⬝ H ⬝ σ ⬝ y) (H ⬝ y ⬝ (σ ⬝ y)) := .of_runH rfl

/-! ## After the review (§322): the strong form of `no_descent`; the post-fusion term; the escape checked -/


/-- some leaf has rank ≥ k -/
def HasGe (k : Nat) : LT → Prop
  | .S j => k ≤ j
  | .K j => k ≤ j
  | .I j => k ≤ j
  | .app F G => HasGe k F ∨ HasGe k G

theorem hasge_lrm (k : Nat) : ∀ T : LT, LMono T → HasGe k T → k ≤ lrm T
  | .S _, _, h => h
  | .K _, _, h => h
  | .I _, _, h => h
  | .app F G, m, h => by
    rcases h with h | h
    · exact Nat.le_trans (hasge_lrm k F m.2.1 h) m.1
    · exact hasge_lrm k G m.2.2 h

/-- Strong no_descent: any function part containing ANY leaf of X or of r (rank ≥ 2) never takes an
argument ending in a leaf of w or σ; and every subterm ending in a w- or σ-leaf has only w- and σ-leaves. -/
theorem no_descent_strong (w σ X : Term) (r : List Term) {n : Nat} {v : Term}
    (h : Hd n (on w (σ :: X :: r)) v) :
    ∃ V, LHd n (start3 w σ X r) V ∧ er V = v ∧
      (∀ F G, LOcc (.app F G) V → HasGe 2 F → 2 ≤ lrm G) ∧
      (∀ P, LOcc P V → lrm P ≤ 1 → ¬ HasGe 2 P) := by
  rw [← er_start3] at h
  obtain ⟨V, hV, eV, mV⟩ := ascent h _ rfl (lmono_start3 w σ X r)
  refine ⟨V, hV, eV, fun F G ho hF => ?_, fun P ho hP hg => ?_⟩
  · have m := lmono_occ ho mV
    exact Nat.le_trans (hasge_lrm 2 F m.2.1 hF) m.1
  · have := hasge_lrm 2 P (lmono_occ ho mV) hg
    omega

open PausedCounter (un) in
section
theorem lead_after_fusion (Y H T : Term) :
    Hd 5 (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ Y) ⬝ S)) ⬝ SlotRound.T3) ⬝ (S ⬝ H) ⬝ (S ⬝ T))
      (on Y [S ⬝ un T, un T ⬝ (S ⬝ un T), S ⬝ T ⬝ un T, S ⬝ H ⬝ (S ⬝ T)]) := .of_runH rfl

-- (B) clean q handed BOTH the holder and the bare counter at the counter's first touch (case iii, a = q H)
theorem q_gets_both (q H σ : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ q ⬝ H ⬝ σ) (q ⬝ H ⬝ σ ⬝ (H ⬝ (q ⬝ H) ⬝ σ)) := .of_runH rfl

-- (C) the escape dies: no_descent read at the post-fusion term a σ (Θ σ) s
theorem post_fusion (a Θ σ : Term) (s : List Term) {m : Nat} {v : Term}
    (h : Hd (m + 1) (on S (a :: Θ :: σ :: s)) v) :
    ∃ V, FirstTouch.LHd m (FirstTouch.start3 a σ (Θ ⬝ σ) s) V ∧ FirstTouch.er V = v ∧
      ∀ F G, FirstTouch.LOcc (.app F G) V → FirstTouch.lrm F = 2 → 2 ≤ FirstTouch.lrm G := by
  have h1 := FirstTouch.hd_succ_inv h (Adjacency.step_of a Θ σ s)
  exact FirstTouch.no_descent a σ (Θ ⬝ σ) s h1

end

end FirstTouch
