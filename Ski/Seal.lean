import Ski.Routes
open Term HnfS
open SteeredLoop (on)

/-!
# Seal: when a rest can be sealed with a live entry across one entry: a reduction to the head run of the unit,
# families settled, a bridge to the zip, and the one open shape

Head reduction only (`ParityStack.Hd`).  Two inert marks: `K` stands for a rest, `I` for a live entry.  Every fixed
part is a pure S-term.  Every run below was derived by hand from `S a b c r → a c (b c) r` and is pinned by
`.of_runH rfl` with symbolic parameters, or is an induction over such runs, or a law proved over all head runs.

THE QUESTION.  Let `F` (a unit) and `σ` (an entry between) be BOTH FREE OF `K` AND `I`.  Can the head run from
`F K σ I` form the node `K ⬝ I` (the rest sealed with the live entry across the one entry `σ`)?  The freeness of `σ`
in `I` is needed: with `σ = I` the answer is yes at once (`header_needs_I_free`: `S S K I I ⇒¹ S I (K I) I`).  At the
atom `F = S` the answer is yes (`atomS_dangerA`, `Routes.seal_called`).

WHAT IS PROVED.
 * THE REDUCTION (`Danger`, `Clear`, `clear_step`, `clear_hd`, `no_I_node`, `clear_of_not_danger`).  `Danger` is the
   least class containing `K`, containing `S a b` when `a` or `b` is in it, and closed under head EXPANSION
   `a c (b c) r ↦ S a b c r` (any trailing entries `r`).  For every `m` free of `I` that is not dangerous, no term of
   the head run from `m ⬝ I` contains the node `K ⬝ I`.  The invariant `Clear` (no node `f ⬝ I` with `f` dangerous) is
   kept by every head step.  At `m = F K σ`: if `F K σ` is not dangerous, the answer is no.
 * THE CHARACTERISATION (`danger_step`, `danger_hd`, `danger_iff`, `Desc`, `danger_iff_desc`, `danger_aocc`,
   `safe_of_reach`).  Danger is decided by the head run of `F K σ` alone, without the live entry: `Danger x` iff the
   head run of `x` reaches `K` or a two-argument `S a b` with `a` or `b` dangerous (`danger_iff`); equivalently, a
   finite descent from `x` to `K` that runs a term to some two-argument `S a b` and moves to `a` or to `b`
   (`danger_iff_desc`).  A dangerous term is `K` or has `K` as an argument somewhere (`danger_aocc`).
 * THE FAMILIES SETTLED (`family_one`, `not_danger_one`, `family_reach`, `delivered_gate_clear`).  The answer is no
   for every `F` (free of `I`) whose own head run reaches a one-argument `S x` (`x` free of `K`): the rest is sealed
   with `σ` at the first step and is never an argument again.  It is also no at the delivered-gate unit
   `S (S (S (S S))) S`, for every `σ` free of `I`: the run of `F K σ` ends `K`-headed.
 * THE REFUTING CLASS (`DangerA`, `dangerA_danger`, `refute_of_dangerA`; pins `atomS_dangerous`, `atomS_dangerA`,
   `near_miss_danger`, `near_miss_dangerA`, `near_miss_run`).  `DangerA` follows first arguments only (and accepts
   `S a K`).  If `F K σ` is dangerous through first arguments, the answer is yes, with anything behind `I`.  The near
   miss `S (S S K) (S K) S I ⇒⁵ K I (S I) …` is such a case, with a copy of the rest in front of
   the last entry.  `Danger` is an over-approximation: its second-argument branch need not lead to a seal, so
   `¬ Danger (F K σ)` is sufficient for no and is not known to be necessary.
 * THE GATE AND THE BRIDGE (`Gt`, `gate`, `gate_K`, `gap_zip`, `delivered_gate_K`, `delivered_cu`, `sacrifice`,
   `occ_on_head`, `zip_round_gives_seal`, `no_I_three`, `zip_inst_needs_danger`, `no_zip_one`,
   `no_zip_one_uniform`, `header_needs_I_free`).  The gate `Gt Z = S (S S) (S Z)` calls its fixed part `Z` on `L`
   across ONE entry `w`: `Gt Z w L ⇒⁴ Z L (w L) (w (S Z w) L)`, `w` never at the head.  With `Z = cu h` it performs the
   round of the zip `Routes.zip` across one junk entry (`gap_zip`).  The handle delivered by `Routes.handle_delivered`
   puts TWO entries between the handle and the visitor; the gate skips one (`delivered_gate_K`, `delivered_cu`).
   THE BRIDGE: a fixed term `x` that performs the zip round `x h J v ⇒ⁿ Y (v (h v)) …` uniformly in `h`, `J` AND `v`
   would answer yes, at the single instance `h := K`, `J := σ`, `v := I` (`zip_round_gives_seal`).  A round that
   needs the structure of the handle, of the junk or of the visitor is not covered.  Corollary: no unit `S x′`
   (`x′` free of `K` and `I`) performs it, even at that single instance (`no_zip_one`, `no_zip_one_uniform`); more
   generally an `I`-free `x` with `x K σ` not dangerous does not (`zip_inst_needs_danger`).

STILL OPEN (a question, not a claim).  For pure S-terms `a`, `b`, `σ`: does some term of the head run from
`S a b K σ I` contain the node `K ⬝ I`?  Every other compound `F` free of `K` and `I` is settled: a compound pure `F`
has a head run that diverges, or ends at a one-argument `S x`, or ends at a two-argument `S a b` (it never reaches an
atom).  If it diverges, the answer is no (by hand, below); if it ends at `S x`, no (`family_reach`); if it ends at
`S a b`, the question at `F` is the question at `S a b` (by hand, below).  Sufficient for no: `¬ Danger (S a b K σ)`;
sufficient for yes: `DangerA (S a b K σ)`.

BY HAND (stated as such; not mechanized, used by no result in this file).  (1) The left-count invariance: a count of
the subtrees standing between the rest and the live entry in the leaf word, used to locate where `K ⬝ I` can form.
(2) The last-entry law: when a head run of positive length ends at a two-argument `S a b`, `a` is the last entry of the
term before and `b` ends with it, so the rightmost leaves of `a`, of `b` and of the start agree.  (3) The divergent
case: if the head run of `F` diverges, the run of `F K σ I` is that run with `K`, `σ`, `I` behind, and never contains
`K ⬝ I`.  (4) The reduction of `F` to its normal form: if the head run of `F` ends at `S a b`, the run of `F K σ I`
passes through `S a b K σ I` with no node `K ⬝ I` before it.

THE APPLIED STACK UNDER `Y` (`Uc`, `Uc_leaves`, `Ap`, `Jt`, `Ys`, `self_round`, `self_round_to`, `self_count`,
`self_exit`, `self_machine`).  The unit `Uc = S (S cu) S` (13 leaves) on BARE rests; the state `Ys r = Y (J (S r J))`,
`J = r (S r)`.  Every caller round pops ONE unit in 10 steps on 6 arguments and returns to the same shape
(`self_round`); from `n` units on any base `W`, the state of the base after exactly `10 n` steps on `6 n` arguments
(`self_count`), and `W` at the head after 5 more, its first argument its own handle `S W` (`self_exit`,
`self_machine`).  One count, no comparison.  Prior art: `BorrowCounter.unary_count` (a uniform applied unit, one pop
per caller round, 55 leaves, 14 steps and 9 arguments under `Y∘Q`); this is a cheaper variant, not new in kind.

WHAT THIS IS NOT.  Nothing here answers the open shape `S a b`.  No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand recount).  Every result elaborates with no `sorry` and no
`native_decide`; axioms `propext` and `Quot.sound` only (several use none).  The invariant `Clear` (no node `f ⬝ I`
with `f` dangerous) was re-derived by hand for the step `S a b c r → a c (b c) r`: a new node `a ⬝ I` or `b ⬝ I`
(only when `c = I`) is covered by the old node `S a b ⬝ I`; a new spine node `(a c (b c) r₁…r_j) ⬝ I` by the old node
`(S a b c r₁…r_j) ⬝ I` and closure of the danger class under head expansion; `(a c) ⬝ (b c)` has no `I` as argument.
The hypothesis that `m` is free of `I` is used exactly once: the start `m ⬝ I` has one node with argument `I`.  Hand
recount agrees: `gate` 4, `gap_zip` 7 (4 + 3), `delivered_cu` 5 (2 + 3), `delivered_gate_K` 6 (2 + 4), `sacrifice`
2, `self_round` 10 (5 + 2 + 3) on 6 arguments, `self_exit` 5, `near_miss_run` 5, `Uc` 13 leaves.  Scope: the danger
class is an over-approximation (its second-argument branch need not lead to a seal), so `¬ Danger (F K σ)` is
sufficient, not known to be necessary; the first-argument class `DangerA` refutes.  `family_one` is shallow (the rest
is sealed with `σ` at the first step and is never an argument again) and extends to every `F` whose own head run
reaches a one-argument `S x`; the question is thereby reduced to `F = S a b`.  The bridge `zip_round_gives_seal`
assumes the round for ALL `h`, `J`, `v` (it uses the single instance `K`, `σ`, `I`); a round that needs the structure
of the handle `h`, of `J`, or of the visitor is not covered.  The applied-stack count under `Y` is a cheaper variant
of `BorrowCounter.unary_count` (13-leaf unit, 10 steps and 6 arguments per round, against 55 leaves, 14 and 9 under
`Y∘Q`): one count, no comparison.  The open statement requires `F` and `σ` free of BOTH marks: with `σ = I` the
answer is yes at once (`S S K I I → S I (K I) I`).  The results `Desc`, `danger_iff_desc`, `not_danger_one`,
`family_reach`, `delivered_gate_clear`, `zip_inst_needs_danger`, `no_zip_one`, `no_zip_one_uniform` and
`header_needs_I_free` were contributed by the review itself: they are kernel-checked and gated, but have had no second
reading.
-/

namespace Seal
open ParityReader (hdS)
open ParityStack (Hd runH)
open WriteCompare (Occ)
open BorrowCounter (Y To a1 a2 a3)
open Routes (cu cu_rule)

/-! ## 1. The reduction -/

/-- **The danger class.**  `Danger f`: a node `f ⬝ I` is dangerous.  Least class with: `K`; `S a b` when `a` or `b`
is dangerous; and closed under head EXPANSION `a c (b c) r ↦ S a b c r` (any trailing entries `r`). -/
inductive Danger : Term → Prop
  | base : Danger K
  | left {a : Term} (b : Term) : Danger a → Danger (S ⬝ a ⬝ b)
  | right (a : Term) {b : Term} : Danger b → Danger (S ⬝ a ⬝ b)
  | back {a b c : Term} (r : List Term) : Danger (on (a ⬝ c ⬝ (b ⬝ c)) r) → Danger (on (S ⬝ a ⬝ b ⬝ c) r)

/-- The invariant: no node `f ⬝ I` with `f` dangerous. -/
def Clear (t : Term) : Prop := ∀ f, Occ (f ⬝ I) t → ¬ Danger f

/-- spine subterms with their position -/
theorem occ_on' {w : Term} : ∀ (r : List Term) (H : Term), Occ w (on H r) →
    Occ w H ∨ (∃ x ∈ r, Occ w x) ∨ (∃ pre y post, r = pre ++ y :: post ∧ w = on H pre ⬝ y)
  | [], _, h => .inl h
  | x :: r, H, h => by
    rcases occ_on' r (H ⬝ x) h with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, post, e1, e⟩
    · rcases Routes.occ_inv h1 with e | h3 | h3
      · exact .inr (.inr ⟨[], x, r, rfl, e⟩)
      · exact .inl h3
      · exact .inr (.inl ⟨x, List.mem_cons_self .., h3⟩)
    · exact .inr (.inl ⟨z, List.mem_cons_of_mem _ hz, h2⟩)
    · exact .inr (.inr ⟨x :: pre, y, post, by rw [e1]; rfl, e⟩)

theorem occ_in {x z : Term} {l : List Term} (Q : Term) (hz : z ∈ l) (h : Occ x z) : Occ x (on Q l) :=
  h.trans (Adjacency.occ_mem Q hz)

/-- **One step keeps `Clear`.** -/
theorem clear_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : Clear t) : Clear u := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have old : ∀ x, x ∈ a :: b :: c :: r → ∀ f, Occ (f ⬝ I) x → ¬ Danger f := by
    intro x hx f ho; rw [ht] at g; exact g f (occ_in S hx ho)
  -- the node `S a b ⬝ c` of the old term
  have nodeabc : Occ (S ⬝ a ⬝ b ⬝ c) t := by
    rw [ht]
    have := Adjacency.occ_prefix S [a, b, c] r
    exact this
  intro f ho
  rw [hu2] at ho
  rcases occ_on' r _ ho with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, post, e1, e⟩
  · rcases Routes.occ_inv h1 with e | h3 | h3
    · injection e with _ e2; cases e2
    · rcases Routes.occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        intro tf
        exact g (S ⬝ f ⬝ b) nodeabc (.left b tf)
      · exact old a (List.mem_cons_self ..) f h4
      · exact old c (by simp) f h4
    · rcases Routes.occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        intro tf
        exact g (S ⬝ a ⬝ f) nodeabc (.right a tf)
      · exact old b (by simp) f h4
      · exact old c (by simp) f h4
  · exact old z (by simp [hz]) f h2
  · injection e with e2 e3
    subst e2 e3 e1
    intro tf
    have tb : Danger (on (S ⬝ a ⬝ b ⬝ c) pre) := .back pre tf
    refine g _ ?_ tb
    rw [ht]
    have := Adjacency.occ_prefix S (a :: b :: c :: pre ++ [I]) post
    have e3 : on S (a :: b :: c :: pre ++ [I]) = on (S ⬝ a ⬝ b ⬝ c) pre ⬝ I := List.foldl_append ..
    have e4 : a :: b :: c :: pre ++ [I] ++ post = a :: b :: c :: (pre ++ I :: post) := by simp
    rw [e3] at this
    rw [e4] at this
    exact this

/-- **Along a run.** -/
theorem clear_hd {n : Nat} {t v : Term} (h : Hd n t v) : Clear t → Clear v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (clear_step h2 h1 g)

/-- An `I`-free term has no node `f ⬝ I`. -/
theorem no_I_node {m : Term} (hm : ¬ Routes.tI m) (f : Term) : ¬ Occ (f ⬝ I) m := by
  intro h
  have : ∀ {w x : Term}, Occ w x → Routes.tI w → Routes.tI x := by
    intro w x h
    induction h with
    | refl => exact id
    | left y _ ih => exact fun t => (Routes.tI_app _ y).2 (.inl (ih t))
    | right y _ ih => exact fun t => (Routes.tI_app y _).2 (.inr (ih t))
  exact hm (this h ((Routes.tI_app f I).2 (.inr rfl)))

/-- **THE REDUCTION.**  For any `I`-free `m` that is not dangerous, no term of the head run from `m ⬝ I` has the node
`K ⬝ I` (indeed no node `f ⬝ I` with `f` dangerous). -/
theorem clear_of_not_danger {m : Term} (hm : ¬ Routes.tI m) (hT : ¬ Danger m) {n : Nat} {v : Term}
    (h : Hd n (m ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  have g0 : Clear (m ⬝ I) := by
    intro f ho
    rcases Routes.occ_inv ho with e | h1 | h1
    · injection e with e1 _; subst e1; exact hT
    · exact absurd h1 (no_I_node hm f)
    · cases h1
  exact fun hk => clear_hd h g0 K hk .base

/-! ## 2. The characterisation: the head run of the term itself, without the live entry -/

/-- **Danger moves forward along a head step.** -/
theorem danger_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (ht : Danger t) : Danger u := by
  obtain ⟨a, b, c, r, e1, e2, -, -⟩ := Adjacency.step_entries hs h
  have hu : u = on (a ⬝ c ⬝ (b ⬝ c)) r := e2
  rw [hu]
  have key : ∀ x, Danger x → x = on S (a :: b :: c :: r) → Danger (on (a ⬝ c ⬝ (b ⬝ c)) r) := by
    intro x hx
    cases hx with
    | base =>
      intro e
      obtain ⟨p, q, e'⟩ := Routes.on_app_is_app r (S ⬝ a ⬝ b) c
      exact absurd (e.trans e') (by intro h; cases h)
    | left b' _ =>
      intro e
      have := congrArg GrowthWall.args e
      rw [Adjacency.args_onS] at this
      simp [GrowthWall.args] at this
    | right a' _ =>
      intro e
      have := congrArg GrowthWall.args e
      rw [Adjacency.args_onS] at this
      simp [GrowthWall.args] at this
    | @back a' b' c' r' h' =>
      intro e
      have e' : on S (a' :: b' :: c' :: r') = on S (a :: b :: c :: r) := e
      have := congrArg GrowthWall.args e'
      rw [Adjacency.args_onS, Adjacency.args_onS] at this
      injection this with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 h4
      subst h1 h2 h3 h4
      exact h'
  exact key t ht e1

/-- **Along a run.** -/
theorem danger_hd {n : Nat} {t v : Term} (h : Hd n t v) : Danger t → Danger v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (danger_step h2 h1 g)

/-- A dangerous term is `K` or has head `S`. -/
theorem danger_hdS {x : Term} (hx : Danger x) : x = K ∨ hdS x = true := by
  induction hx with
  | base => exact .inl rfl
  | left _ _ _ => exact .inr rfl
  | right _ _ _ => exact .inr rfl
  | back r _ _ => exact .inr (ParityReader.hdS_foldl r rfl)

/-- A dangerous term is `K` or has `K` as an ARGUMENT somewhere. -/
theorem danger_aocc {x : Term} (hx : Danger x) : x = K ∨ Adjacency.AOcc K x := by
  induction hx with
  | base => exact .inl rfl
  | @left a b _ ih =>
    rcases ih with e | ⟨f, hf⟩
    · subst e; exact .inr ⟨S, .left b .refl⟩
    · exact .inr ⟨f, .left b (.right S hf)⟩
  | @right a b _ ih =>
    rcases ih with e | ⟨f, hf⟩
    · subst e; exact .inr ⟨S ⬝ a, .refl⟩
    · exact .inr ⟨f, .right _ hf⟩
  | @back a b c r _ ih =>
    refine .inr ?_
    rcases ih with e | ⟨f, hf⟩
    · obtain ⟨p, q, e'⟩ := Routes.on_app_is_app r (a ⬝ c) (b ⬝ c)
      exact absurd (e.symm.trans e') (by intro h; cases h)
    have nodeabc : Occ (S ⬝ a ⬝ b ⬝ c) (on (S ⬝ a ⬝ b ⬝ c) r) := Adjacency.occ_prefix S [a, b, c] r
    have old : ∀ z, z ∈ a :: b :: c :: r → Occ (f ⬝ K) z → Adjacency.AOcc K (on (S ⬝ a ⬝ b ⬝ c) r) :=
      fun z hz ho => ⟨f, occ_in S hz ho⟩
    rcases occ_on' r _ hf with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, post, e1, e⟩
    · rcases Routes.occ_inv h1 with e | h3 | h3
      · injection e with _ e2; cases e2
      · rcases Routes.occ_inv h3 with e | h4 | h4
        · injection e with _ e2; subst e2; exact ⟨S ⬝ a ⬝ b, nodeabc⟩
        · exact old a (by simp) h4
        · exact old c (by simp) h4
      · rcases Routes.occ_inv h3 with e | h4 | h4
        · injection e with _ e2; subst e2; exact ⟨S ⬝ a ⬝ b, nodeabc⟩
        · exact old b (by simp) h4
        · exact old c (by simp) h4
    · exact old z (by simp [hz]) h2
    · injection e with _ e3
      subst e3 e1
      refine ⟨on (S ⬝ a ⬝ b ⬝ c) pre, ?_⟩
      have := Adjacency.occ_prefix S (a :: b :: c :: pre ++ [K]) post
      have e3 : on S (a :: b :: c :: pre ++ [K]) = on (S ⬝ a ⬝ b ⬝ c) pre ⬝ K := List.foldl_append ..
      have e4 : a :: b :: c :: pre ++ [K] ++ post = a :: b :: c :: (pre ++ K :: post) := by simp
      rw [e3] at this
      rw [e4] at this
      exact this

/-- **Sufficient conditions.**  If the head run of `m` reaches a term other than `K` in which `K` is no argument, or
a term that is neither `S`-headed nor `K`, then `m` is not dangerous. -/
theorem safe_of_reach {n : Nat} {m v : Term} (h : Hd n m v) (hK : v ≠ K)
    (hv : ¬ Adjacency.AOcc K v ∨ hdS v = false) : ¬ Danger m := by
  intro tm
  have tv := danger_hd h tm
  rcases hv with hv | hv
  · rcases danger_aocc tv with e | a
    · exact hK e
    · exact hv a
  · rcases danger_hdS tv with e | e
    · exact hK e
    · rw [e] at hv; cases hv

/-- one head step of a spine with an `S`-redex in front -/
theorem step_on (a b c : Term) (r : List Term) :
    Hd 1 (on (S ⬝ a ⬝ b ⬝ c) r) (on (a ⬝ c ⬝ (b ⬝ c)) r) := Adjacency.hd1 a b c r

/-- **Danger is the head run's own verdict.**  `Danger x` iff the head run of `x` reaches `K` or a two-argument
`S a b` with `a` or `b` dangerous. -/
theorem danger_iff (x : Term) :
    Danger x ↔ ∃ n v, Hd n x v ∧ (v = K ∨ ∃ a b, v = S ⬝ a ⬝ b ∧ (Danger a ∨ Danger b)) := by
  constructor
  · intro hx
    induction hx with
    | base => exact ⟨0, K, .refl _, .inl rfl⟩
    | left b ha _ => exact ⟨0, _, .refl _, .inr ⟨_, b, rfl, .inl ha⟩⟩
    | right a hb _ => exact ⟨0, _, .refl _, .inr ⟨a, _, rfl, .inr hb⟩⟩
    | @back a b c r _ ih =>
      obtain ⟨n, v, h, hv⟩ := ih
      exact ⟨1 + n, v, (step_on a b c r).trans h, hv⟩
  · rintro ⟨n, v, h, hv⟩
    have tv : Danger v := by
      rcases hv with e | ⟨a, b, e, ha | hb⟩
      · subst e; exact .base
      · subst e; exact .left b ha
      · subst e; exact .right a hb
    -- backward along the run
    clear hv
    induction h with
    | refl _ => exact tv
    | @step n t t₁ t' h1 hs _ ih =>
      have t1 := ih tv
      obtain ⟨a, b, c, r, e1, e2, -, -⟩ := Adjacency.step_entries hs h1
      have e2' : t₁ = on (a ⬝ c ⬝ (b ⬝ c)) r := e2
      have e1' : t = on (S ⬝ a ⬝ b ⬝ c) r := e1
      rw [e2'] at t1
      rw [e1']
      exact .back r t1

/-- descent: from `x`, run to a two-argument `S a b` and move to `a` or to `b`, finitely often, ending at `K` -/
inductive Desc : Term → Prop
  | here : Desc K
  | left {x a b : Term} {n : Nat} : Hd n x (S ⬝ a ⬝ b) → Desc a → Desc x
  | right {x a b : Term} {n : Nat} : Hd n x (S ⬝ a ⬝ b) → Desc b → Desc x

theorem danger_of_desc {x : Term} (h : Desc x) : Danger x := by
  induction h with
  | here => exact .base
  | left hd _ ih => exact (danger_iff _).2 ⟨_, _, hd, .inr ⟨_, _, rfl, .inl ih⟩⟩
  | right hd _ ih => exact (danger_iff _).2 ⟨_, _, hd, .inr ⟨_, _, rfl, .inr ih⟩⟩

theorem desc_back {a b c : Term} (r : List Term) (h : Desc (on (a ⬝ c ⬝ (b ⬝ c)) r)) :
    Desc (on (S ⬝ a ⬝ b ⬝ c) r) := by
  have key : ∀ y, Desc y → y = on (a ⬝ c ⬝ (b ⬝ c)) r → Desc (on (S ⬝ a ⬝ b ⬝ c) r) := by
    intro y hy
    cases hy with
    | here =>
      intro e
      obtain ⟨p, q, e'⟩ := Routes.on_app_is_app r (a ⬝ c) (b ⬝ c)
      exact absurd (e.trans e') (by intro h; cases h)
    | left hd da => intro e; subst e; exact .left ((step_on a b c r).trans hd) da
    | right hd db => intro e; subst e; exact .right ((step_on a b c r).trans hd) db
  exact key _ h rfl

theorem desc_of_danger {x : Term} (h : Danger x) : Desc x := by
  induction h with
  | base => exact .here
  | left b _ ih => exact .left (.refl _) ih
  | right a _ ih => exact .right (.refl _) ih
  | back r _ ih => exact desc_back r ih

/-- **Danger is finite descent** through the two-argument `S`-normal forms of head runs, ending at `K`. -/
theorem danger_iff_desc (x : Term) : Danger x ↔ Desc x := ⟨desc_of_danger, danger_of_desc⟩

/-! ## 3. Families settled -/

/-- **The family `F = S x` (one argument).**  For `x`, `σ` free of `K` and `I`: no term of the head run from
`S x K σ I` contains `K ⬝ I`.  (`S x K σ → x σ (K σ)`: the rest is never an argument again.) -/
theorem family_one {x σ : Term} (hxK : FreeRound.hasK x = false) (hσK : FreeRound.hasK σ = false)
    (hxI : ¬ Routes.tI x) (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term} (h : Hd n (S ⬝ x ⬝ K ⬝ σ ⬝ I) v) :
    ¬ Occ (K ⬝ I) v := by
  have hm : ¬ Routes.tI (S ⬝ x ⬝ K ⬝ σ) := by
    intro t
    rcases (Routes.tI_app _ _).1 t with t | t
    · rcases (Routes.tI_app _ _).1 t with t | t
      · rcases (Routes.tI_app _ _).1 t with t | t
        · cases t
        · exact hxI t
      · cases t
    · exact hσI t
  refine clear_of_not_danger hm ?_ h
  have run : Hd 1 (S ⬝ x ⬝ K ⬝ σ) (x ⬝ σ ⬝ (K ⬝ σ)) := .of_runH rfl
  refine safe_of_reach run (by intro e; cases e) (.inl ?_)
  rintro ⟨f, hf⟩
  rcases Routes.occ_inv hf with e | h1 | h1
  · injection e with _ e2; injection e2
  · rcases Routes.occ_inv h1 with e | h2 | h2
    · injection e with _ e2; subst e2; cases hσK
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hxK]; decide)
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hσK]; decide)
  · rcases Routes.occ_inv h1 with e | h2 | h2
    · injection e with _ e2; subst e2; cases hσK
    · cases h2
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hσK]; decide)

/-- the core of `family_one`: `S x K σ` is not dangerous -/
theorem not_danger_one {x σ : Term} (hxK : FreeRound.hasK x = false) (hσK : FreeRound.hasK σ = false) :
    ¬ Danger (S ⬝ x ⬝ K ⬝ σ) := by
  have run : Hd 1 (S ⬝ x ⬝ K ⬝ σ) (x ⬝ σ ⬝ (K ⬝ σ)) := .of_runH rfl
  refine safe_of_reach run (by intro e; cases e) (.inl ?_)
  rintro ⟨f, hf⟩
  rcases Routes.occ_inv hf with e | h1 | h1
  · injection e with _ e2; injection e2
  · rcases Routes.occ_inv h1 with e | h2 | h2
    · injection e with _ e2; subst e2; cases hσK
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hxK]; decide)
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hσK]; decide)
  · rcases Routes.occ_inv h1 with e | h2 | h2
    · injection e with _ e2; subst e2; cases hσK
    · cases h2
    · exact absurd (CopyRegress.hasK_occ h2 ((FreeRound.hasK_app f K).2 (.inr rfl))) (by rw [hσK]; decide)

theorem no_I_three {x σ : Term} (hxI : ¬ Routes.tI x) (hσI : ¬ Routes.tI σ) : ¬ Routes.tI (x ⬝ K ⬝ σ) := by
  intro t
  rcases (Routes.tI_app _ _).1 t with t | t
  · rcases (Routes.tI_app _ _).1 t with t | t
    · exact hxI t
    · cases t
  · exact hσI t

/-- **The family up to head reduction**: any `I`-free `F` whose own head run reaches a one-argument `S x`
(`x` free of `K`; `σ` free of `K` and `I`). -/
theorem family_reach {F x σ : Term} {k : Nat} (hF : Hd k F (S ⬝ x)) (hxK : FreeRound.hasK x = false)
    (hσK : FreeRound.hasK σ = false) (hFI : ¬ Routes.tI F) (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term}
    (h : Hd n (F ⬝ K ⬝ σ ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  refine clear_of_not_danger (no_I_three hFI hσI) ?_ h
  intro tF
  exact not_danger_one hxK hσK (danger_hd (hF.apps [K, σ]) tF)

/-- the delivered-gate unit `F = S (S (S (S S))) S`, every `I`-free `σ`: the run of `F K σ` ends `K`-headed, so
`F K σ` is not dangerous and the run from `F K σ I` never forms `K ⬝ I` -/
theorem delivered_gate_clear {σ : Term} (hσI : ¬ Routes.tI σ) {n : Nat} {v : Term}
    (h : Hd n (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ K ⬝ σ ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  have hFI : ¬ Routes.tI (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) :=
    fun t => absurd t (by decide : ¬ (Routes.hasI (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) = true))
  refine clear_of_not_danger (no_I_three hFI hσI) ?_ h
  have run : Hd 6 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ K ⬝ σ)
      (K ⬝ σ ⬝ (K ⬝ (S ⬝ K) ⬝ σ) ⬝ (K ⬝ (S ⬝ K) ⬝ (S ⬝ K ⬝ (K ⬝ (S ⬝ K))) ⬝ σ)) := .of_runH rfl
  exact safe_of_reach run (by intro e; cases e) (.inr rfl)

/-! ## 4. The refuting class, and the pins -/

/-- **The first-argument class.**  `DangerA`: `K`; `S a b` with `a` in it; `S a K`; closed under head expansion. -/
inductive DangerA : Term → Prop
  | base : DangerA K
  | left {a : Term} (b : Term) : DangerA a → DangerA (S ⬝ a ⬝ b)
  | sealK (a : Term) : DangerA (S ⬝ a ⬝ K)
  | back {a b c : Term} (r : List Term) : DangerA (on (a ⬝ c ⬝ (b ⬝ c)) r) → DangerA (on (S ⬝ a ⬝ b ⬝ c) r)

theorem dangerA_danger {x : Term} (h : DangerA x) : Danger x := by
  induction h with
  | base => exact .base
  | left b _ ih => exact .left b ih
  | sealK a => exact .right a .base
  | back r _ ih => exact .back r ih

/-- **Refutation from `DangerA`.**  If `DangerA m`, then the head run from `m ⬝ I` (with anything behind) forms the
node `K ⬝ I`. -/
theorem refute_of_dangerA {m : Term} (h : DangerA m) :
    ∀ r : List Term, ∃ n v, Hd n (on (m ⬝ I) r) v ∧ Occ (K ⬝ I) v := by
  induction h with
  | base => exact fun r => ⟨0, _, .refl _, Adjacency.occ_prefix K [I] r⟩
  | @left a b _ ih =>
    intro r
    obtain ⟨n, v, hv, ho⟩ := ih (b ⬝ I :: r)
    exact ⟨1 + n, v, (step_on a b I r).trans hv, ho⟩
  | sealK a =>
    intro r
    refine ⟨1, _, step_on a K I r, ?_⟩
    exact occ_in a (show K ⬝ I ∈ I :: K ⬝ I :: r by simp) .refl
  | @back a b c r0 _ ih =>
    intro r
    obtain ⟨n, v, hv, ho⟩ := ih r
    have e1 : on (on (S ⬝ a ⬝ b ⬝ c) r0 ⬝ I) r = on (S ⬝ a ⬝ b ⬝ c) (r0 ++ I :: r) := by
      show on (on (S ⬝ a ⬝ b ⬝ c) r0) (I :: r) = _
      exact (List.foldl_append ..).symm
    have e2 : on (on (a ⬝ c ⬝ (b ⬝ c)) r0 ⬝ I) r = on (a ⬝ c ⬝ (b ⬝ c)) (r0 ++ I :: r) := by
      show on (on (a ⬝ c ⬝ (b ⬝ c)) r0) (I :: r) = _
      exact (List.foldl_append ..).symm
    rw [e2] at hv
    refine ⟨1 + n, v, ?_, ho⟩
    rw [e1]
    exact (step_on a b c (r0 ++ I :: r)).trans hv

/-- `F = S`: dangerous (`Routes.seal_called`). -/
theorem atomS_dangerous (σ : Term) : Danger (S ⬝ K ⬝ σ) := .left σ .base

/-- `F = S`: in the first-argument class already. -/
theorem atomS_dangerA (σ : Term) : DangerA (S ⬝ K ⬝ σ) := .left σ .base

/-- **The near miss.**  `S (S S K) (S K) S` is dangerous.  It is the state `[S S K, S K, σ]` with `σ = S`: the copy
`S K` of the rest at index 1, directly in front of the last entry, with the copy `S S K` (not the bare `K`) in front of
it. -/
theorem near_miss_danger : Danger (S ⬝ (S ⬝ S ⬝ K) ⬝ (S ⬝ K) ⬝ S) := by
  have h3 : Danger (S ⬝ (S ⬝ K ⬝ S) ⬝ (K ⬝ S ⬝ (S ⬝ K ⬝ S))) := .left _ (.left _ .base)
  have h2 : Danger (S ⬝ S ⬝ (K ⬝ S) ⬝ (S ⬝ K ⬝ S)) := Danger.back (a := S) (b := K ⬝ S) (c := S ⬝ K ⬝ S) [] h3
  have h1 : Danger (S ⬝ S ⬝ K ⬝ S ⬝ (S ⬝ K ⬝ S)) := Danger.back (a := S) (b := K) (c := S) [S ⬝ K ⬝ S] h2
  exact Danger.back (a := S ⬝ S ⬝ K) (b := S ⬝ K) (c := S) [] h1

/-- the near miss is in the first-argument class -/
theorem near_miss_dangerA : DangerA (S ⬝ (S ⬝ S ⬝ K) ⬝ (S ⬝ K) ⬝ S) := by
  have h3 : DangerA (S ⬝ (S ⬝ K ⬝ S) ⬝ (K ⬝ S ⬝ (S ⬝ K ⬝ S))) := .left _ (.left _ .base)
  have h2 : DangerA (S ⬝ S ⬝ (K ⬝ S) ⬝ (S ⬝ K ⬝ S)) := DangerA.back (a := S) (b := K ⬝ S) (c := S ⬝ K ⬝ S) [] h3
  have h1 : DangerA (S ⬝ S ⬝ K ⬝ S ⬝ (S ⬝ K ⬝ S)) := DangerA.back (a := S) (b := K) (c := S) [S ⬝ K ⬝ S] h2
  exact DangerA.back (a := S ⬝ S ⬝ K) (b := S ⬝ K) (c := S) [] h1

/-- with the live entry, the near miss forms `K ⬝ I` after 5 steps -/
theorem near_miss_run :
    Hd 5 (S ⬝ (S ⬝ S ⬝ K) ⬝ (S ⬝ K) ⬝ S ⬝ I) (K ⬝ I ⬝ (S ⬝ I) ⬝ (K ⬝ S ⬝ (S ⬝ K ⬝ S) ⬝ I)) :=
  ((Hd.of_runH rfl : Hd 2 (S ⬝ (S ⬝ S ⬝ K) ⬝ (S ⬝ K) ⬝ S ⬝ I) (S ⬝ S ⬝ (K ⬝ S) ⬝ (S ⬝ K ⬝ S) ⬝ I)).trans
    (Hd.of_runH rfl : Hd 3 (S ⬝ S ⬝ (K ⬝ S) ⬝ (S ⬝ K ⬝ S) ⬝ I) (K ⬝ I ⬝ (S ⬝ I) ⬝ (K ⬝ S ⬝ (S ⬝ K ⬝ S) ⬝ I))))

/-! ## 5. The gate, the delivered handle, and the bridge to the zip -/

/-- the gate: `Z` is the fixed part, the gate skips one entry -/
def Gt (Z : Term) : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ Z)

/-- **The gate.**  `[S; SS, SZ, w, L] → [SS; w, SZw, L] → [S; SZw, w(SZw), L] → [SZw; L, w(SZw)L] → [Z; L, wL, …]`. -/
theorem gate (Z w L : Term) :
    Hd 4 (Gt Z ⬝ w ⬝ L) (Z ⬝ L ⬝ (w ⬝ L) ⬝ (w ⬝ (S ⬝ Z ⬝ w) ⬝ L)) := .of_runH rfl

/-- the gate with `Z = K`, `L = I`: the end term has the node `K ⬝ I` as its head part -/
theorem gate_K (w : Term) :
    Hd 4 (S ⬝ (S ⬝ S) ⬝ (S ⬝ K) ⬝ w ⬝ I) (K ⬝ I ⬝ (w ⬝ I) ⬝ (w ⬝ (S ⬝ K ⬝ w) ⬝ I)) := gate K w I

/-- **The zip's round across one junk entry.**  `Gt (cu h) J v ⇒⁷ Y (v (h v))` and three trailing arguments, for ANY
`J`: the gate calls `cu h` on `v` (4 steps), then `Routes.cu_rule` (3 steps).  The junk `J` ends behind `v`. -/
theorem gap_zip (h J v : Term) :
    Hd 7 (Gt (cu ⬝ h) ⬝ J ⬝ v)
      (on (Y ⬝ (v ⬝ (h ⬝ v))) [h ⬝ v ⬝ (v ⬝ (h ⬝ v)), J ⬝ v, J ⬝ (S ⬝ (cu ⬝ h) ⬝ J) ⬝ v]) :=
  ((gate (cu ⬝ h) J v).trans
    ((cu_rule h v).apps [J ⬝ v, J ⬝ (S ⬝ (cu ⬝ h) ⬝ J) ⬝ v]))

/-- `x = S (S S)` (the gate's front) in `Routes.handle_delivered`, marks `K` (rest) and `I` (live), `σ` between:
`S (S (S (S S))) S K σ I ⇒⁶ K σ (J σ) (J (S K J) σ) I`, `J = K (S K)`: the gate skips `J`, and `K` is called on `σ`,
the entry in front of `I`.  Off by one. -/
theorem delivered_gate_K (σ : Term) :
    Hd 6 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ K ⬝ σ ⬝ I)
      (K ⬝ σ ⬝ (K ⬝ (S ⬝ K) ⬝ σ) ⬝ (K ⬝ (S ⬝ K) ⬝ (S ⬝ K ⬝ (K ⬝ (S ⬝ K))) ⬝ σ) ⬝ I) := .of_runH rfl

/-- `x = cu` in `Routes.handle_delivered`: the zip unit takes the seal `J = r (S r)` as its visitor; the real visitor
`v` goes to the trailing arguments.  `S (S cu) S r v ⇒⁵ Y (J (S r J))` on `[S r J (J (S r J)), v]`. -/
theorem delivered_cu (r v : Term) :
    Hd 5 (S ⬝ (S ⬝ cu) ⬝ S ⬝ r ⬝ v)
      (on (Y ⬝ (r ⬝ (S ⬝ r) ⬝ (S ⬝ r ⬝ (r ⬝ (S ⬝ r)))))
        [S ⬝ r ⬝ (r ⬝ (S ⬝ r)) ⬝ (r ⬝ (S ⬝ r) ⬝ (S ⬝ r ⬝ (r ⬝ (S ⬝ r)))), v]) := .of_runH rfl

/-- the decrement that costs a call: `S S S e X ⇒² e X (S e X)` -/
theorem sacrifice (e X : Term) : Hd 2 (S ⬝ S ⬝ S ⬝ e ⬝ X) (e ⬝ X ⬝ (S ⬝ e ⬝ X)) := .of_runH rfl

theorem occ_on_head {w : Term} : ∀ (l : List Term) (H : Term), Occ w H → Occ w (on H l)
  | [], _, h => h
  | x :: l, H, h => occ_on_head l (H ⬝ x) (.left x h)

/-- **The bridge.**  If a fixed `x` turns `x h J v` into the zip's next state `Y (v (h v))` (any trailing arguments)
for EVERY `h`, `J` and `v`, then with `h := K`, `J := σ`, `v := I` the run from `x K σ I` reaches a term containing
the node `K ⬝ I`. -/
theorem zip_round_gives_seal {x : Term} {n : Nat}
    (hx : ∀ h J v : Term, ∃ l, Hd n (x ⬝ h ⬝ J ⬝ v) (on (Y ⬝ (v ⬝ (h ⬝ v))) l)) (σ : Term) :
    ∃ l, Hd n (x ⬝ K ⬝ σ ⬝ I) (on (Y ⬝ (I ⬝ (K ⬝ I))) l) ∧ Occ (K ⬝ I) (on (Y ⬝ (I ⬝ (K ⬝ I))) l) := by
  obtain ⟨l, hl⟩ := hx K σ I
  exact ⟨l, hl, occ_on_head l _ (.right _ (.right _ .refl))⟩

/-- the bridge against the reduction: an `I`-free `x` with `x K σ` not dangerous does not do the zip round even at
the single instance `(K, σ, I)` -/
theorem zip_inst_needs_danger {x σ : Term} {n : Nat} (hxI : ¬ Routes.tI x) (hσI : ¬ Routes.tI σ)
    (hT : ¬ Danger (x ⬝ K ⬝ σ)) : ¬ ∃ l, Hd n (x ⬝ K ⬝ σ ⬝ I) (on (Y ⬝ (I ⬝ (K ⬝ I))) l) := by
  rintro ⟨l, hl⟩
  exact clear_of_not_danger (no_I_three hxI hσI) hT hl (occ_on_head l _ (.right _ (.right _ .refl)))

/-- **No unit `S x′` does the zip round** (`x′` free of `K` and `I`), even at the single instance `(K, σ, I)` with one
`σ` free of `K` and `I`. -/
theorem no_zip_one {x' σ : Term} {n : Nat} (hxK : FreeRound.hasK x' = false) (hσK : FreeRound.hasK σ = false)
    (hxI : ¬ Routes.tI x') (hσI : ¬ Routes.tI σ) :
    ¬ ∃ l, Hd n (S ⬝ x' ⬝ K ⬝ σ ⬝ I) (on (Y ⬝ (I ⬝ (K ⬝ I))) l) := by
  rintro ⟨l, hl⟩
  exact family_one hxK hσK hxI hσI hl (occ_on_head l _ (.right _ (.right _ .refl)))

/-- the uniform form, via the bridge -/
theorem no_zip_one_uniform {x' σ : Term} {n : Nat} (hxK : FreeRound.hasK x' = false)
    (hσK : FreeRound.hasK σ = false) (hxI : ¬ Routes.tI x') (hσI : ¬ Routes.tI σ) :
    ¬ ∀ h J v : Term, ∃ l, Hd n (S ⬝ x' ⬝ h ⬝ J ⬝ v) (on (Y ⬝ (v ⬝ (h ⬝ v))) l) := by
  intro hx
  obtain ⟨l, hl, ho⟩ := zip_round_gives_seal hx σ
  exact family_one hxK hσK hxI hσI hl ho

/-- the question needs `σ` free of `I` too: with `σ = I` the answer is yes at once, at `F = S S` -/
theorem header_needs_I_free : Hd 1 (S ⬝ S ⬝ K ⬝ I ⬝ I) (S ⬝ I ⬝ (K ⬝ I) ⬝ I) := .of_runH rfl

/-! ## 6. The applied stack as a count under the idle caller `Y` -/

/-- the unit: `S (S cu) S` (13 leaves); its stack stands on BARE rests -/
def Uc : Term := S ⬝ (S ⬝ cu) ⬝ S

/-- size: the unit has 13 leaves -/
theorem Uc_leaves : PureSBasics.leaves Uc = 13 := by decide

/-- the stack: `n` units `Uc` on the base `W`, each applied to the bare rest -/
def Ap (W : Term) : Nat → Term
  | 0 => W
  | n + 1 => Uc ⬝ Ap W n

/-- the seal of `r`: `r` applied to its own handle -/
def Jt (r : Term) : Term := r ⬝ (S ⬝ r)

/-- the state: `Y (J (S r J))` -/
def Ys (r : Term) : Term := Y ⬝ (Jt r ⬝ (S ⬝ r ⬝ Jt r))

/-- **One caller round pops one unit.**  `Ys (Uc r) ⇒¹⁰ Ys r` on six trailing arguments, ANY `r`:
`BorrowCounter.Y_rule` (5), `Routes.handle_delivered` with `x = cu` (2), `Routes.cu_rule` (3). -/
theorem self_round (r : Term) :
    Hd 10 (Ys (Uc ⬝ r))
      (on (Ys r) [S ⬝ r ⬝ Jt r ⬝ (Jt r ⬝ (S ⬝ r ⬝ Jt r)), S ⬝ (Uc ⬝ r), S ⬝ (Uc ⬝ r) ⬝ Jt (Uc ⬝ r),
        a1 (Jt (Uc ⬝ r) ⬝ (S ⬝ (Uc ⬝ r) ⬝ Jt (Uc ⬝ r))), a2 (Jt (Uc ⬝ r) ⬝ (S ⬝ (Uc ⬝ r) ⬝ Jt (Uc ⬝ r))),
        a3 (Jt (Uc ⬝ r) ⬝ (S ⬝ (Uc ⬝ r) ⬝ Jt (Uc ⬝ r)))]) := .of_runH rfl

theorem self_round_to (r : Term) : To 10 6 (Ys (Uc ⬝ r)) (Ys r) := ⟨_, rfl, self_round r⟩

/-- **The countdown.**  From the state of `n` units on ANY base `W`: the state of the base after exactly `10 n`
steps, on exactly `6 n` further arguments.  A cheaper variant of `BorrowCounter.unary_count`. -/
theorem self_count (W : Term) : ∀ n, To (10 * n) (6 * n) (Ys (Ap W n)) (Ys W)
  | 0 => BorrowCounter.To.refl _
  | n + 1 => ((self_round_to (Ap W n)).trans (self_count W n)).cast (by omega) (by omega)

/-- **The exit.**  The base `W` is at the head after 5 more steps, its first argument its own handle `S W`. -/
theorem self_exit (W : Term) :
    Hd 5 (Ys W) (on W [S ⬝ W, S ⬝ W ⬝ Jt W, a1 (Jt W ⬝ (S ⬝ W ⬝ Jt W)), a2 (Jt W ⬝ (S ⬝ W ⬝ Jt W)),
      a3 (Jt W ⬝ (S ⬝ W ⬝ Jt W))]) := .of_runH rfl

/-- countdown and exit: `W` at the head after `10 n + 5` steps, first argument `S W`, then `6 n + 4` arguments -/
theorem self_machine (W : Term) (n : Nat) : ∃ l : List Term, l.length = 6 * n + 4 ∧
    Hd (10 * n + 5) (Ys (Ap W n)) (on (W ⬝ (S ⬝ W)) l) := by
  obtain ⟨l, hl, h⟩ := self_count W n
  refine ⟨[S ⬝ W ⬝ Jt W, a1 (Jt W ⬝ (S ⬝ W ⬝ Jt W)), a2 (Jt W ⬝ (S ⬝ W ⬝ Jt W)),
      a3 (Jt W ⬝ (S ⬝ W ⬝ Jt W))] ++ l, by simp [hl], ?_⟩
  have h2 : Hd 5 (on (Ys W) l) (on (W ⬝ (S ⬝ W)) ([S ⬝ W ⬝ Jt W, a1 (Jt W ⬝ (S ⬝ W ⬝ Jt W)),
      a2 (Jt W ⬝ (S ⬝ W ⬝ Jt W)), a3 (Jt W ⬝ (S ⬝ W ⬝ Jt W))] ++ l)) := by
    rw [show on (W ⬝ (S ⬝ W)) ([S ⬝ W ⬝ Jt W, a1 (Jt W ⬝ (S ⬝ W ⬝ Jt W)), a2 (Jt W ⬝ (S ⬝ W ⬝ Jt W)),
      a3 (Jt W ⬝ (S ⬝ W ⬝ Jt W))] ++ l) = on (on (W ⬝ (S ⬝ W)) [S ⬝ W ⬝ Jt W, a1 (Jt W ⬝ (S ⬝ W ⬝ Jt W)),
      a2 (Jt W ⬝ (S ⬝ W ⬝ Jt W)), a3 (Jt W ⬝ (S ⬝ W ⬝ Jt W))]) l from List.foldl_append]
    exact (self_exit W).apps l
  exact h.trans h2

end Seal
