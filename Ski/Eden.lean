import Ski.Predecessor
import Ski.FreeRound
import Ski.CopyRegress
open Term HnfS

/-!
# Backward head steps: predecessors, Garden of Eden terms, and a bound on head runs

All statements are about the head `S`-step of `ParityStack.Hd` (`hdS t = true ∧ step? t = some u`): a term
`S a b c r₁ ⋯ r_m` steps to `a c (b c) r₁ ⋯ r_m`.  `K` and `I` may occur anywhere, but a term headed by `K` or `I`
has no `Hd` step.  Every case split is by hand on the position of the pair `(c, b ⬝ c)`; pinned runs are
`Hd.of_runH rfl` or instances of `Adjacency.hd1`.

**Predecessors.**  `hasPred_iff`: `u` has a head predecessor iff its entry list has an adjacent pair `(c, b ⬝ c)`
(no hypothesis on `u`).  `pred_at`: the predecessor of `S` on `A ++ c :: b c :: r` at that split is
`S (S A) b c r` (`S A` = `on S A`); `pred_first` is the split `A = []`.  `pred_unique`: two predecessors at the same
split index are equal.  `two_preds`: a pinned term with two distinct head predecessors.

**Garden of Eden terms.**  `EdenL F`: the list `F` has no adjacent pair `(c, b ⬝ c)`.  `eden_onS`, `eden_atoms`,
`eden_SSSS` (`S S S S` has no head predecessor); `pred_front`: if the entries of `u` begin with an `EdenL` list `F`,
every predecessor splits at or behind the last entry of `F`.

**Sizes and the bound.**  `sz_step`: `|u| + 1 = |t| + |c|` for a step `t → u` with third entry `c`; `sz_step_le`,
`sz_hd` (ancestors are no larger).  `key B d t` reads the sizes of the last `d` entries of `t` in base `B`;
`key_step`: it rises strictly at every head step between terms of size `≤ B`.  **Theorem** `chain_bound`:
`Hd n u t → n < |t| ^ |t|`, for all terms (`K`, `I` allowed; no purity assumption).  `no_cycle`: no head cycle.
`pure_back`, `ancestors`: ancestors of a pure term are pure and no larger.

**Births.**  `born_or`: an argument of the end term is an argument of the start, or is born as `b ⬝ c` at a step
`S a b c r` strictly before the end.  `born_app`, `first_entry_arg`, `freeze` (the first entry of the end term is
an argument of every ancestor at depth `≥ 1`, unless born on the way).  `pred2`: the three forms of a head
predecessor of `S a b c r`.  `two_front`: if `args (Z ⬝ d)` is `EdenL` and `Z ⬝ d` is a subterm of the end but
not of the start, the run passes `S a b d r` with `a = Z` or `b = Z`.  `lead_assembly`: from a start in which `w`
is an argument nowhere, a run to `on (Zl U w) L` passes six births in strict order (possibly vacuous: see its
docstring).  `lazy_birth`: two pinned steps.

**The round start** `on (Zl U w) (S (tw S (k+1)) :: J)` (`SlotRound` format).  `target_eden`: for `J = []` it is a
Garden of Eden term, for all `U`, `w`, `k`.  `target_pred` (= `Predecessor.zl_pred`), `lead_front`, `lead_eden`,
`lead_depth2` (two steps back), `lead_from_tower` (one of those branches forward), `lead_two_front` (`two_front` for
the round start).  `target_in_FR`: in the run relation `PassiveNoGo.FR PassiveNoGo.tK` of
`CopyRegress.class_law`, the round start is reached from the left start `B K σ r` by one firing.

**The anchor.**  `anchor1`–`anchor7`: the last seven steps of `OpenLetter.opens`, each at a named split;
`anchor_opens`: with `OpenLetter.g_rule` they give the same 11-step run as `OpenLetter.opens`.  `anchor_two`: two
distinct head predecessors of the term reached by `anchor1`; the run uses the one with the round start in its first entry.

WHAT THIS IS NOT.
* `chain_bound` is about head `S`-steps (`Hd`) only.  It gives no bound for `K`- or `I`-steps (`K x y → x` has
  infinitely many ancestors) or for steps below the head.
* That the ancestor set of a term under `Hd` is finite, and that every backward chain ends in a Garden of Eden term,
  follow by hand from `chain_bound` and "at most `|args u| - 1` predecessors per term" (`pred_iff`, `pred_unique`).
  The counting is not mechanised; neither statement is a theorem here.
* The backward analysis of the round start is not exhaustive: `lead_depth2` and `target_pred` give the forms of the
  predecessors, but splits among the free entries behind the start are not followed.  Nothing here says that no
  continuation reaches the round start.
* `lead_assembly` is not shown to be non-vacuous: no start satisfying its hypotheses is exhibited.
* The class law of `CopyRegress` does not exclude the round start (`target_in_FR`).
* No claim of universality.

AFTER REVIEW.  Every theorem here elaborates with axioms within {propext, Quot.sound}; no `sorry`.  Statements match
their docstrings, with these corrections.  (1) `chain_bound` is about head S-steps (`Hd`) only; it gives no bound for
K- or I-steps or for steps below the head.  (2) `pred_unique` says that the predecessor at a split of `args u` (the
form given by `Predecessor.pred_iff`) depends only on the split index; "one predecessor per split index" is that
statement composed with `pred_iff`.  (3) The draft's `parts_front` and `lead_from_parts` are not included (their
wording said more than the Lean).  (4) `anchor_two` states two distinct predecessors of the same term, the one
reached by `anchor1`.  (5) `lead_assembly` is not shown to be non-vacuous: no run from a start in which `w` is no
argument to the round start is exhibited.  (6) Nothing here, nor `CopyRegress.class_law`, excludes the literal round
start `on (Zl U w) (S (tw S (k+1)) :: J)`: `class_law` constrains nodes `f ⬝ g` with `K` in `f` only, and its run
relation `FR` reaches the literal round start from the left start `B K σ r` by one firing (`target_in_FR`).  What
`class_law` does exclude (for `σ'` not headed by `σ`): a stored copy `K` applied directly to `σ'`, and a two-front
term `S a b σ' r…` in which `a` or `b` contains `K`.  A clean program text at place 1 or 2 is not excluded by any
lemma for the left order.
-/

namespace Eden
open GrowthWall (hd args hd_on args_on on_hd_args)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open HeadRec (sz sz_pos)
open Adjacency (AOcc)
open WriteCompare (Occ)
open SlotRound (Zl Yw T3)
open PausedCounter (un tw)

/-! ## Predecessors -/

/-- `u` has a head predecessor. -/
def HasPred (u : Term) : Prop := ∃ t, hdS t = true ∧ step? t = some u

/-- **Existence form of `Predecessor.pred_iff`.**  `u` has a head predecessor iff its entry list has an adjacent
pair `(c, b ⬝ c)`.  No hypothesis on `u`. -/
theorem hasPred_iff (u : Term) : HasPred u ↔ ∃ A b c r, args u = A ++ c :: (b ⬝ c) :: r := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨A, b, c, r, hl, -⟩ := (Predecessor.pred_iff t u).1 h
    exact ⟨A, b, c, r, hl⟩
  · rintro ⟨A, b, c, r, hl⟩
    exact ⟨_, (Predecessor.pred_iff _ u).2 ⟨A, b, c, r, hl, rfl⟩⟩

/-- The predecessor at a split, written out for an `S`-headed `u`: it is `S (S A) b c r` (`S A` = `on S A`). -/
theorem pred_at (A : List Term) (b c : Term) (r : List Term) :
    Hd 1 (on S (on S A :: b :: c :: r)) (on S (A ++ c :: (b ⬝ c) :: r)) := by
  have h := Adjacency.hd1 (on S A) b c r
  rw [← Predecessor.on_append] at h
  exact h

/-- The first split (`A = []`): the predecessor is `S S b c r`. -/
theorem pred_first (b c : Term) (r : List Term) : Hd 1 (on S (S :: b :: c :: r)) (on S (c :: (b ⬝ c) :: r)) :=
  pred_at [] b c r

/-- **Two predecessors at the same split index are equal.**  The predecessor of `u` at a split
`args u = A ++ c :: b c :: r` is `S (on (hd u) A) b c r` (`Predecessor.pred_iff`); it depends only on `A.length`. -/
theorem pred_unique {u : Term} {A A' : List Term} {b c b' c' : Term} {r r' : List Term}
    (e : args u = A ++ c :: (b ⬝ c) :: r) (e' : args u = A' ++ c' :: (b' ⬝ c') :: r')
    (hl : A.length = A'.length) :
    on S (on (hd u) A :: b :: c :: r) = on S (on (hd u) A' :: b' :: c' :: r') := by
  obtain ⟨e1, e2⟩ := List.append_inj (e.symm.trans e') hl
  injection e2 with e3 e4
  injection e4 with e5 e6
  injection e5 with e7 _
  subst e1 e3 e6 e7
  rfl

/-- **Backward non-injectivity (pinned).**  `S S (S S) (S (S S))` has two distinct head predecessors. -/
theorem two_preds :
    Hd 1 (S ⬝ S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ∧
    Hd 1 (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S)) (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ∧
    S ⬝ S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ≠ S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S) :=
  ⟨.of_runH rfl, .of_runH rfl, fun h => by injection h with _ h; injection h with _ h; cases h⟩

/-! ## Garden of Eden lists -/

/-- An entry list with no adjacent pair `(c, b ⬝ c)`. -/
def EdenL (F : List Term) : Prop := ∀ A b c r, F ≠ A ++ c :: (b ⬝ c) :: r

/-- `S` on an `EdenL` list has no head predecessor. -/
theorem eden_onS {l : List Term} (h : EdenL l) : ¬ HasPred (on S l) := fun hp => by
  rw [hasPred_iff, Adjacency.args_onS] at hp
  obtain ⟨A, b, c, r, e⟩ := hp
  exact h A b c r e

/-- A simple syntactic class: if no entry is an application, there is no adjacent pair. -/
theorem eden_atoms {l : List Term} (h : ∀ x ∈ l, ∀ f y, x ≠ f ⬝ y) : EdenL l := by
  intro A b c r e
  exact h (b ⬝ c) (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) b c rfl

/-- **A Garden of Eden term (pinned).**  `S S S S` has no head predecessor. -/
theorem eden_SSSS : ¬ HasPred (S ⬝ S ⬝ S ⬝ S) :=
  eden_onS (l := [S, S, S]) (eden_atoms (fun x hx f y e => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> cases e))

/-- **The front lemma for predecessors.**  If the entries of `u` begin with a list `F` that has no adjacent pair, every
head predecessor of `u` splits at or behind the last entry of `F`: it is `S (on (hd u) P) b c r` with
`args u = P ++ c :: (b ⬝ c) :: r` and all of `F` except possibly its last entry inside `P`. -/
theorem pred_front {u t : Term} {F L : List Term} (hF : EdenL F) (hu : args u = F ++ L)
    (hs : hdS t = true) (h : step? t = some u) :
    ∃ P b c r, args u = P ++ c :: (b ⬝ c) :: r ∧ t = on S (on (hd u) P :: b :: c :: r) ∧ F.length ≤ P.length + 1 := by
  obtain ⟨A, b, c, r, hl, ht⟩ := (Predecessor.pred_iff t u).1 ⟨hs, h⟩
  refine ⟨A, b, c, r, hl, ht, ?_⟩
  rw [hu] at hl
  -- if `F` were longer than `A` by two or more, the pair would lie inside `F`
  have key : ∀ (F A : List Term), F ++ L = A ++ c :: (b ⬝ c) :: r → A.length + 2 ≤ F.length →
      ∃ r', F = A ++ c :: (b ⬝ c) :: r' := by
    intro F
    induction F with
    | nil => intro A _ hlen; exact absurd hlen (Nat.not_succ_le_zero _)
    | cons x F ih =>
      intro A e hlen
      cases A with
      | nil =>
        cases F with
        | nil => exact absurd (Nat.le_of_succ_le_succ hlen) (Nat.not_succ_le_zero _)
        | cons y F =>
          injection e with e1 e2
          injection e2 with e3 e4
          subst e1 e3
          exact ⟨F, rfl⟩
      | cons a A =>
        injection e with e1 e2
        subst e1
        obtain ⟨r', hr⟩ := ih A e2 (Nat.le_of_succ_le_succ hlen)
        exact ⟨r', by rw [hr]; rfl⟩
  rcases Nat.lt_or_ge (A.length + 1) F.length with hlt | hge
  · obtain ⟨r', hr⟩ := key F A hl hlt
    exact absurd hr (hF A b c r')
  · exact hge

/-! ## Sizes -/

/-- If two head parts differ in size by a constant, so do the spines over the same entries. -/
theorem sz_on_shift : ∀ (r : List Term) (p q : Term) (d : Nat), sz q + 1 = sz p + d →
    sz (on q r) + 1 = sz (on p r) + d
  | [], _, _, _, h => h
  | x :: r, p, q, d, h => sz_on_shift r (p ⬝ x) (q ⬝ x) d (by
      show sz q + sz x + 1 = sz p + sz x + d
      omega)

/-- **One head step.**  `|u| + 1 = |t| + |c|`, `c` the third entry of `t`. -/
theorem sz_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧ sz u + 1 = sz t + sz c := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  refine ⟨a, b, c, r, ht, ?_⟩
  rw [ht, hu]
  exact sz_on_shift r (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) (sz c) (by
    show sz a + sz c + (sz b + sz c) + 1 = 1 + sz a + sz b + sz c + sz c
    omega)

/-- A head step does not decrease the size. -/
theorem sz_step_le {t u : Term} (hs : hdS t = true) (h : step? t = some u) : sz t ≤ sz u := by
  obtain ⟨a, b, c, r, -, e⟩ := sz_step hs h
  have := sz_pos c
  omega

/-- **Runs.**  Every head ancestor of `t` has at most `|t|` leaves. -/
theorem sz_hd {n : Nat} {u t : Term} (h : Hd n u t) : sz u ≤ sz t := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step h1 h2 _ ih => exact Nat.le_trans (sz_step_le h2 h1) ih

/-! ## Head runs are bounded by the size of the end term

Positions are counted from the LAST entry.  A head step keeps the entries behind its third entry `c`, and replaces `c`
by `b ⬝ c` at the same position from the end.  `key B d t` reads the sizes of the last `d` entries of `t` as a number
in base `B`, the last entry most significant.  It goes up strictly at every head step between terms of size `≤ B`. -/

/-- The sizes of the last `d` entries, base `B`, last entry first. -/
def key (B : Nat) : Nat → Term → Nat
  | d + 1, u ⬝ G => sz G * B ^ d + key B d u
  | _, _ => 0

theorem key_lt (B : Nat) : ∀ (d : Nat) (u : Term), sz u ≤ B → key B d u < B ^ d := by
  intro d
  induction d with
  | zero => intro u _; cases u <;> exact Nat.lt_succ_self 0
  | succ d ih =>
    intro u hu
    have hB : 0 < B := Nat.lt_of_lt_of_le (sz_pos u) hu
    cases u with
    | app f G =>
      have hf : sz f ≤ B := Nat.le_trans (Nat.le_add_right _ _) hu
      have h1 := ih f hf
      have h2 : sz G + 1 ≤ B := by
        have := sz_pos f
        have h3 : sz f + sz G ≤ B := hu
        omega
      have h4 : (sz G + 1) * B ^ d ≤ B * B ^ d := Nat.mul_le_mul_right _ h2
      rw [Nat.succ_mul] at h4
      show sz G * B ^ d + key B d f < B ^ (d + 1)
      rw [Nat.pow_succ, Nat.mul_comm (B ^ d) B]
      omega
    | S => exact Nat.pow_pos hB
    | K => exact Nat.pow_pos hB
    | I => exact Nat.pow_pos hB

/-- Lifting a strict inequality of keys through further entries. -/
theorem key_on (B : Nat) : ∀ (r : List Term) (p q : Term) (j : Nat),
    (∀ e, j ≤ e → key B (e + 1) p < key B (e + 1) q) →
    ∀ e, j + r.length ≤ e → key B (e + 1) (on p r) < key B (e + 1) (on q r)
  | [], _, _, _, h, e, he => h e he
  | x :: r, p, q, j, h, e, he => by
    refine key_on B r (p ⬝ x) (q ⬝ x) (j + 1) ?_ e (by simp only [List.length_cons] at he; omega)
    intro e' he'
    obtain ⟨e'', rfl⟩ : ∃ e'', e' = e'' + 1 := ⟨e' - 1, by omega⟩
    have := h e'' (by omega)
    show sz x * B ^ (e'' + 1) + key B (e'' + 1) p < sz x * B ^ (e'' + 1) + key B (e'' + 1) q
    omega

theorem len_le_sz (p : Term) : ∀ r : List Term, r.length + sz p ≤ sz (on p r)
  | [] => by show 0 + sz p ≤ sz p; omega
  | x :: r => by
    have := len_le_sz (p ⬝ x) r
    have h1 : sz (p ⬝ x) = sz p + sz x := rfl
    have := sz_pos x
    simp only [List.length_cons]
    show r.length + 1 + sz p ≤ sz (on (p ⬝ x) r)
    omega

/-- **The key goes up at every head step** between terms of size `≤ B`. -/
theorem key_step {B : Nat} {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hu : sz u ≤ B) :
    key B B t < key B B u := by
  obtain ⟨a, b, c, r, ht, hu', -, -⟩ := Adjacency.step_entries hs h
  have hle := sz_step_le hs h
  have htB : sz t ≤ B := Nat.le_trans hle hu
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu'
  have hlen := len_le_sz (S ⬝ a ⬝ b ⬝ c) r
  rw [← ht2] at hlen
  have hsab : sz (S ⬝ a ⬝ b) ≤ B := by
    have h1 : sz (S ⬝ a ⬝ b ⬝ c) = sz (S ⬝ a ⬝ b) + sz c := rfl
    omega
  have h4 : 4 ≤ sz (S ⬝ a ⬝ b ⬝ c) := by
    have := sz_pos a; have := sz_pos b; have := sz_pos c
    show 4 ≤ 1 + sz a + sz b + sz c
    omega
  obtain ⟨e, rfl⟩ : ∃ e, B = e + 1 := ⟨B - 1, by omega⟩
  rw [ht2, hu2]
  refine key_on (e + 1) r _ _ 0 ?_ e (by omega)
  intro e' _
  have h1 := key_lt (e + 1) e' (S ⬝ a ⬝ b) hsab
  have h2 : (sz b + sz c) * (e + 1) ^ e' = sz b * (e + 1) ^ e' + sz c * (e + 1) ^ e' := Nat.add_mul _ _ _
  have h3 : 1 * (e + 1) ^ e' ≤ sz b * (e + 1) ^ e' := Nat.mul_le_mul_right _ (sz_pos b)
  rw [Nat.one_mul] at h3
  show sz c * (e + 1) ^ e' + key (e + 1) e' (S ⬝ a ⬝ b) < (sz b + sz c) * (e + 1) ^ e' + key (e + 1) e' (a ⬝ c)
  omega

/-- **Runs.**  Along a head run of `n` steps into a term of size `≤ B` the key goes up by at least `n`. -/
theorem key_run {B n : Nat} {u t : Term} (h : Hd n u t) : sz t ≤ B → key B B u + n ≤ key B B t := by
  induction h with
  | refl _ => intro _; exact Nat.le_refl _
  | @step n u u₁ t h1 h2 h3 ih =>
    intro hB
    have := ih hB
    have := key_step h2 h1 (Nat.le_trans (sz_hd h3) hB)
    omega

/-- **Head runs are bounded by the size of the end term.**  If `u` reaches `t` in `n` head steps then
`n < |t| ^ |t|`.  All terms (atoms `K`, `I` allowed); only `S`-rule head steps are counted (`Hd`). -/
theorem chain_bound {n : Nat} {u t : Term} (h : Hd n u t) : n < sz t ^ sz t := by
  have h1 := key_run h (Nat.le_refl (sz t))
  have h2 := key_lt (sz t) (sz t) t (Nat.le_refl _)
  omega

/-- No head cycle under `S`-rule head steps (all terms). -/
theorem no_cycle {n : Nat} {t : Term} (h : Hd (n + 1) t t) : False := by
  have h1 := key_run h (Nat.le_refl (sz t))
  omega

/-- Purity goes backward along a head step. -/
theorem pure_back {t u : Term} (hs : hdS t = true) (h : step? t = some u) (hu : PureS u) : PureS t := by
  obtain ⟨a, b, c, r, ht, hu', -, -⟩ := Adjacency.step_entries hs h
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu'
  have gen : ∀ (r : List Term) (p q : Term), (PureS q → PureS p) → PureS (on q r) → PureS (on p r) := by
    intro r
    induction r with
    | nil => intro p q hpq hq; exact hpq hq
    | cons x r ih =>
      intro p q hpq hq
      exact ih (p ⬝ x) (q ⬝ x) (fun hqx => .app (hpq hqx.app_inv.1) hqx.app_inv.2) hq
  rw [ht2]; rw [hu2] at hu
  refine gen r _ _ (fun hq => ?_) hu
  have h1 := hq.app_inv
  exact .app (.app (.app .S h1.1.app_inv.1) h1.2.app_inv.1) h1.2.app_inv.2

/-- **The head ancestors of `t`** have at most its size and lie at depth `< |t| ^ |t|`; if `t` is pure, so are they. -/
theorem ancestors {n : Nat} {u t : Term} (h : Hd n u t) :
    sz u ≤ sz t ∧ n < sz t ^ sz t ∧ (PureS t → PureS u) := by
  refine ⟨sz_hd h, chain_bound h, ?_⟩
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun ht => pure_back h2 h1 (ih ht)

/-! ## Births -/

/-- One step back: the first entry of `u` is an argument (some spine, some depth) of every head predecessor. -/
theorem first_entry_arg {t u e : Term} {l : List Term} (hs : hdS t = true) (h : step? t = some u)
    (he : args u = e :: l) : AOcc e t := by
  obtain ⟨a, b, c, r, ht, -, -, ha⟩ := Adjacency.step_entries hs h
  rw [ha] at he
  rw [ht]
  cases hA : args a with
  | nil =>
    rw [hA] at he
    injection he with e1 _
    subst e1
    exact Adjacency.aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | cons x A =>
    rw [hA] at he
    injection he with e1 _
    subst e1
    have h1 : AOcc x a := by
      have := Adjacency.aocc_mem (hd a) (w := x) (l := args a) (by rw [hA]; exact List.mem_cons_self ..)
      rw [on_hd_args] at this
      exact this
    exact Adjacency.aocc_of_occ h1 (Adjacency.occ_mem S (List.mem_cons_self ..))

/-- **Births.**  An argument `w` of the end of a run is an argument of the start, or the run passes a term
`S a b c r` with `w = b ⬝ c`, strictly before the end (`Adjacency.back` without a case split on the start). -/
theorem born_or {n : Nat} {t v w : Term} (h : Hd n t v) (hv : AOcc w v) :
    AOcc w t ∨ ∃ j a b c r, j < n ∧ Hd j t (on S (a :: b :: c :: r)) ∧ w = b ⬝ c := by
  have hstep : ∀ t u, hdS t = true → step? t = some u → AOcc w u →
      AOcc w t ∨ ∃ a b c r, t = on S (a :: b :: c :: r) ∧ w = b ⬝ c := by
    intro t u hs h1 hA
    obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.aocc_step hs h1 hA
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr ⟨a, b, c, r, ht, hc⟩
  rcases Adjacency.back hstep h hv with h0 | ⟨j, x, hj, hx, a, b, c, r, rfl, hw⟩
  · exact .inl h0
  · exact .inr ⟨j, a, b, c, r, hj, hx, hw⟩

/-- A run of `n + 1` steps ends with a step. -/
theorem hd_last : ∀ {n : Nat} {u t : Term}, Hd (n + 1) u t → ∃ t₁, Hd n u t₁ ∧ hdS t₁ = true ∧ step? t₁ = some t
  | 0, _, _, .step h1 h2 (.refl _) => ⟨_, .refl _, h2, h1⟩
  | n + 1, _, _, .step h1 h2 h3 => by
    obtain ⟨t₁, h4, h5, h6⟩ := hd_last h3
    exact ⟨t₁, .step h1 h2 h4, h5, h6⟩

/-- **The freeze law.**  Let `e` be the first entry of `t`.  In every head ancestor `u` of `t` at depth `≥ 1`, `e` is an
argument, unless the run from `u` passes a term `S a b c r` with `b ⬝ c = e` (a birth of `e`) strictly before the
last step. -/
theorem freeze {n : Nat} {u t e : Term} {l : List Term} (h : Hd (n + 1) u t) (he : args t = e :: l) :
    AOcc e u ∨ ∃ j a b c r, j < n ∧ Hd j u (on S (a :: b :: c :: r)) ∧ e = b ⬝ c := by
  obtain ⟨t₁, h1, h2, h3⟩ := hd_last h
  exact born_or h1 (first_entry_arg h2 h3 he)

/-- A birth of an application `f ⬝ x` puts `f` at place 2 and `x` at place 3. -/
theorem born_app {n : Nat} {t v f x : Term} (h : Hd n t v) (hv : AOcc (f ⬝ x) v) (ht : ¬ AOcc (f ⬝ x) t) :
    ∃ j a r, j < n ∧ Hd j t (on S (a :: f :: x :: r)) := by
  rcases born_or h hv with h0 | ⟨j, a, b, c, r, hj, hx, e⟩
  · exact absurd h0 ht
  · injection e with e1 e2
    subst e1 e2
    exact ⟨j, a, r, hj, hx⟩

/-- An argument inside an argument. -/
theorem aocc_in {w E u : Term} (h : AOcc w E) (hE : AOcc E u) : AOcc w u := by
  obtain ⟨f, hf⟩ := hE
  exact Adjacency.aocc_of_occ h ((Occ.right f .refl).trans hf)

/-- **The second step back.**  Every head predecessor of `S a b c r` is one of: `S S y a c r` with `b = y ⬝ a` (the
first entry bare at place 3); `S (S a) y b r` with `c = y ⬝ b`; or `S (S a b P) y c' r'` with
`c :: r = P ++ c' :: y c' :: r'` (the first two entries inside the first entry). -/
theorem pred2 (a b c : Term) (r : List Term) (t : Term) (hs : hdS t = true)
    (h : step? t = some (on S (a :: b :: c :: r))) :
    (∃ y, b = y ⬝ a ∧ t = on S (S :: y :: a :: c :: r)) ∨
    (∃ y, c = y ⬝ b ∧ t = on S (S ⬝ a :: y :: b :: r)) ∨
    (∃ P y c' r', c :: r = P ++ c' :: (y ⬝ c') :: r' ∧ t = on S (on S (a :: b :: P) :: y :: c' :: r')) := by
  obtain ⟨A, y, c', r', hl, rfl⟩ := (Predecessor.pred_iff t _).1 ⟨hs, h⟩
  rw [Adjacency.args_onS] at hl
  have eh : hd (on S (a :: b :: c :: r)) = S := by rw [hd_on]; rfl
  rw [eh]
  match A, hl with
  | [], hl =>
    injection hl with e1 e2
    injection e2 with e3 e4
    subst e1 e4
    exact .inl ⟨y, e3, rfl⟩
  | [x], hl =>
    injection hl with e1 e2
    injection e2 with e3 e4
    injection e4 with e5 e6
    subst e1 e3 e6
    exact .inr (.inl ⟨y, e5, rfl⟩)
  | x :: x' :: P, hl =>
    injection hl with e1 e2
    injection e2 with e3 e4
    subst e1 e3
    exact .inr (.inr ⟨P, y, c', r', e4, rfl⟩)

/-- **The two-front law.**  Let the entry list of `Z ⬝ d` have no adjacent pair.  If `Z ⬝ d` is a subterm of a term
reached from `u` and no subterm of `u`, the run passes a term `S a b d r` (the datum `d` bare at place 3) with `a = Z`
or `b = Z` (`Z` bare at place 1 or 2), strictly before the end. -/
theorem two_front {Z d : Term} (hF : EdenL (args (Z ⬝ d))) {n : Nat} {u v : Term} (h : Hd n u v)
    (hv : Occ (Z ⬝ d) v) (hu : ¬ Occ (Z ⬝ d) u) :
    ∃ j a b r, j < n ∧ Hd j u (on S (a :: b :: d :: r)) ∧ (a = Z ∨ b = Z) := by
  obtain ⟨j, a, b, c, r, hj, hx, hc⟩ := Adjacency.made h hv hu
  rcases hc with e | e | ⟨r₁, r₂, -, e⟩
  · injection e with e1 e2
    subst e1 e2
    exact ⟨j, a, _, r, hj, hx, .inr rfl⟩
  · injection e with e1 e2
    subst e1 e2
    exact ⟨j, _, b, r, hj, hx, .inl rfl⟩
  · exfalso
    have e' := congrArg args e
    rw [args_on] at e'
    have e'' : args (Z ⬝ d) = args a ++ c :: (b ⬝ c) :: r₁ := by
      rw [e']
      show (args a ++ [c]) ++ [b ⬝ c] ++ r₁ = _
      simp
    exact hF _ _ _ _ e''

/-- Two pinned steps: `S (S Z) lam x r → S Z x (lam x) r → Z (lam x) (x (lam x)) r`. -/
theorem lazy_birth (Z lam x : Term) (r : List Term) :
    Hd 1 (on S (S ⬝ Z :: lam :: x :: r)) (on S (Z :: x :: lam ⬝ x :: r)) ∧
    Hd 1 (on S (Z :: x :: lam ⬝ x :: r)) (on Z (lam ⬝ x :: x ⬝ (lam ⬝ x) :: r)) :=
  ⟨Adjacency.hd1 (S ⬝ Z) lam x r, Adjacency.hd1 Z x (lam ⬝ x) r⟩

/-! ## The round start (`SlotRound` format)

`SlotRound.round` delivers `w ⬝ S (tw S (k+1)) ⬝ X` at the head; the round start considered here is
`on (Zl U w) (S (tw S (k+1)) :: J)`, any `J`, that is `S (Aw U w) T3 (S (tw S (k+1))) J…` with
`Aw U w = S (S (S (Yw U w)) S)` and `Yw U w = S (S (S U)) w`. -/

/-- The first entry of `Zl U w`. -/
def Aw (U w : Term) : Term := S ⬝ (S ⬝ (S ⬝ Yw U w) ⬝ S)

theorem zl_eq (U w : Term) (l : List Term) : on (Zl U w) l = on S (Aw U w :: T3 :: l) := rfl

/-- The made tower of height `k + 1` is not `T3`. -/
theorem tw_ne_T3 (e : Term) (k : Nat) : tw e (k + 1) ≠ T3 := by
  intro h
  have h' : Launch.T3 ⬝ (S ⬝ tw e k) = S ⬝ KeepWalk.cc := h
  injection h' with h1 _
  cases h1

/-- **The front of the round start has no adjacent pair** (`T ≠ T3`). -/
theorem lead_front (U w T : Term) (hT : T ≠ T3) : EdenL [Aw U w, T3, S ⬝ T] := by
  intro A b c r e
  match A, e with
  | [], e =>
    injection e with e1 e2
    injection e2 with e3 _
    subst e1
    have e4 : S ⬝ (S ⬝ (S ⬝ S)) = b ⬝ (S ⬝ (S ⬝ (S ⬝ Yw U w) ⬝ S)) := e3
    injection e4 with _ e5
    injection e5 with _ e6
    injection e6 with e7 _
    cases e7
  | [_], e =>
    injection e with _ e2
    injection e2 with e3 e4
    injection e4 with e5 _
    subst e3
    injection e5 with _ e6
    exact hT e6
  | [_, _], e =>
    injection e with _ e2
    injection e2 with _ e3
    injection e3 with _ e4
    cases e4
  | _ :: _ :: _ :: P, e =>
    injection e with _ e2
    injection e2 with _ e3
    injection e3 with _ e4
    cases P <;> cases e4

/-- **The bare round start is a Garden of Eden term.**  `Zl U w ⬝ S T` (`T ≠ T3`) has no head predecessor. -/
theorem lead_eden (U w T : Term) (hT : T ≠ T3) : ¬ HasPred (Zl U w ⬝ (S ⬝ T)) :=
  eden_onS (l := [Aw U w, T3, S ⬝ T]) (lead_front U w T hT)

/-- For the made count: `Zl U w ⬝ S (tw S (k+1))` (the round start with `J = []`) has no head predecessor, for every
`U`, `w`, `k`. -/
theorem target_eden (U w : Term) (k : Nat) : ¬ HasPred (Zl U w ⬝ (S ⬝ tw S (k + 1))) :=
  lead_eden U w _ (tw_ne_T3 S k)

/-- With entries behind: every head predecessor of `on (Zl U w) (S T :: J)` is `S (on (Zl U w) P) b c r` where
`S T :: J = P ++ c :: b c :: r` (this is `Predecessor.zl_pred`, restated). -/
theorem target_pred (U w T : Term) (J : List Term) (hT : T ≠ T3) (t : Term)
    (hs : hdS t = true) (h : step? t = some (on (Zl U w) (S ⬝ T :: J))) :
    ∃ P b c r, t = on S (on (Zl U w) P :: b :: c :: r) ∧ S ⬝ T :: J = P ++ c :: (b ⬝ c) :: r :=
  Predecessor.zl_pred U w T J hT t hs h

/-- Two steps back from the round start, at the split `P = []` of `target_pred` (`t₁ = S (Zl U w) b (S T) r`):
(i) `S S y (Zl U w) (S T) r` with `b = y (Zl U w)`; (ii) `S (S (Zl U w)) S T r` with `b = T`;
(iii) `S (S (Zl U w) b P) y c' r'`: `Zl U w` inside the first entry. -/
theorem lead_depth2 (U w T b : Term) (r : List Term) (t : Term) (hs : hdS t = true)
    (h : step? t = some (on S (Zl U w :: b :: S ⬝ T :: r))) :
    (∃ y, b = y ⬝ Zl U w ∧ t = on S (S :: y :: Zl U w :: S ⬝ T :: r)) ∨
    (b = T ∧ t = on S (S ⬝ Zl U w :: S :: T :: r)) ∨
    (∃ P y c' r', S ⬝ T :: r = P ++ c' :: (y ⬝ c') :: r' ∧ t = on S (on S (Zl U w :: b :: P) :: y :: c' :: r')) := by
  rcases pred2 _ _ _ _ t hs h with h1 | ⟨y, e, rfl⟩ | h3
  · exact .inl h1
  · injection e with e1 e2
    subst e1 e2
    exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr h3)

/-- Branch (ii) of `lead_depth2` forward (2 steps): `S (S Z) S T r ⇒ Z (S T) (T (S T)) r` (an instance of
`Rebase.al_step`). -/
theorem lead_from_tower (Z T : Term) (r : List Term) :
    Hd 2 (on S (S ⬝ Z :: S :: T :: r)) (on Z (S ⬝ T :: T ⬝ (S ⬝ T) :: r)) :=
  (Hd.of_runH (a := S ⬝ (S ⬝ Z) ⬝ S ⬝ T) (b := Z ⬝ (S ⬝ T) ⬝ (T ⬝ (S ⬝ T))) rfl).apps r

/-- **The assembly order of the round start.**  Let `u` reach `on (Zl U w) L` (any entries `L`), and let `w` be an
argument nowhere in `u`.  Then the run passes, in this order, six terms `S a b c r` whose second and third
entries are: the two parts of `w`; `S (S (S U))` and `w`; `S` and `Yw U w`; `S` and `S (Yw U w)`; `S (S (Yw U w))` and
`S`; `S` and `S (S (Yw U w)) S`.  (Six births: `w`, `Yw U w`, `S Y`, `S (S Y)`, `S (S Y) S`, `Aw U w`.)

CAVEAT: no start `u` and term `w` satisfying the hypotheses are exhibited here, so the theorem may be vacuous.  If `w`
is an atom, the hypotheses are inconsistent (the conclusion gives `w = b ⬝ c`). -/
theorem lead_assembly (U w : Term) (L : List Term) {n : Nat} {u : Term}
    (h : Hd n u (on (Zl U w) L)) (hw : ¬ AOcc w u) :
    ∃ j₁ j₂ j₃ j₄ j₅ j₆ b c a₁ r₁ a₂ r₂ a₃ r₃ a₄ r₄ a₅ r₅ a₆ r₆,
      j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧ j₄ < j₅ ∧ j₅ < j₆ ∧ j₆ < n ∧ w = b ⬝ c ∧
      Hd j₁ u (on S (a₁ :: b :: c :: r₁)) ∧
      Hd j₂ u (on S (a₂ :: S ⬝ (S ⬝ (S ⬝ U)) :: w :: r₂)) ∧
      Hd j₃ u (on S (a₃ :: S :: Yw U w :: r₃)) ∧
      Hd j₄ u (on S (a₄ :: S :: S ⬝ Yw U w :: r₄)) ∧
      Hd j₅ u (on S (a₅ :: S ⬝ (S ⬝ Yw U w) :: S :: r₅)) ∧
      Hd j₆ u (on S (a₆ :: S :: S ⬝ (S ⬝ Yw U w) ⬝ S :: r₆)) := by
  have wY : AOcc w (Yw U w) := ⟨S ⬝ (S ⬝ (S ⬝ U)), .refl⟩
  have w3 : AOcc w (S ⬝ Yw U w) := Adjacency.aocc_of_occ wY (.right _ .refl)
  have w4 : AOcc w (S ⬝ (S ⬝ Yw U w)) := Adjacency.aocc_of_occ w3 (.right _ .refl)
  have w5 : AOcc w (S ⬝ (S ⬝ Yw U w) ⬝ S) := Adjacency.aocc_of_occ w4 (.left _ .refl)
  have w6 : AOcc w (Aw U w) := Adjacency.aocc_of_occ w5 (.right _ .refl)
  have m3 : ∀ (a x y : Term) (r : List Term), AOcc y (on S (a :: x :: y :: r)) := fun a x y r =>
    Adjacency.aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have m2 : ∀ (a x y : Term) (r : List Term), AOcc x (on S (a :: x :: y :: r)) := fun a x y r =>
    Adjacency.aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hA : AOcc (Aw U w) (on (Zl U w) L) := by
    rw [zl_eq]; exact Adjacency.aocc_mem S (List.mem_cons_self ..)
  obtain ⟨j₆, a₆, r₆, l₆, h₆⟩ := born_app (f := S) (x := S ⬝ (S ⬝ Yw U w) ⬝ S) h hA (fun hh => hw (aocc_in w6 hh))
  obtain ⟨j₅, a₅, r₅, l₅, h₅⟩ := born_app (f := S ⬝ (S ⬝ Yw U w)) (x := S) h₆ (m3 _ _ _ _)
    (fun hh => hw (aocc_in w5 hh))
  obtain ⟨j₄, a₄, r₄, l₄, h₄⟩ := born_app (f := S) (x := S ⬝ Yw U w) h₅ (m2 _ _ _ _) (fun hh => hw (aocc_in w4 hh))
  obtain ⟨j₃, a₃, r₃, l₃, h₃⟩ := born_app (f := S) (x := Yw U w) h₄ (m3 _ _ _ _) (fun hh => hw (aocc_in w3 hh))
  obtain ⟨j₂, a₂, r₂, l₂, h₂⟩ := born_app (f := S ⬝ (S ⬝ (S ⬝ U))) (x := w) h₃ (m3 _ _ _ _)
    (fun hh => hw (aocc_in wY hh))
  rcases born_or h₂ (m3 _ _ _ _) with h0 | ⟨j₁, a₁, b, c, r₁, l₁, h₁, e⟩
  · exact absurd h0 hw
  · exact ⟨j₁, j₂, j₃, j₄, j₅, j₆, b, c, a₁, r₁, a₂, r₂, a₃, r₃, a₄, r₄, a₅, r₅, a₆, r₆,
      l₁, l₂, l₃, l₄, l₅, l₆, e, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- The two-front law for the round start: from a start in which `Zl U w ⬝ S T` is no subterm, every run to
`on (Zl U w) (S T :: J)` passes `S a b (S T) r` with `a = Zl U w` or `b = Zl U w` (`T ≠ T3`). -/
theorem lead_two_front (U w T : Term) (J : List Term) (hT : T ≠ T3) {n : Nat} {u : Term}
    (h : Hd n u (on (Zl U w) (S ⬝ T :: J))) (hu : ¬ Occ (Zl U w ⬝ (S ⬝ T)) u) :
    ∃ j a b r, j < n ∧ Hd j u (on S (a :: b :: S ⬝ T :: r)) ∧ (a = Zl U w ∨ b = Zl U w) :=
  two_front (Z := Zl U w) (d := S ⬝ T) (lead_front U w T hT) h (Adjacency.occ_prefix (Zl U w) [S ⬝ T] J) hu

/-- **The class law of `CopyRegress` does not exclude the round start.**  In the run relation
`PassiveNoGo.FR PassiveNoGo.tK` of `CopyRegress.class_law`, the round start `on (Zl U w) (S (tw S (k+1)) :: r)` is
reached from the left start `B K σ r` by one firing (with `h = B K σ` and `H = Zl U w ⬝ S (tw S (k+1))`), whenever
`Zl U w ⬝ S (tw S (k+1))` contains no `K`. -/
theorem target_in_FR (B σ U w : Term) (k : Nat) (r : List Term)
    (hc : FreeRound.hasK (Zl U w ⬝ (S ⬝ tw S (k + 1))) = false) :
    PassiveNoGo.FR PassiveNoGo.tK (on B (K :: σ :: r)) (on (Zl U w) (S ⬝ tw S (k + 1) :: r)) := by
  have e : on B (K :: σ :: r) = on (on B [K, σ]) r := rfl
  rw [e]
  exact .fire (h := on B [K, σ]) (H := Zl U w ⬝ (S ⬝ tw S (k + 1))) r
    (by unfold PassiveNoGo.tK; rw [hc]; decide) (.refl _)

/-! ## Sanity anchor: the backward chain of a run that exists (`OpenLetter.opens`)

`s = l c N` (the letter holding the stored code `c`), `Zs = c (S s) (S N (S s))` (the round start as a thunk).  The
last seven steps of `opens`, each written as the predecessor rule at a named split (`Adjacency.hd1`). -/

section anchor
open RaceRound (l)
variable (c N : Term) (r : List Term)

/-- The round start of the anchor, as a term. -/
def Zs : Term := c ⬝ (S ⬝ l c N) ⬝ (S ⬝ N ⬝ (S ⬝ l c N))

/-- depth 7 → 6: the letter `s` at the head opens; `S s` stays bare at place 3 (split index 2). -/
theorem anchor7 : Hd 1 (on (l c N) (S ⬝ l c N :: r)) (on S (S :: c :: S ⬝ l c N :: S ⬝ N ⬝ (S ⬝ l c N) :: r)) :=
  Adjacency.hd1 (S ⬝ S ⬝ c) (S ⬝ N) (S ⬝ l c N) r
/-- depth 6 → 5: birth of `c (S s)`: the stored code `c` bare at place 2, the state `S s` bare at place 3 (split 0). -/
theorem anchor6 : Hd 1 (on S (S :: c :: S ⬝ l c N :: S ⬝ N ⬝ (S ⬝ l c N) :: r))
    (on S (S ⬝ l c N :: c ⬝ (S ⬝ l c N) :: S ⬝ N ⬝ (S ⬝ l c N) :: r)) :=
  Adjacency.hd1 S c (S ⬝ l c N) (S ⬝ N ⬝ (S ⬝ l c N) :: r)
/-- depth 5 → 4: birth of the round start `Zs = c (S s) ⬝ S N (S s)` as an argument (split 1). -/
theorem anchor5 : Hd 1 (on S (S ⬝ l c N :: c ⬝ (S ⬝ l c N) :: S ⬝ N ⬝ (S ⬝ l c N) :: r))
    (on S (l c N :: S ⬝ N ⬝ (S ⬝ l c N) :: Zs c N :: r)) :=
  Adjacency.hd1 (S ⬝ l c N) (c ⬝ (S ⬝ l c N)) (S ⬝ N ⬝ (S ⬝ l c N)) r
/-- depth 4 → 3 (split 2). -/
theorem anchor4 : Hd 1 (on S (l c N :: S ⬝ N ⬝ (S ⬝ l c N) :: Zs c N :: r))
    (on S (S ⬝ S ⬝ c :: S ⬝ N :: Zs c N :: S ⬝ N ⬝ (S ⬝ l c N) ⬝ Zs c N :: r)) :=
  Adjacency.hd1 (l c N) (S ⬝ N ⬝ (S ⬝ l c N)) (Zs c N) r
/-- depth 3 → 2 (split 2). -/
theorem anchor3 : Hd 1 (on S (S ⬝ S ⬝ c :: S ⬝ N :: Zs c N :: r))
    (on S (S :: c :: Zs c N :: S ⬝ N ⬝ Zs c N :: r)) :=
  Adjacency.hd1 (S ⬝ S ⬝ c) (S ⬝ N) (Zs c N) r
/-- depth 2 → 1 (split 0): the round start bare at place 3 becomes the first entry. -/
theorem anchor2 : Hd 1 (on S (S :: c :: Zs c N :: S ⬝ N ⬝ Zs c N :: r))
    (on S (Zs c N :: c ⬝ Zs c N :: S ⬝ N ⬝ Zs c N :: r)) :=
  Adjacency.hd1 S c (Zs c N) (S ⬝ N ⬝ Zs c N :: r)
/-- depth 1 → 0: the thunk is called: a split behind the round start (at `(S N Zs, c Zs (S N Zs))`), the whole round
start in the first entry. -/
theorem anchor1 : Hd 1 (on S (Zs c N :: c ⬝ Zs c N :: S ⬝ N ⬝ Zs c N :: r))
    (on (Zs c N) (S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: r)) :=
  Adjacency.hd1 (Zs c N) (c ⬝ Zs c N) (S ⬝ N ⬝ Zs c N) r

/-- The seven steps composed. -/
theorem anchor_chain : Hd 7 (on (l c N) (S ⬝ l c N :: r))
    (on (Zs c N) (S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: S ⬝ N ⬝ (S ⬝ l c N) ⬝ Zs c N :: r)) :=
  ((((((anchor7 c N r).trans (anchor6 c N r)).trans (anchor5 c N r)).trans (anchor4 c N r)).trans
    (anchor3 c N _)).trans (anchor2 c N _)).trans (anchor1 c N _)

/-- Cross-check with the library: `OpenLetter.g_rule` (4 steps) then the seven steps above give the 11 steps of
`OpenLetter.opens`, with every entry named. -/
theorem anchor_opens (t : Term) : Hd 11 (OpenLetter.g ⬝ l c N ⬝ t)
    (on (Zs c N) [S ⬝ N ⬝ Zs c N, c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N), S ⬝ N ⬝ (S ⬝ l c N) ⬝ Zs c N, t,
      S ⬝ l c N ⬝ (l c N ⬝ (S ⬝ l c N)) ⬝ t]) :=
  (OpenLetter.g_rule (l c N) t).trans (anchor_chain c N [t, S ⬝ l c N ⬝ (l c N ⬝ (S ⬝ l c N)) ⬝ t])

/-- **Two distinct head predecessors of the same term**, the term reached by `anchor1`: the one the run uses (the round
start `Zs` in the first entry) and the one at the split `(S s, S N (S s))`, `S c (S N) (S s) …`. -/
theorem anchor_two :
    Hd 1 (on S (Zs c N :: c ⬝ Zs c N :: S ⬝ N ⬝ Zs c N :: r))
      (on (Zs c N) (S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: r)) ∧
    Hd 1 (on S (c :: S ⬝ N :: S ⬝ l c N :: S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: r))
      (on (Zs c N) (S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: r)) ∧
    on S (Zs c N :: c ⬝ Zs c N :: S ⬝ N ⬝ Zs c N :: r) ≠
      on S (c :: S ⬝ N :: S ⬝ l c N :: S ⬝ N ⬝ Zs c N :: c ⬝ Zs c N ⬝ (S ⬝ N ⬝ Zs c N) :: r) := by
  refine ⟨anchor1 c N r, Adjacency.hd1 c (S ⬝ N) (S ⬝ l c N) _, fun h => ?_⟩
  have h1 := congrArg args h
  rw [Adjacency.args_onS, Adjacency.args_onS] at h1
  injection h1 with h2 _
  have h3 := congrArg sz h2
  have h4 : sz (Zs c N) = sz c + sz (S ⬝ l c N) + sz (S ⬝ N ⬝ (S ⬝ l c N)) := rfl
  have := sz_pos (S ⬝ l c N)
  omega

end anchor

end Eden
