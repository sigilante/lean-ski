import Ski.Adjacency
open Term HnfS

/-!
# RETURN-N is NOT reached; what any return to the next round start must pass through (UNIV-P4-FEEDBACK §289, §290)

No script, no search, no enumeration.  All statements are proved for all terms named; nothing is computed.

FIRST: THE TARGET IS NOT REACHED.  RETURN-N (§289: no fixed closed `E` gives `rs E M k n ⇒ rs E M (k + 1) n` at the head
for all `k < n`, for the handle-passing units of `WriteCompare`) is NOT proved here for any class containing an `E` whose
head is `S`, and no `E` that returns is given.  The strongest statements proved:
* THE SHAPE OF A RETURN, all `E`, `M`, `k`, `n` (`round_shape`; one hypothesis: the new handle `N = S (tw E (k + 1))` does
  not occur in the input `tw M n`).  Write `T' = tw E (k + 1)`, `U = tw M n`, `Y = sg cc N`, so the round-`(k + 1)` start is
  `rs E M (k + 1) n = Y U` = `S` on `[S, S, cc, N, U]`.  If the head run from `rs E M k n` has `rs E M (k + 1) n` at its head
  after `m` steps (with any further arguments `l`), then at steps `j₁ < j₂ < j₃ < m` it passed through, in this order:
  (1) `S` on `[a, S, T', …]` (the birth of `N`, directly behind `T'`: `Adjacency.born`);
  (2) `S` on `[a, sg cc, N, …]` (the birth of `Y` as an entry: `sg cc` directly in front of `N`);
  (3) `S` on `[Y, b, U, …]` or `S` on `[a, Y, U, …]` (the birth of the round start).
  `return_shape` is the general form: any start `t₀` not containing `S T'`, any `T' ≠ cc`, any `U` not containing `S T'`,
  and any occurrence of `sg cc (S T') U` in the term reached (as a subterm anywhere, not only at the head).
  `round_shape_I`: the hypothesis holds when the input's bottom is the mark `I` and `I` does not occur in `E` (e.g. `E` pure
  `S`) (`noN_twI`).
* RETURN-N FOR AN INERT BOTTOM (`return_inert`; THE CLASS: `hdS E = false`, i.e. `E`'s head is `K` or `I`, a mark; any `M`;
  `k < n`): the head run from `rs E M k n` never has `rs E M (k + 1) n` at its head.  Proof: `E` arrives
  (`WriteCompare.round_zero` / `round_le`) and `Hd` stops there; a round start reached earlier would be followed, by
  determinism (`hd_prefix`), by round `k + 1`'s own run, all of whose first `10 k + 14` steps start from terms with head `S`,
  so it cannot contain `E`'s arrival `10 k + 6` or fewer steps later.  THIS CLASS IS THE TRIVIAL ONE: such an `E` halts.
* Lemmas: `hd_prefix` (`Hd` runs from one term are prefixes of each other), `hd_pos`, `hdS_on_false`, `not_in_rs` (`N` is not
  in `rs E M k n` when it is not in the input: by size and the shape of `rs`), `tw_succ_ne_cc`, `occ_of_aocc`, and the mark
  lemmas `I_not_T3`, `I_tw`, `I_in_twI`, `big_twI`.

WHY THE SHAPE THEOREM IS NOT RETURN-N.  It lists necessary events; for an `E` with head `S` nothing here shows that (1), (2)
or (3) cannot happen.  [hand, mine] Pushing back one more stage with `Adjacency.adj_step`: the pair `(sg cc, N)` can first
arise only with `N` the third entry and the first or second entry ending in `sg cc`, or with `N` the fourth entry behind
`sg`, `cc` at places 2, 3; each case asks for another adjacency, and the regress reaches the lead's own run (`leadA` has
`S` directly in front of `T'` at places 1, 2 after its third step).  I did not find a finite set of configurations closed
under this regress and absent from the round start; so no invariant, and no theorem beyond the three stages.

THE CLASS AND THE ESCAPES.  `round_shape` / `return_shape`: every `E`, every `M` with `N` not in `tw M n`, the LITERAL round
start `sg cc (S (tw E (k + 1))) (tw M n)`.  `return_inert`: `E` with head not `S`, the literal round start at the head.
NOT excluded by either theorem (weaker notions of return):
* (e1) a different lead: `L (S T') U` with `L ≠ sg cc`, or a round start with another layer head than `cc`;
* (e2) the next round under a different fixed prefix, e.g. some `P` on `[N, U]`, or on `[cc, N, U]` with `P ≠ sg`;
* (e3) junk between: `N` and `U` not adjacent (e.g. `[cc, N, J, U]`) with a program that skips `J`;
* (e4) a later equivalent configuration, e.g. the term that round `k + 1` reaches after its first 6 steps
  (`T'` on `[U, un T' U, jA T' U, …]`, `WriteCompare.leadA`), reached without passing through the round start;
* (e5) the waiting term FIRED instead of a literal round start: `tw E (k + 1) ⬝ U` at the head (see door (c));
* (e6) returns that are not uniform: true for the first few `k` only, or with `E` depending on `k` or `n`.
For the inert class the run stops at `E`'s arrival (no `Hd` step from a term whose head is not `S`; as in the proof of `return_inert`); (e1)–(e6) are excluded only insofar as they would need
steps after that arrival; nothing is proved about the terms before it other than the literal round start.

THE THREE DOORS (§289), placed.
* (a) An exchange ending in a call of the text `S` that pushes junk BEHIND the kept entry (drift 0).  Outside the class of
  `return_inert` (it needs `E` to act: `hdS E = true`).  Not excluded by `return_shape`, which has no drift hypothesis: such
  a route must still pass (1)–(3).  Where the drift lemma's hypothesis fails for the join walk: `Adjacency.kept_run` /
  `drift_run` require the kept entry to be untouched (behind at least three entries at every step); in the join layer the
  kept `Y` is the THIRD entry of the 4th and the 6th step (`Adjacency.join_layer_steps`) and is re-placed at the same place
  (`Adjacency.join_drift0`).
* (b) Transparent junk (a junk item that, at the head, passes control to the next entry).  Allowed by A1/A2:
  `sg x y ⇒ x y (S x y)` (`Adjacency.sg_pass`) brings the next entry `x` to the head in two steps, but not cleanly: it makes
  `S x y` directly behind `y` (A4).  Not excluded by `return_shape`; outside `return_inert`'s class.
* (c) The continuation carried in the bottom of the walked tower (`E` fires the waiting term).  `E = S` is outside
  `return_inert`'s class (`hdS S = true`) and not excluded by `return_shape`.  The nearest true positive is
  `FetchLoop.fetch_one`: from `rs S M 1 (n + 2)`, after 21 steps the waiting term `tw S 2 ⬝ tw M (n + 2)` is at the head.
  That term is escape (e5), not the round-2 start: as a spine it is `S` on `[cc, S (tw S 1), U, …]`, round 1's triple
  `(cc, S T, U)` with the OLD tower `T = tw S 1`; the term is `T' ⬝ U` with `T' = tw S 2` its function part; by `return_shape` a route from there to the round-2 start still has to pass (1)–(3).
NEAREST TRUE POSITIVES (the other side of the wall): `FetchLoop.fetch_one` (above); `WriteCompare.round_le` (one round, for
every `k ≤ n`); the drift-0 walk of `JoinLoop` (`Adjacency.join_drift0`).

WHAT THIS IS NOT.  Not RETURN-N for pure-`S` `E` or for any `E` whose head is `S`; not an impossibility of a loop, of a
compare that continues, or of any of the escapes (e1)–(e6); not a statement about which of the stages (1)–(3) a given `E`
reaches.  Nothing about machines or universality.
AFTER REVIEW (§295; this block corrects the prose above where they differ).  "Halts" means: the S-rule head run stops
(`Hd` has no K- or I-step); `return_inert` is the TRIVIAL class, for `k < n`.  The restart is S-headed for `10 k + 15`
steps.  Lead A NEVER forms `S T'`: it makes `un T` behind `S T`; after its third step it is `S` on `[S, T', S T T', z]`,
which is not configuration (1) (that needs `S`, `T'` at places 2 and 3).  So all three configurations carry content and
none is known to occur in the proved round (`round_le`).  The existentials `a`, `b`, `r` are unrelated across the
three configurations.  Escapes: every target that contains `S T'` as an argument — (e2), (e3), (e4), and (e1) when the
wrapper is kept — still passes configuration (1) by `born`; only (e5), (e6) and a lead without the `S` wrapper avoid it.
REVIEW, kernel `rfl` in a separate file (not in this module): from `cc (sg cc) (S T') U` three steps reach the round start,
passing configurations (2) and (3); so the real constraint lies between (1) and (2): clearing `T'` from in front of
`S T'`.  RETURN-N for bottoms with head `S` is neither proved nor refuted.
-/

namespace ReturnLaw
open GrowthWall (hd args hd_on args_on)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ rs)
open PausedCounter (un tw sg)
open KeepWalk (cc)
open TransferLoop (sz)
open Adjacency (AOcc born made occ_self_on aocc_mem)

theorem occ_of_aocc {w t : Term} (h : AOcc w t) : Occ w t := let ⟨_, hf⟩ := h; (WriteCompare.Occ.right _ .refl).trans hf

/-- **THE SHAPE OF A RETURN** (all terms).  With `N = S T'`, `Y = sg cc N` and the round start `X = Y U`: if `N` occurs
neither in the start `t₀` nor in `U` and `T' ≠ cc`, then a run from `t₀` that contains `X` anywhere (in particular at the
head) passed, in this order, through (1) the birth of `N`: a term `S` on `[a, S, T', …]`; (2) a term `S` on `[a, sg cc, N, …]`
(the birth of `Y` as an entry); (3) a term `S` on `[Y, b, U, …]` or on `[a, Y, U, …]` (the birth of `X`). -/
theorem return_shape {T' U t₀ v : Term} {m : Nat} (hcc : T' ≠ cc) (hU : ¬ Occ (S ⬝ T') U)
    (h0 : ¬ Occ (S ⬝ T') t₀) (h : Hd m t₀ v) (hX : Occ (sg ⬝ cc ⬝ (S ⬝ T') ⬝ U) v) :
    ∃ j₁ j₂ j₃, j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < m ∧
      (∃ a r, Hd j₁ t₀ (on S (a :: S :: T' :: r))) ∧
      (∃ a r, Hd j₂ t₀ (on S (a :: (sg ⬝ cc) :: (S ⬝ T') :: r))) ∧
      ((∃ b r, Hd j₃ t₀ (on S ((sg ⬝ cc ⬝ (S ⬝ T')) :: b :: U :: r))) ∨
        (∃ a r, Hd j₃ t₀ (on S (a :: (sg ⬝ cc ⬝ (S ⬝ T')) :: U :: r)))) := by
  have hNY : Occ (S ⬝ T') (sg ⬝ cc ⬝ (S ⬝ T')) := .right _ .refl
  have hX0 : ¬ Occ (sg ⬝ cc ⬝ (S ⬝ T') ⬝ U) t₀ := fun hx => h0 ((WriteCompare.Occ.left U hNY).trans hx)
  -- (3) the birth of X
  obtain ⟨j₃, a, b, c, r, hj₃, hw₃, hcase⟩ := made h hX hX0
  have h3 : (∃ b r, Hd j₃ t₀ (on S ((sg ⬝ cc ⬝ (S ⬝ T')) :: b :: U :: r))) ∨
      (∃ a r, Hd j₃ t₀ (on S (a :: (sg ⬝ cc ⬝ (S ⬝ T')) :: U :: r))) := by
    rcases hcase with e | e | ⟨r₁, r₂, -, e⟩
    · injection e with e1 e2; subst e1; subst e2; exact .inr ⟨a, r, hw₃⟩
    · injection e with e1 e2; subst e1; subst e2; exact .inl ⟨b, r, hw₃⟩
    · exfalso
      have E := congrArg args e
      rw [args_on] at E
      change [S, S, cc, S ⬝ T', U] = (args a ++ [c] ++ [b ⬝ c]) ++ r₁ at E
      have E' : [S, S, cc, S ⬝ T', U] = args a ++ c :: (b ⬝ c) :: r₁ := by simpa using E
      rcases ha : args a with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩⟩ <;> rw [ha] at E' <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at E'
      · exact Term.noConfusion E'.2.1
      · obtain ⟨-, e1, e2, -⟩ := E'
        subst e1; injection e2 with _ e3; cases e3
      · obtain ⟨-, -, e1, e2, -⟩ := E'
        subst e1; injection e2 with _ e3; exact hcc e3
      · obtain ⟨-, -, -, e1, e2, -⟩ := E'
        subst e1; subst e2; exact hU (.right _ .refl)
      · obtain ⟨-, -, -, -, e⟩ := E'
        have := congrArg List.length e
        simp at this
        omega
  -- (2) the birth of Y as an argument
  have hY3 : ∃ w, Hd j₃ t₀ w ∧ AOcc (sg ⬝ cc ⬝ (S ⬝ T')) w := by
    rcases h3 with ⟨b, r, hw⟩ | ⟨a, r, hw⟩
    · exact ⟨_, hw, aocc_mem S (List.mem_cons_self ..)⟩
    · exact ⟨_, hw, aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  obtain ⟨w₃, hw₃', hY⟩ := hY3
  have hY0 : ¬ AOcc (sg ⬝ cc ⬝ (S ⬝ T')) t₀ := fun hy => h0 (hNY.trans (occ_of_aocc hy))
  obtain ⟨j₂, a₂, b₂, c₂, r₂, hj₂, hw₂, e₂, -⟩ := born hw₃' hY hY0
  injection e₂ with e1 e2
  subst e1; subst e2
  -- (1) the birth of N
  have hN2 : AOcc (S ⬝ T') (on S (a₂ :: (sg ⬝ cc) :: (S ⬝ T') :: r₂)) :=
    aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨j₁, a₁, b₁, c₁, r₁, hj₁, hw₁, e₁, -⟩ := born hw₂ hN2 (fun hn => h0 (occ_of_aocc hn))
  injection e₁ with e1 e2
  subst e1; subst e2
  exact ⟨j₁, j₂, j₃, hj₁, hj₂, hj₃, ⟨a₁, r₁, hw₁⟩, ⟨a₂, r₂, hw₂⟩, h3⟩

theorem tw_succ_ne_cc (E : Term) (k : Nat) : tw E (k + 1) ≠ cc := by
  intro h; injection h with h1; cases h1

theorem sz_S (x : Term) : TransferLoop.sz (S ⬝ x) = 1 + TransferLoop.sz x := rfl

/-- The new handle is not in the round-`k` start, if it is not in the input. -/
theorem not_in_rs (E M : Term) (k n : Nat) (hM : ¬ Occ (S ⬝ tw E (k + 1)) (tw M n)) :
    ¬ Occ (S ⬝ tw E (k + 1)) (rs E M k n) := by
  have hsz : TransferLoop.sz (S ⬝ tw E (k + 1)) = 6 + 5 * k + TransferLoop.sz E := by
    rw [sz_S, WriteCompare.tw_sz]; omega
  have hE := TransferLoop.sz_pos E
  intro hx
  rcases WriteCompare.Occ.app_inv hx with e | hx | hx
  · injection e with e1; cases e1
  · rcases WriteCompare.Occ.app_inv hx with e | hx | hx
    · injection e with e1; cases e1
    · have := hx.sz_le; rw [hsz] at this
      have : TransferLoop.sz (sg ⬝ cc) = 6 := rfl
      omega
    · have := hx.sz_le; rw [hsz, sz_S, WriteCompare.tw_sz] at this; omega
  · exact hM hx

/-- **THE SHAPE OF A RETURN, for the rounds of `WriteCompare`** (all `E`, `M`, `k`, `n`; one hypothesis on the input). -/
theorem round_shape (E M : Term) (k n m : Nat) (l : List Term) (hM : ¬ Occ (S ⬝ tw E (k + 1)) (tw M n))
    (h : Hd m (rs E M k n) (on (rs E M (k + 1) n) l)) :
    ∃ j₁ j₂ j₃, j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < m ∧
      (∃ a r, Hd j₁ (rs E M k n) (on S (a :: S :: tw E (k + 1) :: r))) ∧
      (∃ a r, Hd j₂ (rs E M k n) (on S (a :: (sg ⬝ cc) :: (S ⬝ tw E (k + 1)) :: r))) ∧
      ((∃ b r, Hd j₃ (rs E M k n) (on S ((sg ⬝ cc ⬝ (S ⬝ tw E (k + 1))) :: b :: tw M n :: r))) ∨
        (∃ a r, Hd j₃ (rs E M k n) (on S (a :: (sg ⬝ cc ⬝ (S ⬝ tw E (k + 1))) :: tw M n :: r)))) :=
  return_shape (tw_succ_ne_cc E k) hM (not_in_rs E M k n hM) h (occ_self_on _ l)

/-! ## The inert bottom -/

theorem hd_prefix : ∀ {n m : Nat} {t u v : Term}, Hd n t u → Hd m t v → n ≤ m → Hd (m - n) u v := by
  intro n m t u v h1 h2 hle
  induction h1 generalizing m with
  | refl _ => rw [Nat.sub_zero]; exact h2
  | @step n t t₁ t' s1 _ _ ih =>
    cases h2 with
    | refl _ => exact absurd hle (Nat.not_succ_le_zero n)
    | @step m _ t₁' _ s1' _ h2' =>
      rw [s1] at s1'; injection s1' with e; subst e
      have := ih h2' (by omega)
      rwa [Nat.add_sub_add_right]

theorem hd_pos {n : Nat} {t u : Term} (h : Hd (n + 1) t u) : hdS t = true := by
  cases h with | step _ hs _ => exact hs

theorem hdS_on_false {E : Term} (hE : hdS E = false) : ∀ L : List Term, hdS (on E L) = false
  | [] => hE
  | x :: L => hdS_on_false (E := E ⬝ x) hE L

/-- **RETURN-N for an inert bottom.**  If `E`'s head is not `S` (e.g. a mark `K` or `I`) and `k < n`, the head run from
the round-`k` start never has the round-`(k + 1)` start at its head. -/
theorem return_inert (E M : Term) {k n : Nat} (hE : hdS E = false) (hk : k < n) (m : Nat) (l : List Term) :
    ¬ Hd m (rs E M k n) (on (rs E M (k + 1) n) l) := by
  intro h
  have arrive : ∃ N₀ L₀, N₀ ≤ 10 * k + 6 ∧ Hd N₀ (rs E M k n) (on E L₀) := by
    cases k with
    | zero => exact ⟨6, _, by omega, WriteCompare.round_zero E M n []⟩
    | succ k' =>
      obtain ⟨l₁, l₂, _, hr⟩ := WriteCompare.round_le E M (k := k' + 1) (n := n) (by omega) (by omega)
      exact ⟨_, _, by omega, hr []⟩
  obtain ⟨N₀, L₀, hN₀, h₀⟩ := arrive
  obtain ⟨l₁, l₂, _, hr'⟩ := WriteCompare.round_le E M (k := k + 1) (n := n) (by omega) (by omega)
  have h1 := hr' l
  have hEf := hdS_on_false hE L₀
  rcases Nat.lt_or_ge N₀ m with hlt | hge
  · have h2 := hd_prefix h₀ h (Nat.le_of_lt hlt)
    rw [show m - N₀ = (m - N₀ - 1) + 1 by omega] at h2
    rw [hd_pos h2] at hEf; cases hEf
  · have h2 := hd_prefix h h₀ hge
    have h3 := hd_prefix h2 h1 (by omega)
    rw [show 10 * (k + 1) + 5 - (N₀ - m) = (10 * (k + 1) + 5 - (N₀ - m) - 1) + 1 by omega] at h3
    rw [hd_pos h3] at hEf; cases hEf


/-! ## The mark `I` as the input's bottom -/

theorem I_not_T3 : ¬ Occ I Launch.T3 := by
  intro h
  rcases WriteCompare.Occ.app_inv h with e | h | h
  · cases e
  · cases h
  · rcases WriteCompare.Occ.app_inv h with e | h | h
    · cases e
    · cases h
    · rcases WriteCompare.Occ.app_inv h with e | h | h
      · cases e
      · cases h
      · cases h

theorem I_tw (E : Term) : ∀ k, Occ I (tw E k) → Occ I E
  | 0, h => h
  | k + 1, h => by
    rcases WriteCompare.Occ.app_inv h with e | h | h
    · cases e
    · exact absurd h I_not_T3
    · rcases WriteCompare.Occ.app_inv h with e | h | h
      · cases e
      · cases h
      · exact I_tw E k h

theorem I_in_twI : ∀ n, Occ I (tw I n)
  | 0 => .refl
  | n + 1 => .right _ (.right _ (I_in_twI n))

theorem big_twI : ∀ n p, Occ p (tw I n) → 5 ≤ sz p → Occ I p
  | 0, p, h, hs => by cases h; exact absurd hs (by decide)
  | n + 1, p, h, hs => by
    rcases WriteCompare.Occ.app_inv h with e | h | h
    · subst e; exact .right _ (.right _ (I_in_twI n))
    · exact absurd (Nat.le_trans hs h.sz_le) (by decide)
    · rcases WriteCompare.Occ.app_inv h with e | h | h
      · subst e; exact .right _ (I_in_twI n)
      · exact absurd (Nat.le_trans hs h.sz_le) (by decide)
      · exact big_twI n p h hs

/-- With the mark `I` as the input's bottom and no `I` in `E`, the new handle is not in the input. -/
theorem noN_twI (E : Term) (hE : ¬ Occ I E) (k n : Nat) : ¬ Occ (S ⬝ tw E (k + 1)) (tw I n) := by
  intro h
  have hs : 5 ≤ sz (S ⬝ tw E (k + 1)) := by
    rw [show sz (S ⬝ tw E (k + 1)) = 1 + sz (tw E (k + 1)) from rfl, WriteCompare.tw_sz]; omega
  have h1 := big_twI n _ h hs
  rcases WriteCompare.Occ.app_inv h1 with e | h1 | h1
  · cases e
  · cases h1
  · exact hE (I_tw E (k + 1) h1)

/-- **The shape of a return, with the mark `I` as the input's bottom** and no `I` in `E` (e.g. `E` pure `S`): no hypothesis
left. -/
theorem round_shape_I (E : Term) (hE : ¬ Occ I E) (k n m : Nat) (l : List Term)
    (h : Hd m (rs E I k n) (on (rs E I (k + 1) n) l)) :
    ∃ j₁ j₂ j₃, j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < m ∧
      (∃ a r, Hd j₁ (rs E I k n) (on S (a :: S :: tw E (k + 1) :: r))) ∧
      (∃ a r, Hd j₂ (rs E I k n) (on S (a :: (sg ⬝ cc) :: (S ⬝ tw E (k + 1)) :: r))) ∧
      ((∃ b r, Hd j₃ (rs E I k n) (on S ((sg ⬝ cc ⬝ (S ⬝ tw E (k + 1))) :: b :: tw I n :: r))) ∨
        (∃ a r, Hd j₃ (rs E I k n) (on S (a :: (sg ⬝ cc ⬝ (S ⬝ tw E (k + 1))) :: tw I n :: r)))) :=
  round_shape E I k n m l (noN_twI E hE k n) h

end ReturnLaw
