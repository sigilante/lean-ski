import Ski.Forget
open Term HnfS

/-!
# RaceForget: after the last race the run is the same for every list (Goal E, Design B, the law)

Design B of Goal E: the count and the input are blocks of ONE list of S29's racing letters
`L c [·] = S (S (S S c) [·])` (`Race.L`), the comparison is S29's race (`Race`, `Forget.to_exit_le`) between the
two newest blocks, and the base of the count block is `S u` with `u` the restart program, the HOLE.  The state at
the last comparison of a cycle is
`num us (S u) ⬝ B ⬝ (num (pre ++ c :: ws) Q ⬝ X)` on `r`, with `us.length = pre.length + 1`:
the count block `us` is used up against the first letters `pre` of the input block and its last letter meets the
letter `c`; `ws` (what is left of the input block) and `Q` are what the exit leaves.  Everything else — the older
blocks of the list, the copies kept for the next cycle, the junk — is in the slots `B`, `X` and in `r`.

PROVED (`S`-only head steps `Hd`).
* `forget_gen_x`: `Forget.forget_gen` with its witness exported: the two runs go through the SAME labelled state
  `(q, V)`; only the term put for the unknown and the part below differ, and the unknown is not at the head.
* `exit_parallel`: for every `u`, `c`, `N`: if `n` steps from `Forget.Exit u c N X β` reach `v`, then there are
  `q`, `V` with the unknown not at the head (`mk 2 q = false`), `v = tm (pst 2 (lab 0 X) (q, V))` on `β`, and
  `n` steps from `Exit u c N X' β'` reach `tm (pst 2 (lab 0 X') (q, V))` on `β'`, for every `X'`, `β'`.
  So after the exit: `β` is never read, the slot `X` is carried but never at the head, and step by step the
  term is the image of one state `(q, V)` that does not depend on `X`, `β`.
* **`designB_parallel`**: two states at the last comparison with the same `u`, `Q`, `c`, `ws` — but any count
  lengths, any letters in `us`, `pre`, any slots `B`, `X` and any further arguments — reach the exit after
  `8 * us.length + 1` resp. `8 * us'.length + 1` steps, and `n` steps later they are the images of the same
  labelled state `(q, V)`, for every `n`.  This holds for EVERY restart program `u`.
  Hence the restart cannot read the list: whatever the run does after the exit, it does the same number of
  steps after its own exit (`8 |us| + 1` resp. `8 |us'| + 1` steps after the start), at the same labelled redex,
  for every length of the count block (`u`, `c`, `Q`, `ws` fixed).  The invariants are those of `Forget`: three entries that are not
  towers keep everything below them (`three_bury`), and the slot of the half number `Y = L c N X` never comes to
  the head (`after_race`).
* CONTROL (`Fuel.iter`, the head run with the rules of `K` and `I` on): the law FAILS.
  `exit_K`: with `u = K (K (K I))`, 4 steps from `Exit u c N X (b :: β)` reach `b` on `β`, for all `c`, `N`,
  `X`, `b`, `β`: the restart reads the entry below the three.  `exit_parallel_fails_K`: so the head atom after 4
  steps depends on `β` (`S` against `K`).  The law is about `S` (no entry is ever dropped), not about the
  template.

SCOPE / NOT CLAIMED.  Only the exit case `to_exit_le` (the count block is used up first) is covered;
`to_exit_lt` is not.  Over `Hd`, a `u` whose head is not `S` stops the run at the exit, and the law is then
trivial.  `designB_parallel` does not by itself refute a restart lemma: a state `(q, V)` reached at
a step that depends on the length could still be a round state, with the numbers it needs made by `u` from its
own text (then `u` alone, on constant data, would be the whole search) or supplied by the term in the slot
without that term coming to the head.  That neither happens is a hand argument, not a theorem.  What is proved is
that nothing below the three entries is read and that the run is uniform in `X`.  The law needs the exit in the
form `Exit u c N X β` with `u`, `c`, `N` the same for all lengths: a design whose exit leaves a rest `ws` that
grows, or whose codes vary with the length, is not covered (data in codes and bases is kept, `Forget`).
Nothing about universality.
-/

namespace RaceForget
open ParityStack SlotToll Forget
open SteeredLoop (on)
open Race (num)

local infixl:70 " ∙ " => LT.app

/-- **The run forgets, with the witness**: both runs pass through the same labelled state `(q, V)`. -/
theorem forget_gen_x {m : Nat} {t : LT} (g : Good m t) (hd : ∀ β, Dead β (st t β)) (X X' : LT) {β β' : List LT}
    (hβ : ∀ v ∈ β, has (mk m) v = false) (hβ' : ∀ v ∈ β', has (mk m) v = false) {hs : List Lf} {s : St}
    (h : Run hs (st (put m X t) β) s) :
    ∃ (q : Lf) (V : List LT), mk m q = false ∧ s = pst m X (q, V ++ β) ∧
      Run hs (st (put m X' t) β') (pst m X' (q, V ++ β')) := by
  have e1 : ∀ X {β : List LT}, (∀ v ∈ β, has (mk m) v = false) → st (put m X t) β = pst m X (st t β) := fun X β hβ => by
    rw [← put_st β g.hd, put_map hβ]
  have nv : ∀ β gs s', Run gs (st t β) s' → mk m s'.1 = false := fun β gs _ h =>
    never gs.length _ β g (hd β) gs _ (Nat.le_refl _) h
  obtain ⟨s₀, h1, rfl⟩ := lift_put h _ (e1 X hβ) (nv β)
  obtain ⟨V, hV, h2⟩ := twin (β' := β') h1 (args _) rfl (hd β) (hd β')
  have h3 := put_run (X := X') h2 (nv β')
  refine ⟨s₀.1, V, nv β _ _ h1, ?_, by rw [e1 X' hβ']; exact h3⟩
  rw [← hV]

theorem map_er_lab : ∀ ρ : List Term, (ρ.map (lab 0)).map er = ρ
  | [] => rfl
  | a :: ρ => by rw [List.map_cons, List.map_cons, er_lab, map_er_lab ρ]

theorem free_map_lab (β : List Term) : ∀ v ∈ β.map (lab 0), has (mk 2) v = false := fun v hv => by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv; exact free_lab t 0

/-- The image of a labelled state above a part without the unknown. -/
theorem tm_pst_app (Y : LT) (q : Lf) (V : List LT) (β : List Term) :
    tm (pst 2 Y (q, V ++ β.map (lab 0))) = on (tm (pst 2 Y (q, V))) β := by
  show on (er (.leaf q)) (((V ++ β.map (lab 0)).map (put 2 Y)).map er) =
    on (on (er (.leaf q)) ((V.map (put 2 Y)).map er)) β
  rw [List.map_append, put_map (free_map_lab β), List.map_append, map_er_lab]
  exact List.foldl_append ..

/-- **After the exit of a race the run is uniform**: the same labelled state for every slot `X` and every part
`β` below the three entries; `β` is not read and the unknown is not at the head. -/
theorem exit_parallel (u c N X X' : Term) (β β' : List Term) {n : Nat} {v : Term} (h : Hd n (Exit u c N X β) v) :
    ∃ (q : Lf) (V : List LT), mk 2 q = false ∧ v = on (tm (pst 2 (lab 0 X) (q, V))) β ∧
      Hd n (Exit u c N X' β') (on (tm (pst 2 (lab 0 X') (q, V))) β') := by
  have p : Parts 2 (lab 0 c) (lab 0 N) (lab 0 N) (lab 0 c) (.leaf (none, 0) ∙ lab 0 u) (lab 0 u) :=
    ⟨free_lab _ _, free_lab _ _, free_lab _ _, free_lab _ _, has_app.mpr ⟨rfl, free_lab _ _⟩, free_lab _ _⟩
  have et : ∀ X β, on (er (put 2 (lab 0 X) (top3 (lab 0 c) (lab 0 N) (lab 0 N) (lab 0 c) (.leaf (none, 0) ∙ lab 0 u) (lab 0 u)
      (.leaf (some 2, 0))))) β = Exit u c N X β := fun X β => by
    simp only [top3, Hh, Yy, Lt, put_app, put_S, put_un, put_lab, er, er_lab]; rfl
  have et2 : ∀ (t : LT) X (β : List Term), tm (st (put 2 (lab 0 X) t) (β.map (lab 0))) = on (er (put 2 (lab 0 X) t)) β :=
    fun t X β => by rw [tm_st, map_er_lab]
  rw [← et] at h
  obtain ⟨hs, s, e, h1, rfl⟩ := SlotToll.lift h _ (et2 _ X β)
  obtain ⟨q, V, hq, rfl, h2⟩ := forget_gen_x (exit_good p 0) (exit_dead _ _ _ _ _ _ _) (lab 0 X) (lab 0 X')
    (free_map_lab β) (free_map_lab β') h1
  refine ⟨q, V, hq, tm_pst_app _ q V β, ?_⟩
  have h3 := h2.toHd
  rw [et2, et, e, tm_pst_app] at h3
  exact h3

/-- A head run is determined by its start: the rest of a longer run. -/
theorem hd_rest : ∀ {a : Nat} {t e : Term}, Hd a t e → ∀ {n : Nat} {v : Term}, Hd (a + n) t v → Hd n e v := by
  intro a t e h
  induction h with
  | refl _ => intro n v h'; rw [Nat.zero_add] at h'; exact h'
  | @step k t t₁ e h1 _ _ ih =>
    intro n v h'
    rw [Nat.succ_add] at h'
    cases h' with
    | step h1' _ h3 =>
      rw [h1] at h1'
      cases h1'
      exact ih h3

/-- **Design B: the last race forgets the list**, for every restart program `u`.  Two states at the last
comparison with the same `u`, `Q`, `c`, `ws` reach their exits `Exit u c (num ws Q) X₁ β`, `Exit u c (num ws Q) X₁' β'`
after `8 * us.length + 1` resp. `8 * us'.length + 1` steps; and for every `n`, the terms `n` steps after the two
exits are the images of the same labelled state `(q, V)`, above `β` resp. `β'`, with the unknown not at the head. -/
theorem designB_parallel (u Q c : Term) (ws pre us pre' us' : List Term)
    (hl : us.length = pre.length + 1) (hl' : us'.length = pre'.length + 1) (B X B' X' : Term) (r r' : List Term) :
    ∃ (X₁ X₁' : Term) (β β' : List Term),
      Hd (8 * us.length + 1) (on (num us (S ⬝ u) ⬝ B ⬝ (num (pre ++ c :: ws) Q ⬝ X)) r) (Exit u c (num ws Q) X₁ β) ∧
      Hd (8 * us'.length + 1) (on (num us' (S ⬝ u) ⬝ B' ⬝ (num (pre' ++ c :: ws) Q ⬝ X')) r')
        (Exit u c (num ws Q) X₁' β') ∧
      ∀ (n : Nat) (v : Term), Hd n (Exit u c (num ws Q) X₁ β) v →
        ∃ (q : Lf) (V : List LT), mk 2 q = false ∧ v = on (tm (pst 2 (lab 0 X₁) (q, V))) β ∧
          Hd n (Exit u c (num ws Q) X₁' β') (on (tm (pst 2 (lab 0 X₁') (q, V))) β') := by
  obtain ⟨X₁, β, h1⟩ := to_exit_le u Q c ws pre us hl B X r
  obtain ⟨X₁', β', h1'⟩ := to_exit_le u Q c ws pre' us' hl' B' X' r'
  exact ⟨X₁, X₁', β, β', h1, h1', fun n v h => exit_parallel u c (num ws Q) X₁ X₁' β β' h⟩

/-! ## Control: with the rule of `K` the law fails -/

theorem step_app {h h' : Term} (a : Term) (hs : step? h = some h') : step? (h ⬝ a) = some (h' ⬝ a) := by
  rw [step?]
  · rw [hs]
  all_goals (intros; rename_i e; cases e; cases hs)

theorem iter_app : ∀ (n : Nat) {f f' : Term} (a : Term), iter n f = some f' → iter n (f ⬝ a) = some (f' ⬝ a)
  | 0, f, f', a, h => by
    simp only [iter, Option.some.injEq] at h; subst h; rfl
  | n + 1, f, f', a, h => by
    cases h1 : step? f with
    | none => simp [iter, h1] at h
    | some f₁ =>
      simp only [iter, h1, Option.bind_some] at h
      show (step? (f ⬝ a)).bind (iter n) = some (f' ⬝ a)
      rw [step_app a h1]
      exact iter_app n a h

theorem iter_on {n : Nat} : ∀ (r : List Term) {f f' : Term}, iter n f = some f' → iter n (on f r) = some (on f' r)
  | [], _, _, h => h
  | a :: r, f, f', h => iter_on r (f := f ⬝ a) (iter_app n a h)

/-- With `u = K (K (K I))` the restart drops the three entries and calls the one below them. -/
theorem exit_K (c N X b : Term) (β : List Term) :
    iter 4 (Exit (K ⬝ (K ⬝ (K ⬝ I))) c N X (b :: β)) = some (on b β) := by
  have h : ∀ (h1 h2 h3 : Term), iter 4 (K ⬝ (K ⬝ (K ⬝ I)) ⬝ h1 ⬝ h2 ⬝ h3 ⬝ b) = some b := fun _ _ _ => rfl
  exact iter_on β (h _ _ _)

/-- The head atom 4 steps after the exit depends on what lies below the three entries. -/
theorem exit_parallel_fails_K (c N X : Term) :
    (iter 4 (Exit (K ⬝ (K ⬝ (K ⬝ I))) c N X [S])).map atom ≠ (iter 4 (Exit (K ⬝ (K ⬝ (K ⬝ I))) c N X [K])).map atom := by
  rw [exit_K, exit_K]
  intro h; cases h

end RaceForget
