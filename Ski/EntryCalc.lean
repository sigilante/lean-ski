import Ski.GrowthWall
open Term HnfS

/-!
# The entry calculus: a pure program in front of a list of entries (UNIV-P4-FEEDBACK §214, §215, §217)

Notes: `notes/UNIV-P4-FEEDBACK.md` §214; reviews §215, §217.  From the probe `notes/checks/univ/probes/wzadd2_Calc.lean`.

A pure program `P` (over `S`) in front of a list of ENTRIES `es` (the designated arguments, arbitrary terms; a pure
entry is still an entry, not part of the program): the term `on P es`.  One head step is one of (`step_entries`, a
disjunction; that the cases exclude each other follows from the shape of `P`, with `stops`, and is not stated as a theorem)
* M0: `P` has three or more spine arguments: a step inside `P`; the entries are untouched; the program stays pure;
* M1: `P = S a b`, `es = e₁ :: r`: the entries become `e₁ :: (b e₁) :: r`, the program `a`;
* M2: `P = S a`, `es = e₁ :: e₂ :: r`: the entries become `e₂ :: (e₁ e₂) :: r`, the program `a`;
* M3: `P = S`, `es = e₁ :: e₂ :: e₃ :: r`: the result is `on e₁ (e₃ :: (e₂ e₃) :: r)`: `e₁` is CALLED.  If
  `e₁ = on q ys` the next state is `on q (ys ++ e₃ :: (e₂ e₃) :: r)` (`on_app`); with `q` pure, the program is
  `q` and the entries are `ys ++ …` (a "jump"); with `e₁` headed by a mark it is an arrival.
* Otherwise (`P = S a b` and no entry; `P = S a` and fewer than two; `P = S` and fewer than three) there is no step (`stops`).

THE ENTRIES ARE THE DESIGNATED ARGUMENTS: which part of a term is "the program" and which are "the entries" is given with the term `on P es`, not read off it; a pure entry is still an entry.

"CALL" in this module means an M3 step: an entry applied at the head.  It is not a call of the mark, as in `UnitMaker` or `PausedCounter`.

WHAT IS PROVED (`step_entries`, `stops`, `tail_kept`, `third_needs_call`), in one sentence: from a pure program on `a :: b :: T₀ ++ T` the run either still has a pure program and two entries in front of a tail ending in `T`, or it earlier passed through `S` on such a list with a non-empty rest, whose next step is an M3 calling the first entry on the head of that rest.
`tail_kept` holds for every `n`, and every term of a run is the endpoint of a prefix of it: so EVERY term before the first M3 step is a pure program in front of two entries and a list ending in `T`.

WHAT IS NOT PROVED.  POSITIONS ARE NOT TRACKED: nothing says where a given entry stands later; `tail_kept` is stated for the ENDPOINT of a run (and for one earlier term in its second case), and says nothing of the terms after the first M3 step.  "An entry at position three or later reaches position one or two only through an M3" is NOT a theorem here.  Nor is the statement about stored copies (`(b e₁) e₂` is created only by an M3 on `[e₁, b e₁, e₂, …]`); and `(b e₁)` CAN be applied to `e₂` at the head without `e₁` being called on `e₂` (`S (S S) S A H` reaches `S A H (A (S A) H)`: `applied_at_head`).
-/

namespace EntryCalc
open GrowthWall MonoRank
open ParityStack (Hd)
open SteeredLoop (on)

theorem on_app (t : Term) (l r : List Term) : on (on t l) r = on t (l ++ r) := List.foldl_append.symm

theorem pure_step {t u : Term} (h : step? t = some u) (ht : PureS t) : PureS u := by
  have hm := (pure_mono ht)
  have h2 := step_mono h hm.1
  have : rl u = S := by
    have h3 := h2.2; rw [hm.2] at h3
    rcases rl_leaf u with e | e | e <;> simp [e, rk] at h3 ⊢
  exact mono_pure h2.1 this
/-- **The trichotomy (with M0).**  Every head step from `on P es`, `P` over `S`, is one of M0, M1, M2, M3. -/
theorem step_entries {P : Term} (hP : PureS P) (es : List Term) {u : Term} (h : step? (on P es) = some u) :
    (∃ P', PureS P' ∧ step? P = some P' ∧ u = on P' es) ∨
    (∃ a b e₁ r, P = S ⬝ a ⬝ b ∧ es = e₁ :: r ∧ u = on a (e₁ :: (b ⬝ e₁) :: r)) ∨
    (∃ a e₁ e₂ r, P = S ⬝ a ∧ es = e₁ :: e₂ :: r ∧ u = on a (e₂ :: (e₁ ⬝ e₂) :: r)) ∨
    (∃ e₁ e₂ e₃ r, P = S ∧ es = e₁ :: e₂ :: e₃ :: r ∧ u = on e₁ (e₃ :: (e₂ ⬝ e₃) :: r)) := by
  have hs : hd (on P es) = S := by rw [hd_on]; exact hd_pure hP
  obtain ⟨x, g, s, r, ha, hu⟩ := step_S h hs
  rw [args_on] at ha
  have hPe : P = on S (args P) := by rw [← hd_pure hP, on_hd_args]
  rcases hl : args P with _ | ⟨x1, _ | ⟨g1, _ | ⟨s1, rp⟩⟩⟩ <;> rw [hl] at ha hPe
  · simp only [List.nil_append] at ha
    subst ha
    exact .inr (.inr (.inr ⟨_, _, _, _, hPe, rfl, by rw [hu]; rfl⟩))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ha
    obtain ⟨e1, e2⟩ := ha
    subst e1; subst e2
    exact .inr (.inr (.inl ⟨_, _, _, _, hPe, rfl, by rw [hu]; rfl⟩))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ha
    obtain ⟨e1, e2, e3⟩ := ha
    subst e1; subst e2; subst e3
    exact .inr (.inl ⟨_, _, _, _, hPe, rfl, by rw [hu]; rfl⟩)
  · simp only [List.cons_append, List.cons.injEq] at ha
    obtain ⟨e1, e2, e3, e4⟩ := ha
    subst e1; subst e2; subst e3; subst e4
    have h1 : step? P = some (on (x1 ⬝ s1 ⬝ (g1 ⬝ s1)) rp) := by
      rw [hPe]; exact step_on (rfl : step? (S ⬝ x1 ⬝ g1 ⬝ s1) = some _) rp
    exact .inl ⟨_, pure_step h1 hP, h1, by rw [hu, on_app]⟩


/-- **The stops**: with too few entries there is no step: `S a b` alone; `S a` on one entry; `S` on two, on one, or alone. -/
theorem stops (a b e₁ e₂ : Term) :
    step? (S ⬝ a ⬝ b) = none ∧ step? (S ⬝ a ⬝ e₁) = none ∧ step? (S ⬝ e₁ ⬝ e₂) = none ∧ step? (S ⬝ e₁) = none ∧ step? S = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **THE TAIL IS KEPT UNTIL A CALL.**  Start from a pure program on `a :: b :: (T₀ ++ T)`.  Along any head run,
either every term has the form `on P' (a' :: b' :: (T₁ ++ T))` with `P'` pure (the list `T` stays a suffix,
behind at least two entries), or the run has passed, at some earlier step `m`, through a term
`on S (a' :: b' :: (T₁ ++ T))` with `T₁ ++ T` non-empty, at which the next step is an M3: `a'` is called on the
head of `T₁ ++ T`.  This is stated for the endpoint `v` of any run, so it holds of every term before the first M3
step; positions of single entries are not tracked. -/
theorem tail_kept (T : List Term) : ∀ {n : Nat} {t v : Term}, Hd n t v → ∀ {P a b : Term} {T₀ : List Term},
    PureS P → t = on P (a :: b :: (T₀ ++ T)) →
    (∃ P' a' b' T₁, PureS P' ∧ v = on P' (a' :: b' :: (T₁ ++ T))) ∨
    (∃ m a' b' T₁, m < n ∧ Hd m t (on S (a' :: b' :: (T₁ ++ T))) ∧ T₁ ++ T ≠ []) := by
  intro n t v h
  induction h with
  | refl t => intro P a b T₀ hP e; exact .inl ⟨P, a, b, T₀, hP, e⟩
  | @step n t t₁ t' h1 hs hrest ih =>
    intro P a b T₀ hP e
    subst e
    have lift : ((∃ P' a' b' T₁, PureS P' ∧ t' = on P' (a' :: b' :: (T₁ ++ T))) ∨
        (∃ m a' b' T₁, m < n ∧ Hd m t₁ (on S (a' :: b' :: (T₁ ++ T))) ∧ T₁ ++ T ≠ [])) →
        ((∃ P' a' b' T₁, PureS P' ∧ t' = on P' (a' :: b' :: (T₁ ++ T))) ∨
        (∃ m a' b' T₁, m < n + 1 ∧ Hd m (on P (a :: b :: (T₀ ++ T))) (on S (a' :: b' :: (T₁ ++ T))) ∧ T₁ ++ T ≠ [])) := by
      rintro (hl | ⟨m, a', b', T₁, hm, hh, hne⟩)
      · exact .inl hl
      · exact .inr ⟨m + 1, a', b', T₁, Nat.succ_lt_succ hm, .step h1 hs hh, hne⟩
    rcases step_entries hP _ h1 with ⟨P', hP', _, e⟩ | ⟨a₁, b₁, e₁, r, eP, es, e⟩ | ⟨a₁, e₁, e₂, r, eP, es, e⟩ | ⟨e₁, e₂, e₃, r, eP, es, e⟩
    · exact lift (ih hP' e)
    · injection es with ea er
      subst ea; subst er
      have hp : PureS a₁ := by rw [eP] at hP; exact hP.app_inv.1.app_inv.2
      exact lift (ih (T₀ := b :: T₀) hp e)
    · injection es with ea er
      injection er with eb er
      subst ea; subst eb; subst er
      have hp : PureS a₁ := by rw [eP] at hP; exact hP.app_inv.2
      exact lift (ih (T₀ := T₀) hp e)
    · injection es with ea er
      injection er with eb er
      subst ea; subst eb; subst eP
      refine .inr ⟨0, a, b, T₀, Nat.succ_pos n, .refl _, ?_⟩
      rw [er]; exact List.cons_ne_nil _ _

/-- The same for a tail that begins with a given third entry `e₃`: if a run from a pure program on `a :: b :: e₃ :: r` reaches a term that is
not of the form `on P' (a' :: b' :: (T₁ ++ e₃ :: r))` with `P'` pure, then it passed through an M3. -/
theorem third_needs_call {P a b e₃ : Term} {r : List Term} (hP : PureS P) {n : Nat} {v : Term}
    (h : Hd n (on P (a :: b :: e₃ :: r)) v)
    (hv : ¬ ∃ P' a' b' T₁, PureS P' ∧ v = on P' (a' :: b' :: (T₁ ++ e₃ :: r))) :
    ∃ m a' b' T₁, m < n ∧ Hd m (on P (a :: b :: e₃ :: r)) (on S (a' :: b' :: (T₁ ++ e₃ :: r))) := by
  rcases tail_kept (e₃ :: r) h (T₀ := []) hP rfl with hl | ⟨m, a', b', T₁, hm, hh, _⟩
  · exact absurd hl hv
  · exact ⟨m, a', b', T₁, hm, hh⟩

/-- `(S A)` is applied to `H` at the head although `A` is not called on `H`: for all `A`, `H`. -/
theorem applied_at_head (A H : Term) : Hd 3 (S ⬝ (S ⬝ S) ⬝ S ⬝ A ⬝ H) (S ⬝ A ⬝ H ⬝ (A ⬝ (S ⬝ A) ⬝ H)) := .of_runH rfl

end EntryCalc

