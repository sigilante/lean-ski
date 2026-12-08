import Ski.Register
open Term HnfS

/-!
# The reads of the closed counting run, with labels (UNIV-P4-FEEDBACK §123)

Notes: `notes/UNIV-P4-FEEDBACK.md` §123; `notes/checks/univ/fb148_register.py` (A4).

In the closed term `N 0 (N 0)` of `Register` the programs of the letters and of the base are the same term `vh`, so plain terms cannot say which place is called.  Here they carry labels: terms over `S`, `a`, `f`,
where `a` stands for the `vh` in a letter and `f` for the one in the base.  A label that comes to the head is logged and replaced by `vh` without label, which takes no step; all else is the S-rule.  The two kinds of
step exclude each other (`excl`), so a run is determined by its start (`Run.det`) and no read is left out of the log.

* `lcount`: the start `N 0 (N 0)`, with labels, has the log `f, wd n` at step `5 + 18 n + 17 n (n - 1) / 2`, at the state `N n (N (n + 1))`, for every `n`: one read of `f` at the start, then in round `n` the
  reads `a ^ n f`.
* `reads_only`: **there are no other reads**: the log after any number of steps is a prefix of `f, wd n` for some `n`.
* `reads_not_periodic`: **the sequence of reads is not eventually periodic.**
* `Run.er`, `er_start`, `er_state`: without the labels this is the head run of `N 0 (N 0)`, step for step.

**What this is not.**  It is about this one closed run, not about general programs `A`, `F` or about two numbers.  No choice depends on what is read.  Nothing is said about universality.
-/

namespace RegisterReads
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter Travel Register

/-! ## Labelled terms -/

/-- Terms over `S` and two labelled copies `a`, `f` of `vh`. -/
inductive L | s | a | f | ap (x y : L)
local infixl:70 " ∙ " => L.ap
/-- A pure S term without labels. -/
def em : Term → L | .app x y => em x ∙ em y | _ => .s
def lvh : L := em vh
/-- The labels erased. -/
def er : L → Term | .s => S | .a => vh | .f => vh | x ∙ y => er x ⬝ er y

/-- The S-step at the head; a label at the head blocks it. -/
def sH : L → Option L
  | .ap (.ap (.ap .s x) y) z => some (x ∙ z ∙ (y ∙ z))
  | .ap g z => (sH g).map (· ∙ z)
  | _ => none
/-- A label at the head is read: it is logged and replaced by `vh` without label. -/
def dH : L → Option (Bool × L)
  | .a => some (false, lvh)
  | .f => some (true, lvh)
  | .ap g z => (dH g).map fun q => (q.1, q.2 ∙ z)
  | .s => none

/-- `Run w n t T`: a run with `n` S-steps from `t` to `T` and the log `w` (`false` for `a`, `true` for `f`).  Every read is logged, since the two kinds of step exclude each other (`excl`). -/
inductive Run : List Bool → Nat → L → L → Prop
  | refl (t : L) : Run [] 0 t t
  | st {w n t t₁ T} : sH t = some t₁ → Run w n t₁ T → Run w (n + 1) t T
  | rd {w n b t t₁ T} : dH t = some (b, t₁) → Run w n t₁ T → Run (b :: w) n t T

theorem excl : ∀ {t : L} {u : L} {q : Bool × L}, sH t = some u → dH t = some q → False := by
  intro t
  induction t with
  | s => intro _ _ h; cases h
  | a => intro _ _ h; cases h
  | f => intro _ _ h; cases h
  | ap g z ih _ =>
    intro u q h1 h2
    unfold sH at h1
    split at h1
    · rename_i e; cases e; simp [dH] at h2
    · rename_i g' z' _ e
      cases e
      simp only [dH] at h2
      cases hs : sH g with
      | none => simp [hs] at h1
      | some _ =>
        cases hd : dH g with
        | none => simp [hd] at h2
        | some _ => exact ih hs hd
    · cases h1

theorem Run.trans {w w' n m t u T} (h : Run w n t u) (h' : Run w' m u T) : Run (w ++ w') (n + m) t T := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | st h1 _ ih => rw [Nat.succ_add]; exact .st h1 (ih h')
  | rd h1 _ ih => exact .rd h1 (ih h')
theorem Run.cast {w w' n m t T} (h : Run w n t T) (e : w = w') (e' : n = m) : Run w' m t T := e ▸ e' ▸ h

/-- Determinism: of two runs from one term, one extends the other. -/
theorem Run.det {w n t T} (h : Run w n t T) : ∀ {w' n' T'}, Run w' n' t T' → w <+: w' ∨ (w' <+: w ∧ n' ≤ n) := by
  induction h with
  | refl => exact fun _ => .inl (List.nil_prefix)
  | st h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl h
      · exact .inr ⟨h, Nat.succ_le_succ e⟩
    | rd h2 _ => exact (excl h1 h2).elim
  | rd h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 _ => exact (excl h2 h1).elim
    | rd h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl ((let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩))
      · exact .inr ⟨(let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩), e⟩

def ons (t : L) (r : List L) : L := r.foldl L.ap t

theorem sH_app {t u : L} (h : sH t = some u) (z : L) : sH (t ∙ z) = some (u ∙ z) := by
  unfold sH
  split
  · rename_i e; cases e; simp [sH] at h
  · rename_i e; cases e; rw [h]; rfl
  · rename_i h1 h2; exact (h2 _ _ rfl).elim

theorem Run.app {w n t T} (h : Run w n t T) (z : L) : Run w n (t ∙ z) (T ∙ z) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact .st (sH_app h1 z) ih
  | rd h1 _ ih => exact .rd (by simp only [dH, h1]; rfl) ih
theorem Run.apps {w n t T} (h : Run w n t T) : ∀ r, Run w n (ons t r) (ons T r)
  | [] => h
  | z :: r => (h.app z).apps r

/-- `n` S-steps. -/
def ev : Nat → L → Option L
  | 0, t => some t
  | n + 1, t => (sH t).bind (ev n)

theorem ev_run : ∀ {n t T}, ev n t = some T → Run [] n t T
  | 0, _, _, h => by cases h; exact .refl _
  | n + 1, t, T, h => by
    cases h1 : sH t with
    | none => simp [ev, h1] at h
    | some u => simp only [ev, h1, Option.bind_some] at h; exact .st h1 (ev_run h)

/-! ## The machine with labels -/

/-- The state with the tape `Z`. -/
def lst (Z t : L) : L := em g ∙ (em (J cc) ∙ Z) ∙ t
def lA : L := .s ∙ .a
def l0 : L := .s ∙ (.s ∙ .f) ∙ lA
/-- The numbers of `Register`, with `a` in each letter and `f` in the base. -/
def lN : Nat → L | 0 => l0 | n + 1 => lA ∙ lN n

theorem rd1 {b w n u x T} (h : dH u = some (b, x)) (r : List L) (h2 : Run w n (ons x r) T) : Run (b :: w) n (ons u r) T := by
  have : ∀ (r : List L) (u x : L), dH u = some (b, x) → dH (ons u r) = some (b, ons x r) := by
    intro r
    induction r with
    | nil => exact fun _ _ h => h
    | cons z r ih => exact fun u x h => ih _ _ (by simp only [dH, h]; rfl)
  exact .rd (this r u x h) h2

theorem ldrop (x C : L) : ∃ t' y, Run [] 3 (lvh ∙ x ∙ C) (lst C t' ∙ y) := ⟨_, _, ev_run rfl⟩

theorem lletter (N E t : L) (r : List L) : ∃ t' r', Run [false] 17 (ons (lst (lA ∙ N ∙ E) t) r) (ons (lst (N ∙ E) t') r') := by
  have h1 : ∃ q1 q2 q3 q4 q5 q6 q7, Run [] 14 (lst (lA ∙ N ∙ E) t) (.a ∙ E ∙ (N ∙ E) ∙ q1 ∙ q2 ∙ q3 ∙ q4 ∙ q5 ∙ q6 ∙ q7) := ⟨_, _, _, _, _, _, _, ev_run rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, h1⟩ := h1
  obtain ⟨t', y, h2⟩ := ldrop E (N ∙ E)
  refine ⟨t', y :: q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: r, ?_⟩
  exact (h1.apps r).trans (rd1 (u := .a ∙ E ∙ (N ∙ E)) rfl (q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: r) (h2.apps _))

theorem lbase (E t : L) (r : List L) : ∃ t' r', Run [true] 18 (ons (lst (l0 ∙ E) t) r) (ons (lst (E ∙ (lA ∙ E)) t') r') := by
  have h1 : ∃ q1 q2 q3 q4 q5 q6 q7, Run [] 15 (lst (l0 ∙ E) t) (.f ∙ (lA ∙ E) ∙ (E ∙ (lA ∙ E)) ∙ q1 ∙ q2 ∙ q3 ∙ q4 ∙ q5 ∙ q6 ∙ q7) := ⟨_, _, _, _, _, _, _, ev_run rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, h1⟩ := h1
  obtain ⟨t', y, h2⟩ := ldrop (lA ∙ E) (E ∙ (lA ∙ E))
  refine ⟨t', y :: q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: r, ?_⟩
  exact (h1.apps r).trans (rd1 (u := .f ∙ (lA ∙ E) ∙ (E ∙ (lA ∙ E))) rfl (q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: r) (h2.apps _))

theorem lround (E : L) : ∀ (n : Nat) (t : L) (r : List L), ∃ t' r',
    Run (List.replicate n false ++ [true]) (17 * n + 18) (ons (lst (lN n ∙ E) t) r) (ons (lst (E ∙ (lA ∙ E)) t') r')
  | 0, t, r => lbase E t r
  | n + 1, t, r =>
    let ⟨t₁, r₁, h1⟩ := lletter (lN n) E t r
    let ⟨t', r', h2⟩ := lround E n t₁ r₁
    ⟨t', r', (h1.trans h2).cast rfl (by omega)⟩

theorem lstart : ∃ t y, Run [true] 5 (l0 ∙ l0) (lst (l0 ∙ lN 1) t ∙ y) := by
  have h1 : Run [] 2 (l0 ∙ l0) (.f ∙ lN 1 ∙ (l0 ∙ lN 1)) := ev_run rfl
  obtain ⟨t', y, h2⟩ := ldrop (lN 1) (l0 ∙ lN 1)
  exact ⟨t', y, h1.trans (rd1 (u := .f ∙ lN 1 ∙ (l0 ∙ lN 1)) rfl [] h2)⟩

/-- **The closed run with all its reads**: `f` at step 2, then `wd n`, at the state `N n (N (n + 1))`. -/
theorem lcount : ∀ n, ∃ t' r', Run (true :: wd n) (5 + 18 * n + 17 * (n * (n - 1) / 2)) (l0 ∙ l0) (ons (lst (lN n ∙ lN (n + 1)) t') r')
  | 0 => let ⟨t, y, h⟩ := lstart; ⟨t, [y], h⟩
  | n + 1 =>
    let ⟨t, r, h⟩ := lcount n
    let ⟨t', r', h2⟩ := lround (lN (n + 1)) n t r
    ⟨t', r', (h.trans h2).cast rfl (by rw [tri]; omega)⟩

/-- **Complete**: whatever the labelled run has read after any number of steps is a prefix of `F`, `wd n`. -/
theorem reads_only {w m T} (h : Run w m (l0 ∙ l0) T) : ∃ n, w <+: true :: wd n := by
  obtain ⟨_, _, h'⟩ := lcount (m + 1)
  rcases h.det h' with h | ⟨_, e⟩
  · exact ⟨_, h⟩
  · exact absurd e (by omega)

/-- **The reads of the closed term are not eventually periodic.** -/
theorem reads_not_periodic (q p : Nat) (hp : 1 ≤ p) : ∃ w m T i, Run w m (l0 ∙ l0) T ∧ q ≤ i ∧ i + p < w.length ∧ w[i]? ≠ w[i + p]? := by
  obtain ⟨n, i, h1, h2, h3⟩ := wd_not_periodic q p hp
  obtain ⟨_, _, h⟩ := lcount n
  refine ⟨_, _, _, i + 1, h, by omega, by rw [List.length_cons]; omega, ?_⟩
  rw [show i + 1 + p = (i + p) + 1 from by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]; exact h3

/-! ## Without the labels -/

theorem er_vh : er lvh = vh := rfl
theorem er_start : er (l0 ∙ l0) = N 0 ⬝ N 0 := rfl

theorem er_lN : ∀ n, er (lN n) = N n
  | 0 => rfl
  | n + 1 => by show p ⬝ er (lN n) = _; rw [er_lN n]; rfl

theorem er_d : ∀ {t b u}, dH t = some (b, u) → er u = er t := by
  intro t
  induction t with
  | s => intro _ _ h; cases h
  | a => intro _ _ h; cases h; rfl
  | f => intro _ _ h; cases h; rfl
  | ap g z ih _ =>
    intro b u h
    simp only [dH] at h
    cases hd : dH g with
    | none => simp [hd] at h
    | some q => rw [hd] at h; cases h; show er q.2 ⬝ _ = er g ⬝ _; rw [ih (b := q.1) (u := q.2) hd]

theorem er_s : ∀ {t u}, sH t = some u → Hd 1 (er t) (er u) := by
  intro t
  induction t with
  | s => intro _ h; cases h
  | a => intro _ h; cases h
  | f => intro _ h; cases h
  | ap g z ih _ =>
    intro u h
    unfold sH at h
    split at h
    · rename_i e; cases e; cases h; exact .of_runH rfl
    · rename_i e; cases e
      cases hs : sH g with
      | none => simp [hs] at h
      | some g' => rw [hs] at h; cases h; exact (ih hs).apps [er z]
    · cases h
/-- **Erasing the labels gives the head run of the pure S term, step for step**; a read takes no step. -/
theorem Run.er {w n t T} (h : Run w n t T) : Hd n (er t) (er T) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact ((er_s h1).trans ih).cast (by omega)
  | rd h1 _ ih => rw [← er_d h1]; exact ih

theorem er_ons : ∀ (r : List L) (t : L), er (ons t r) = on (er t) (r.map er)
  | [], _ => rfl
  | z :: r, t => er_ons r (t ∙ z)

/-- The states of `lcount` without labels. -/
theorem er_state (n : Nat) (t : L) (r : List L) :
    er (ons (lst (lN n ∙ lN (n + 1)) t) r) = on (g ⬝ (J cc ⬝ (N n ⬝ N (n + 1))) ⬝ er t) (r.map er) := by
  rw [er_ons, ← er_lN n, ← er_lN (n + 1)]; rfl

end RegisterReads
