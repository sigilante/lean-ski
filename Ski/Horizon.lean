import Ski.Routing

/-!
# The two-argument horizon of pure S

Terms are `PureSBasics.Open.VTerm` (pure S with variables); `Routing.vc t = true` says that `t` is closed.
`HStep` contracts the head redex: `S f g x r₁ ⋯ r_m → f x (g x) r₁ ⋯ r_m`.  There is no step from a term with a
variable at the head, so a head reduction stops at the first variable that reaches the head.  The step is unique
(`step_list`), so a sequence of `HStep`s is the head reduction.

**Theorem** `horizon`.  Let `x` be closed, `a`, `b` variables (not necessarily distinct) and `ρ` any list of terms.  If the
head reduction of `x a b ρ` reaches a term with a variable at the head, that variable is `a` or `b`.  The statement is about
variable names: if `a` or `b` also occurs in `ρ`, it does not say which occurrence came to the head.  `horizon_ne`: a variable
different from `a` and `b` never comes to the head.  So if `a₁, a₂, a₃, …` are distinct variables, the variable at the head of
`x a₁ a₂ a₃ ⋯` is `a₁` or `a₂`, never a later one.  Both occur: `S a b c → a c (b c)` (`first_occurs`) and
`S (S S) (S S) a b →⁵ b ⋯` (`second_occurs`).

**Theorem** `horizon_total`.  If at least one term follows `a` and `b`, every term that the head reduction reaches has `a` or `b`
at the head or a further head step.  So the reduction is infinite or stops with `a` or `b` at the head, never with `S`.  The
hypothesis is needed: `S a b` has no step and `S` at the head.

**Relation to `WriteOnlyMono`** (release v1.33.0).  For `a = x₀`, `b = x₁`, `ρ = x₂ ⋯ x_N` with `N ≥ 2`, `horizon` and
`horizon_total` specialize to `WriteOnlyMono.first_head` and `WriteOnlyMono.hnf_head`, up to the presentation of head
reduction (`hstep`, `viter` there).  Conversely, those theorems give the general case by renaming and substitution, and `ρ = []` by adding an
argument.  That derivation is by hand, not in Lean.  The proof here is direct and shorter; it does not use that file.

**Not implied by the invariant of Visser and van Oostrom** (terms whose right spines end in a variable; *Dance of the Starlings*, Thm 22):
the two leading VARIABLES are needed: with `x = S` applied to the open term `S S a` and then `b`, `c`, the
third argument `c` comes first: `S (S S a) b c →³ c ⋯` (`third_after_open`).  The theorem needs `a`, `b` to be
variables: a compound first argument lets the third argument through.

**Proof.**  Write the term as `S` applied to a list of arguments.  As long as no variable is at the head, the list is
`C ++ N ++ ρ`: `C` closed, every entry of `N` open in the sense of `Opn` (a term with head `a` or `b`, or an
`S`-headed term whose arguments are closed terms followed by one or more open terms), and either `N` has at least three entries, or it
has two and both have `a` or `b` at the head (`Inv`).  The start satisfies this with `N = [a, b]` (`inv_start`).  A step keeps this form
(`inv_step`), so no entry of `ρ` is ever an argument of a head step.

**Not covered.**  What happens after a variable has reached the head (there is no head step); steps elsewhere in the
term; arguments `a`, `b` that are not variables; which occurrence of a variable comes to the head when it occurs more than once in the
arguments.
-/

namespace Horizon
open PureSBasics.Open Routing

local infixl:70 " ∙ " => VTerm.app

/-! ## Head reduction -/

/-- One head step. -/
inductive HStep : VTerm → VTerm → Prop
  | S (f g x : VTerm) : HStep (.S ∙ f ∙ g ∙ x) (f ∙ x ∙ (g ∙ x))
  | left {f f' : VTerm} (r : VTerm) (h : HStep f f') : HStep (f ∙ r) (f' ∙ r)

/-- Head reduction. -/
inductive HSteps : VTerm → VTerm → Prop
  | refl (t : VTerm) : HSteps t t
  | step {t t' u : VTerm} (h : HStep t t') (hs : HSteps t' u) : HSteps t u

/-- The variable at the head, if the head is a variable. -/
def hv : VTerm → Option Nat
  | .S => none
  | .var n => some n
  | .app f _ => hv f

/-- `apps t [r₁, …, r_m] = t r₁ ⋯ r_m`. -/
def apps : VTerm → List VTerm → VTerm
  | t, [] => t
  | t, r :: rs => apps (t ∙ r) rs

theorem apps_append : ∀ (t : VTerm) (l m : List VTerm), apps t (l ++ m) = apps (apps t l) m
  | _, [], _ => rfl
  | t, r :: l, m => apps_append (t ∙ r) l m

theorem hv_apps : ∀ (t : VTerm) (l : List VTerm), hv (apps t l) = hv t
  | _, [] => rfl
  | t, r :: l => hv_apps (t ∙ r) l

/-- A head step is a step of `VStep`. -/
theorem HStep.vstep {t u : VTerm} (h : HStep t u) : VStep t u := by
  induction h with
  | S f g x => exact .S f g x
  | left r _ ih => exact .left r ih

/-- No head step from a term with a variable at the head. -/
theorem HStep.hv_none {t u : VTerm} (h : HStep t u) : hv t = none := by
  induction h with
  | S f g x => rfl
  | left r _ ih => exact ih

/-- If `t` has more than two arguments, or a head other than `S`, the only step from `t r⃗` is the one inside `t`. -/
theorem step_under : ∀ (r : List VTerm) {t t' u : VTerm}, (∀ v, HStep t v → v = t') → (∀ p q, t ≠ .S ∙ p ∙ q) →
    (∀ p, t ≠ .S ∙ p) → t ≠ .S → HStep (apps t r) u → u = apps t' r
  | [], _, _, _, h, _, _, _, hs => h _ hs
  | a :: r, t, t', _, h, h2, h1, h0, hs => by
    refine step_under r (t := t ∙ a) (t' := t' ∙ a) ?_ ?_ ?_ ?_ hs
    · intro v hv
      cases hv with
      | S f' g' x' => exact absurd rfl (h2 f' g')
      | left _ hv => rw [h _ hv]
    · intro p q e; injection e with e1 _; exact h1 p e1
    · intro p e; injection e with e1 _; exact h0 e1
    · intro e; cases e

theorem no_step_two {f g v : VTerm} : ¬ HStep (.S ∙ f ∙ g) v := by
  intro h
  cases h with
  | left _ h => cases h with
    | left _ h => cases h

/-- **The head step on argument lists**: `S x y z r⃗ → x z (y z) r⃗`, and there is no other. -/
theorem step_list : ∀ {l : List VTerm} {u : VTerm}, HStep (apps .S l) u →
    ∃ x y z r, l = x :: y :: z :: r ∧ u = apps x (z :: (y ∙ z) :: r)
  | [], u, h => by
    have h' : HStep .S u := h
    cases h'
  | [x], u, h => by
    have h' : HStep (.S ∙ x) u := h
    cases h' with
    | left _ h2 => cases h2
  | [x, y], _, h => absurd h no_step_two
  | x :: y :: z :: r, u, h => by
    refine ⟨x, y, z, r, rfl, ?_⟩
    refine step_under r (t := .S ∙ x ∙ y ∙ z) (t' := x ∙ z ∙ (y ∙ z)) ?_ ?_ ?_ ?_ h
    · intro v hv
      cases hv with
      | S _ _ _ => rfl
      | left _ hv => exact absurd hv no_step_two
    · intro p q e; injection e with e1 _; injection e1 with e2 _; cases e2
    · intro p e; injection e with e1 _; cases e1
    · intro e; cases e

/-! ## Closed and open entries -/

/-- A closed term is `S` applied to closed terms. -/
theorem closed_list : ∀ {t : VTerm}, vc t = true → ∃ C, t = apps .S C ∧ ∀ c ∈ C, vc c = true
  | .S, _ => ⟨[], rfl, by simp⟩
  | .var _, h => by cases h
  | .app f x, h => by
    simp only [vc, Bool.and_eq_true] at h
    obtain ⟨C, rfl, hC⟩ := closed_list h.1
    refine ⟨C ++ [x], by rw [apps_append]; rfl, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hC c hc
    · rw [List.mem_singleton.mp hc]; exact h.2

/-- The head is the variable `a` or `b`. -/
def HV (a b : Nat) (t : VTerm) : Prop := hv t = some a ∨ hv t = some b

/-- An open entry: the head is `a` or `b`, or the head is `S` and the arguments are closed terms followed by at least one
open entry. -/
inductive Opn (a b : Nat) : VTerm → Prop
  | var {t : VTerm} : HV a b t → Opn a b t
  | mix {C : List VTerm} {o : VTerm} {O : List VTerm} : (∀ c ∈ C, vc c = true) → Opn a b o →
      (∀ o' ∈ O, Opn a b o') → Opn a b (apps .S (C ++ o :: O))

theorem HV.app {a b : Nat} {t : VTerm} (h : HV a b t) (u : VTerm) : HV a b (t ∙ u) := h

/-- Open applied to open is open. -/
theorem Opn.app {a b : Nat} {t u : VTerm} (ht : Opn a b t) (hu : Opn a b u) : Opn a b (t ∙ u) := by
  cases ht with
  | var h => exact .var (h.app u)
  | @mix C o O hC ho hO =>
    have e : apps .S (C ++ o :: O) ∙ u = apps .S (C ++ o :: (O ++ [u])) := by
      rw [show C ++ o :: (O ++ [u]) = (C ++ o :: O) ++ [u] by simp, apps_append _ _ [u]]; rfl
    rw [e]
    refine .mix hC ho ?_
    intro o' h
    rcases List.mem_append.mp h with h | h
    · exact hO o' h
    · rw [List.mem_singleton.mp h]; exact hu

/-- Closed applied to open is open. -/
theorem Opn.closed_app {a b : Nat} {t u : VTerm} (ht : vc t = true) (hu : Opn a b u) : Opn a b (t ∙ u) := by
  obtain ⟨C, rfl, hC⟩ := closed_list ht
  have e : apps .S C ∙ u = apps .S (C ++ [u]) := by rw [apps_append]; rfl
  rw [e]
  exact .mix hC hu (by simp)

/-! ## The invariant -/

/-- Either the head is `a` or `b`, or the term is `S (C ++ N ++ ρ)` with `C` closed, `N` open, and `N` has at least three
entries, or exactly two, both with a variable at the head. -/
def Inv (a b : Nat) (ρ : List VTerm) (t : VTerm) : Prop :=
  HV a b t ∨ ∃ C N, t = apps .S (C ++ (N ++ ρ)) ∧ (∀ c ∈ C, vc c = true) ∧ (∀ o ∈ N, Opn a b o) ∧
    (3 ≤ N.length ∨ (N.length = 2 ∧ ∀ o ∈ N, HV a b o))

theorem HV.apps {a b : Nat} {t : VTerm} (h : HV a b t) (l : List VTerm) : HV a b (apps t l) := by
  unfold HV at *
  rw [hv_apps]; exact h

/-- **A head step keeps the invariant.** -/
theorem inv_step {a b : Nat} {ρ : List VTerm} {t u : VTerm} (h : Inv a b ρ t) (hs : HStep t u) : Inv a b ρ u := by
  rcases h with h | ⟨C, N, rfl, hC, hN, hl⟩
  · have := hs.hv_none
    rcases h with h | h <;> rw [this] at h <;> cases h
  · obtain ⟨x, y, z, r, e, rfl⟩ := step_list hs
    match C, hC, e with
    | c1 :: c2 :: c3 :: C, hC, e =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨D, rfl, hD⟩ := closed_list (hC c1 (by simp))
      refine Or.inr ⟨D ++ c3 :: (c2 ∙ c3) :: C, N, ?_, ?_, hN, hl⟩
      · rw [← apps_append]; simp
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | rfl | hc
        · exact hD c hc
        · exact hC _ (by simp)
        · simp only [vc, Bool.and_eq_true]; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · exact hC c (by simp [hc])
    | [c1, c2], hC, e =>
      match N, hN, hl, e with
      | [], _, hl, _ => simp at hl
      | n1 :: N, hN, hl, e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        obtain ⟨D, rfl, hD⟩ := closed_list (hC c1 (by simp))
        have h1 := hN n1 (by simp)
        refine Or.inr ⟨D, n1 :: (c2 ∙ n1) :: N, ?_, hD, ?_, Or.inl ?_⟩
        · rw [← apps_append]; rfl
        · intro o ho
          simp only [List.mem_cons] at ho
          rcases ho with rfl | rfl | ho
          · exact h1
          · exact h1.closed_app (hC c2 (by simp))
          · exact hN o (by simp [ho])
        · simp only [List.length_cons] at hl ⊢; omega
    | [c1], hC, e =>
      match N, hN, hl, e with
      | [], _, hl, _ => simp at hl
      | [_], _, hl, _ => simp at hl
      | n1 :: n2 :: N, hN, hl, e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        obtain ⟨D, rfl, hD⟩ := closed_list (hC c1 (by simp))
        have h1 := hN n1 (by simp)
        have h2 := hN n2 (by simp)
        refine Or.inr ⟨D, n2 :: (n1 ∙ n2) :: N, ?_, hD, ?_, ?_⟩
        · rw [← apps_append]; rfl
        · intro o ho
          simp only [List.mem_cons] at ho
          rcases ho with rfl | rfl | ho
          · exact h2
          · exact h1.app h2
          · exact hN o (by simp [ho])
        · rcases hl with hl | ⟨hl, hv⟩
          · exact Or.inl hl
          · refine Or.inr ⟨hl, ?_⟩
            intro o ho
            simp only [List.mem_cons] at ho
            rcases ho with rfl | rfl | ho
            · exact hv _ (by simp)
            · exact (hv n1 (by simp)).app _
            · exact hv o (by simp [ho])
    | [], hC, e =>
      match N, hN, hl, e with
      | [], _, hl, _ => simp at hl
      | n1 :: N, hN, hl, e =>
        have ex : n1 = x := by simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; exact e.1
        subst ex
        by_cases hv1 : hv n1 = some a ∨ hv n1 = some b
        · exact Or.inl (HV.apps hv1 _)
        · rcases hl with hl | ⟨_, hv⟩
          · match N, hN, hl, e with
            | [], _, hl, _ => simp at hl
            | [_], _, hl, _ => simp at hl
            | n2 :: n3 :: N, hN, hl, e =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
              obtain ⟨_, rfl, rfl, rfl⟩ := e
              cases hN n1 (by simp) with
              | var h => exact absurd h hv1
              | @mix D o O hD ho hO =>
                refine Or.inr ⟨D, o :: (O ++ n3 :: (n2 ∙ n3) :: N), ?_, hD, ?_, Or.inl ?_⟩
                · rw [← apps_append]; simp
                · intro p hp
                  simp only [List.mem_cons, List.mem_append] at hp
                  rcases hp with rfl | hp | rfl | rfl | hp
                  · exact ho
                  · exact hO p hp
                  · exact hN _ (by simp)
                  · exact (hN n2 (by simp)).app (hN n3 (by simp))
                  · exact hN p (by simp [hp])
                · simp only [List.length_cons, List.length_append]; omega
          · exact absurd (hv n1 (by simp)) hv1

theorem inv_steps {a b : Nat} {ρ : List VTerm} {t u : VTerm} (hs : HSteps t u) (h : Inv a b ρ t) : Inv a b ρ u := by
  induction hs with
  | refl => exact h
  | step s _ ih => exact ih (inv_step h s)

theorem inv_start {x : VTerm} (hx : vc x = true) (a b : Nat) (ρ : List VTerm) :
    Inv a b ρ (apps (x ∙ .var a ∙ .var b) ρ) := by
  obtain ⟨C, rfl, hC⟩ := closed_list hx
  have hv2 : ∀ o ∈ [VTerm.var a, VTerm.var b], HV a b o := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine Or.inr ⟨C, [.var a, .var b], ?_, hC, fun o ho => .var (hv2 o ho), Or.inr ⟨rfl, hv2⟩⟩
  rw [apps_append]; rfl

/-! ## The theorem -/

/-- **The two-argument horizon.**  Let `x` be closed, `a`, `b` variables and `ρ` any list of terms.  If a variable comes to the
head in the head reduction of `x a b ρ`, it is `a` or `b`. -/
theorem horizon {x : VTerm} (hx : vc x = true) (a b : Nat) (ρ : List VTerm) {t : VTerm} {n : Nat}
    (h : HSteps (apps (x ∙ .var a ∙ .var b) ρ) t) (hn : hv t = some n) : n = a ∨ n = b := by
  rcases inv_steps h (inv_start hx a b ρ) with h | ⟨C, N, rfl, _⟩
  · rcases h with h | h <;> rw [hn] at h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Option.some.inj h)
  · rw [hv_apps] at hn; cases hn

/-- In particular a variable different from the first two arguments, such as a later argument, does not come to the head. -/
theorem horizon_ne {x : VTerm} (hx : vc x = true) {a b c : Nat} (ha : c ≠ a) (hb : c ≠ b) (ρ : List VTerm) {t : VTerm}
    (h : HSteps (apps (x ∙ .var a ∙ .var b) ρ) t) : hv t ≠ some c := fun hc =>
  (horizon hx a b ρ h hc).elim ha hb

theorem HStep.apps {t u : VTerm} (h : HStep t u) : ∀ l, HStep (apps t l) (apps u l)
  | [] => h
  | r :: l => HStep.apps (.left r h) l

/-- `S` with three arguments or more has a head step. -/
theorem step_of_three : ∀ {l : List VTerm}, 3 ≤ l.length → ∃ u, HStep (Horizon.apps .S l) u
  | x :: y :: z :: r, _ => ⟨_, HStep.apps (.S x y z) r⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h

/-- **No early stop.**  If at least one argument follows `a` and `b`, every term that the head reduction of `x a b r ρ`
reaches has `a` or `b` at the head, or a further head step. -/
theorem horizon_total {x : VTerm} (hx : vc x = true) (a b : Nat) (r : VTerm) (ρ : List VTerm) {t : VTerm}
    (h : HSteps (apps (x ∙ .var a ∙ .var b) (r :: ρ)) t) : (hv t = some a ∨ hv t = some b) ∨ ∃ u, HStep t u := by
  rcases inv_steps h (inv_start hx a b (r :: ρ)) with h | ⟨C, N, rfl, _, _, hl⟩
  · exact .inl h
  · refine .inr (step_of_three ?_)
    simp only [List.length_append, List.length_cons]
    omega

/-- The first argument occurs: `S a b c → a c (b c)`. -/
theorem first_occurs (a b c : Nat) :
    ∃ t, HSteps (apps (.S ∙ .var a ∙ .var b) [.var c]) t ∧ hv t = some a :=
  ⟨_, .step (.S _ _ _) (.refl _), rfl⟩

/-- The second argument occurs: `S (S S) (S S) a b ↠ b (⋯) (⋯)`, in five steps. -/
theorem second_occurs (a b : Nat) :
    ∃ t, HSteps (apps (.S ∙ (.S ∙ .S) ∙ (.S ∙ .S) ∙ .var a ∙ .var b) []) t ∧ hv t = some b :=
  ⟨_, .step (.left _ (.S _ _ _)) (.step (.left _ (.S _ _ _)) (.step (.S _ _ _) (.step (.left _ (.S _ _ _))
    (.step (.S _ _ _) (.refl _))))), rfl⟩

/-- The two leading variables are needed: `S (S S a) b c →³ c ⋯`: with the compound first argument `S S a` the
third argument of the closed `S` comes to the head.  (The theorem does not show the horizon failing for an open
term in front.) -/
theorem third_after_open (a b c : Nat) :
    ∃ t, HSteps (.S ∙ (.S ∙ .S ∙ .var a) ∙ .var b ∙ .var c) t ∧ hv t = some c :=
  ⟨_, .step (.S _ _ _) (.step (.left _ (.S _ _ _)) (.step (.S _ _ _) (.refl _))), rfl⟩

end Horizon
