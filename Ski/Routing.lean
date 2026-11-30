import Ski.PureSBasics

/-!
# Routing in pure S: Theorem ORD, SHAPE, Invariant W and NOB

Item 2 of the universality plan (`notes/UNIV-P-JUNK.md`, `notes/UNIV-P-JUNKB-W.md`, with the
Wizard sections at their ends).  Terms are `PureSBasics.Open.VTerm` (pure S with variables) and
a step is `VStep`, the S-rule at any position.  The starting term is `vapps t ys = t y₁ ⋯ y_n`
with `t` closed (`vc t = true`).

Every statement here is a *node-local invariant*: a predicate `P f a` on the application nodes
`f a` of a term, which holds at every node (`Nodes P`) of every reduct.  A node `f a` with `f`
spine `h u₁ ⋯ u_k` is the prefix `h u₁ ⋯ u_k a` of some spine, so "for every subterm `f a`"
covers every pair (earlier element, later item) of every spine of every subterm.

**1. Theorem ORD** (`ord`).  If `ys` is sorted (`List.Pairwise (· ≤ ·)`), every node `f a` of
every reduct has `μ f ≤ μ a`, where `μ` is the largest variable (`Dom f a`: every variable of `f`
is `≤` some variable of `a`).  Since `μ f` is the maximum over the head and the items of `f`,
this is the spine form "μ is non-decreasing along every spine".  Corollaries:
`no_order_break` (no spine has an item `p` before an item `q` with `μ p > μ q`, i.e. every
variable of `q` is below some variable of `p`), `no_C` (no subterm `P z y` with `y < z`),
`no_junk_C` (no subterm `x z y w⃗`), `no_T` (no subterm `y x` with `x < y`).

**2. SHAPE / CP** (`shape`, `shape_item`).  For *any* variable sequence `ys`: at every node
`f a`, if `a` is closed then `f` is closed.  So a variable-headed spine has no closed item,
and the closed items of an S-headed spine form a prefix.

**3. Theorem W** (`theorem_W`).  For any `ys`: at every node `f a` with `a` not a variable,
every variable of every item of `f` occurs in `a`.  Proved directly on `VTerm`s, without the
wildcard-prefix abstraction, by the inductive node invariant `Good` (clauses `cp`, `w`, `q`, `e`,
`nb` = CP, W, Q*, E, NOB, with `Hungry` = the set H of the note).  `Hungry` and the clauses
`q`, `e` are stated on the real term: the "#-list" of an S-headed spine is its list of
non-closed items, so "first argument" means "first non-closed item after a closed `g`".

**4. NOB** (`nob`, `no_B`).  For any `ys`: no node `v a` with `v` a variable, `a` not a variable,
and `v` not in `a`.  In particular no subterm `x (y z)` with `x ≠ y`, `x ≠ z`.
-/

namespace Routing
open PureSBasics.Open

local infixl:70 " ∙ " => VTerm.app

/-! ## Basic functions -/

/-- `vc t = true` iff no variable occurs in `t`. -/
def vc : VTerm → Bool
  | .S => true
  | .var _ => false
  | .app f a => vc f && vc a

/-- `isV t = true` iff `t` is a variable. -/
def isV : VTerm → Bool
  | .var _ => true
  | _ => false

/-- Occurrences of `n` in the items of the spine of a term (the head is not counted). -/
def iocc (n : Nat) : VTerm → Nat
  | .app f a => iocc n f + occ n a
  | _ => 0

/-- `Item p f`: `p` is an item (an argument) of the spine of `f`. -/
inductive Item : VTerm → VTerm → Prop
  | last (f a : VTerm) : Item a (f ∙ a)
  | left {p f : VTerm} (a : VTerm) : Item p f → Item p (f ∙ a)

/-- `Sub s u`: `s` is a subterm of `u`. -/
inductive Sub : VTerm → VTerm → Prop
  | refl (t : VTerm) : Sub t t
  | left {s f : VTerm} (a : VTerm) : Sub s f → Sub s (f ∙ a)
  | right (f : VTerm) {s a : VTerm} : Sub s a → Sub s (f ∙ a)

/-- `P f a` holds at every application node `f a` of the term. -/
def Nodes (P : VTerm → VTerm → Prop) : VTerm → Prop
  | .app f a => P f a ∧ Nodes P f ∧ Nodes P a
  | _ => True

theorem Nodes.app {P : VTerm → VTerm → Prop} {f a : VTerm} (h : Nodes P (f ∙ a)) :
    P f a ∧ Nodes P f ∧ Nodes P a := h

theorem Nodes.mk {P : VTerm → VTerm → Prop} {f a : VTerm} (h₁ : P f a) (h₂ : Nodes P f)
    (h₃ : Nodes P a) : Nodes P (f ∙ a) := show P f a ∧ Nodes P f ∧ Nodes P a from ⟨h₁, h₂, h₃⟩

theorem Sub.trans {a b c : VTerm} (h₁ : Sub a b) (h₂ : Sub b c) : Sub a c := by
  induction h₂ with
  | refl => exact h₁
  | left x _ ih => exact .left x (ih h₁)
  | right f _ ih => exact .right f (ih h₁)

theorem nodes_sub {P : VTerm → VTerm → Prop} {s u : VTerm} (hs : Sub s u) :
    Nodes P u → Nodes P s := by
  induction hs with
  | refl => exact id
  | left _ _ ih => exact fun h => ih h.app.2.1
  | right _ _ ih => exact fun h => ih h.app.2.2

theorem node_of_sub {P : VTerm → VTerm → Prop} {f a u : VTerm} (h : Nodes P u)
    (hs : Sub (f ∙ a) u) : P f a := (nodes_sub hs h).app.1

theorem sub_vapps : ∀ (M : VTerm) (ws : List Nat), Sub M (vapps M ws)
  | M, [] => .refl M
  | M, w :: ws => Sub.trans (.left (.var w) (.refl M)) (sub_vapps (M ∙ .var w) ws)

/-! ## Facts about `vc`, `isV`, `iocc` and steps -/

theorem vc_app {f a : VTerm} : vc (f ∙ a) = true ↔ vc f = true ∧ vc a = true := by
  simp [vc]

theorem vc_app_false_r {f a : VTerm} (h : vc a = false) : vc (f ∙ a) = false := by
  simp [vc, h]

theorem occ_var_self (v : Nat) : occ v (.var v) = 1 := by simp [occ]

theorem pos_add {a b : Nat} : 0 < a + b ↔ 0 < a ∨ 0 < b :=
  ⟨fun h => (Nat.eq_zero_or_pos a).elim (fun h0 => .inr (by omega)) .inl,
   fun h => h.elim (fun h => by omega) (fun h => by omega)⟩

theorem vc_occ {t : VTerm} (h : vc t = true) (n : Nat) : occ n t = 0 := by
  induction t with
  | S => rfl
  | var m => simp [vc] at h
  | app f a ihf iha =>
    obtain ⟨hf, ha⟩ := vc_app.1 h
    show occ n f + occ n a = 0
    rw [ihf hf, iha ha]

theorem iocc_le (n : Nat) : ∀ t : VTerm, iocc n t ≤ occ n t
  | .S => Nat.le_refl _
  | .var _ => Nat.zero_le _
  | .app f a => by
    have := iocc_le n f
    show iocc n f + occ n a ≤ occ n f + occ n a
    omega

theorem iocc_var {t : VTerm} (h : isV t = true) (n : Nat) : iocc n t = 0 := by
  cases t <;> simp_all [isV, iocc]

theorem item_occ {p f : VTerm} (h : Item p f) (n : Nat) : occ n p ≤ iocc n f := by
  induction h with
  | last f a => show occ n a ≤ iocc n f + occ n a; omega
  | left a _ ih => show _ ≤ iocc _ _ + occ n a; omega

theorem item_vc {p f : VTerm} (h : Item p f) (hf : vc f = true) : vc p = true := by
  induction h with
  | last f a => exact (vc_app.1 hf).2
  | left a _ ih => exact ih (vc_app.1 hf).1

theorem vstep_pos {t u : VTerm} (s : VStep t u) (n : Nat) : 0 < occ n t ↔ 0 < occ n u :=
  ⟨fun h => Nat.lt_of_lt_of_le h (vstep_occ s n),
   fun h => Nat.pos_of_ne_zero fun h0 => by have := vstep_occ_zero s h0; omega⟩

theorem vstep_vc {t u : VTerm} (s : VStep t u) : vc t = vc u := by
  induction s with
  | S f g x =>
    show (((true && vc f) && vc g) && vc x) = ((vc f && vc x) && (vc g && vc x))
    cases vc f <;> cases vc g <;> cases vc x <;> rfl
  | left x _ ih => show (vc _ && vc x) = (vc _ && vc x); rw [ih]
  | right f _ ih => show (vc f && vc _) = (vc f && vc _); rw [ih]

theorem vstep_isV {t u : VTerm} (s : VStep t u) : isV t = false ∧ isV u = false := by
  cases s <;> exact ⟨rfl, rfl⟩

/-! ## Part 1. Theorem ORD -/

/-- `μ f ≤ μ a`: every variable of `f` is at most some variable of `a`. -/
def Dom (f a : VTerm) : Prop := ∀ n, 0 < occ n f → ∃ m, 0 < occ m a ∧ n ≤ m

theorem dom_root {a b c : VTerm} (h : Nodes Dom (.S ∙ a ∙ b ∙ c)) :
    Nodes Dom (a ∙ c ∙ (b ∙ c)) := by
  obtain ⟨D, hSab, hc⟩ := h.app
  have hb := hSab.app.2.2
  have ha := hSab.app.2.1.app.2.2
  have Da : Dom a c := fun n hn => D n (by show 0 < occ n .S + occ n a + occ n b; omega)
  have Db : Dom b c := fun n hn => D n (by show 0 < occ n .S + occ n a + occ n b; omega)
  have Dac : Dom (a ∙ c) (b ∙ c) := by
    intro n hn
    change 0 < occ n a + occ n c at hn
    rcases Nat.eq_zero_or_pos (occ n c) with h0 | h0
    · obtain ⟨m, hm, hle⟩ := Da n (by omega)
      exact ⟨m, by show 0 < occ m b + occ m c; omega, hle⟩
    · exact ⟨n, by show 0 < occ n b + occ n c; omega, Nat.le_refl n⟩
  exact .mk Dac (.mk Da ha hc) (.mk Db hb hc)

theorem dom_step {u u' : VTerm} (s : VStep u u') : Nodes Dom u → Nodes Dom u' := by
  induction s with
  | S a b c => exact dom_root
  | left x s ih =>
    intro h
    obtain ⟨D, hf, hx⟩ := h.app
    exact .mk (fun n hn => D n ((vstep_pos s n).2 hn)) (ih hf) hx
  | right f s ih =>
    intro h
    obtain ⟨D, hf, hx⟩ := h.app
    refine .mk (fun n hn => ?_) hf (ih hx)
    obtain ⟨m, hm, hle⟩ := D n hn
    exact ⟨m, (vstep_pos s m).1 hm, hle⟩

theorem dom_steps {u u' : VTerm} (s : VSteps u u') : Nodes Dom u → Nodes Dom u' := by
  induction s with
  | refl => exact id
  | step s _ ih => exact fun h => ih (dom_step s h)

theorem dom_closed {t : VTerm} (ht : vc t = true) : Nodes Dom t := by
  induction t with
  | S => trivial
  | var _ => trivial
  | app f a ihf iha =>
    obtain ⟨hf, ha⟩ := vc_app.1 ht
    exact .mk (fun n hn => by rw [vc_occ hf n] at hn; exact absurd hn (Nat.lt_irrefl 0))
      (ihf hf) (iha ha)

theorem dom_vapps : ∀ (M : VTerm) (xs : List Nat), xs.Pairwise (· ≤ ·) → Nodes Dom M →
    (∀ n, 0 < occ n M → ∀ y ∈ xs, n ≤ y) → Nodes Dom (vapps M xs)
  | _, [], _, h, _ => h
  | M, x :: xs, hp, h, hM => by
    obtain ⟨hx, hp'⟩ := List.pairwise_cons.1 hp
    refine dom_vapps (M ∙ .var x) xs hp' (.mk ?_ h trivial) ?_
    · intro n hn
      exact ⟨x, by simp [occ], hM n hn x (List.mem_cons_self ..)⟩
    · intro n hn y hy
      change 0 < occ n M + (if x = n then 1 else 0) at hn
      by_cases e : x = n
      · subst e; exact hx y hy
      · rw [if_neg e] at hn
        exact hM n (by omega) y (List.mem_cons_of_mem _ hy)

/-- **Theorem ORD** (local form).  For closed `t` and a sorted list of variables `xs`, every
    node `f a` of every reduct of `t x⃗` has `μ f ≤ μ a`: every variable of `f` (head and items)
    is at most some variable of `a`. -/
theorem ord {t u : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (ht : vc t = true)
    (h : VSteps (vapps t xs) u) {f a : VTerm} (hs : Sub (f ∙ a) u) :
    ∀ n, 0 < occ n f → ∃ m, 0 < occ m a ∧ n ≤ m :=
  node_of_sub (dom_steps h (dom_vapps t xs hxs (dom_closed ht)
    (fun n hn => by rw [vc_occ ht n] at hn; exact absurd hn (Nat.lt_irrefl 0)))) hs

/-- **No order break** (ORD along a spine).  No reduct of `t x⃗` (closed `t`, sorted `x⃗`) has a
    subterm whose spine has an item `p` before an item `q` such that some variable `n` of `p`
    lies above every variable of `q` (`q` closed included; this is `μ p > μ q`).  The prefix of the
    spine that ends at `q` is a subterm `f q` with `Item p f`. -/
theorem no_order_break {t u : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·))
    (ht : vc t = true) (h : VSteps (vapps t xs) u) {f p q : VTerm} (hs : Sub (f ∙ q) u)
    (hp : Item p f) {n : Nat} (hn : 0 < occ n p) (hq : ∀ m, 0 < occ m q → m < n) : False := by
  obtain ⟨m, hm, hle⟩ := ord hxs ht h hs n
    (Nat.lt_of_lt_of_le hn (Nat.le_trans (item_occ hp n) (iocc_le n f)))
  exact absurd (hq m hm) (Nat.not_lt.2 hle)

/-- **No junk-C** (core).  For closed `t`, sorted `x⃗` and `y < z`, no reduct of `t x⃗`
    contains a subterm `P z y`, for any `P`. -/
theorem no_C {t u P : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (ht : vc t = true)
    (h : VSteps (vapps t xs) u) {y z : Nat} (hyz : y < z) : ¬ Sub (P ∙ .var z ∙ .var y) u :=
  fun hs => no_order_break hxs ht h hs (.last P (.var z)) (n := z) (by simp [occ])
    (fun m hm => by
      change 0 < (if y = m then 1 else 0) at hm
      by_cases e : y = m
      · subst e; exact hyz
      · rw [if_neg e] at hm; exact absurd hm (Nat.lt_irrefl 0))

/-- **No junk-C** (D1/D2 target).  No reduct of `t x⃗` contains `x z y w⃗` as a subterm. -/
theorem no_junk_C {t u : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (ht : vc t = true)
    (h : VSteps (vapps t xs) u) {x y z : Nat} (hyz : y < z) (ws : List Nat) :
    ¬ Sub (vapps (.var x ∙ .var z ∙ .var y) ws) u :=
  fun hs => no_C hxs ht h hyz (Sub.trans (sub_vapps _ ws) hs)

/-- **No junk-T.**  For closed `t`, sorted `x⃗` and `x < y`, no reduct of `t x⃗` contains a
    subterm `y x`; more generally the head variable `y` is never applied to an item all of whose
    variables are below `y`. -/
theorem no_T {t u q : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (ht : vc t = true)
    (h : VSteps (vapps t xs) u) {y : Nat} (hq : ∀ m, 0 < occ m q → m < y) :
    ¬ Sub (.var y ∙ q) u := fun hs => by
  obtain ⟨m, hm, hle⟩ := ord hxs ht h hs y (by simp [occ])
  exact absurd (hq m hm) (Nat.not_lt.2 hle)

theorem no_T_var {t u : VTerm} {xs : List Nat} (hxs : xs.Pairwise (· ≤ ·)) (ht : vc t = true)
    (h : VSteps (vapps t xs) u) {x y : Nat} (hxy : x < y) : ¬ Sub (.var y ∙ .var x) u :=
  no_T hxs ht h fun m hm => by
    change 0 < (if x = m then 1 else 0) at hm
    by_cases e : x = m
    · subst e; exact hxy
    · rw [if_neg e] at hm; exact absurd hm (Nat.lt_irrefl 0)

/-! ## Part 2. The invariant `Good`: CP, W, Q*, E, NOB -/

/-- The hungry terms (the set H of `UNIV-P-JUNKB-W.md`), on real terms: a closed `f` applied to
    one non-closed non-variable argument, or a closed `g` applied to two non-closed arguments
    one of which is hungry. -/
inductive Hungry : VTerm → Prop
  | one {f a : VTerm} : vc f = true → vc a = false → isV a = false → Hungry (f ∙ a)
  | two_l {g c₁ c₂ : VTerm} : vc g = true → vc c₁ = false → vc c₂ = false →
      Hungry c₁ → Hungry (g ∙ c₁ ∙ c₂)
  | two_r {g c₁ c₂ : VTerm} : vc g = true → vc c₁ = false → vc c₂ = false →
      Hungry c₂ → Hungry (g ∙ c₁ ∙ c₂)

theorem Hungry.two {g c₁ c₂ : VTerm} (hg : vc g = true) (h₁ : vc c₁ = false)
    (h₂ : vc c₂ = false) (hor : Hungry c₁ ∨ Hungry c₂) : Hungry (g ∙ c₁ ∙ c₂) :=
  hor.elim (.two_l hg h₁ h₂) (.two_r hg h₁ h₂)

/-- Inversion of `Hungry` at an application. -/
theorem Hungry.inv_app {f a : VTerm} (h : Hungry (f ∙ a)) :
    (vc f = true ∧ vc a = false ∧ isV a = false) ∨
    (∃ g c₁, f = g ∙ c₁ ∧ vc g = true ∧ vc c₁ = false ∧ vc a = false ∧ (Hungry c₁ ∨ Hungry a)) := by
  cases h with
  | one h1 h2 h3 => exact .inl ⟨h1, h2, h3⟩
  | two_l hg h1 h2 h => exact .inr ⟨_, _, rfl, hg, h1, h2, .inl h⟩
  | two_r hg h1 h2 h => exact .inr ⟨_, _, rfl, hg, h1, h2, .inr h⟩

theorem Hungry.isV {x : VTerm} (h : Hungry x) : Routing.isV x = false := by
  cases h <;> rfl

theorem not_hungry_of_isV {x : VTerm} (h : isV x = true) : ¬ Hungry x := fun hx => by
  rw [hx.isV] at h; cases h

/-- MONO, rule (II) core: a non-closed, non-hungry `b` applied to a non-hungry `c` is not hungry. -/
theorem not_hungry_app {b c : VTerm} (hb : vc b = false) (nb : ¬ Hungry b) (nc : ¬ Hungry c) :
    ¬ Hungry (b ∙ c) := fun h => by
  rcases h.inv_app with ⟨h1, _, _⟩ | ⟨g, c₁, rfl, hg, hc₁, _, hor⟩
  · rw [hb] at h1; cases h1
  · rcases hor with h' | h'
    · exact nb (.one hg hc₁ h'.isV)
    · exact nc h'

/-- The node invariant at a node `f a`.
    * `cp` (CP, SHAPE): if `a` is closed then `f` is closed.
    * `w` (W): if `a` is not a variable, every variable of every item of `f` occurs in `a`.
    * `q` (Q*): if `f = g a₁` with `g` closed and `a₁` a non-closed non-variable, `a` is not a
      variable.
    * `e` (E): if `f = g a₁ a₂` with `g` closed, `a₁` non-closed and `a` a variable, then
      neither `a₁` nor `a₂` is hungry.
    * `nb` (NOB): if `f` is a variable `v` and `a` is not a variable, `v` occurs in `a`. -/
structure Good (f a : VTerm) : Prop where
  cp : vc a = true → vc f = true
  w : isV a = false → ∀ n, 0 < iocc n f → 0 < occ n a
  q : ∀ g a₁, f = g ∙ a₁ → vc g = true → vc a₁ = false → isV a₁ = false → isV a = false
  e : ∀ g a₁ a₂, f = g ∙ a₁ ∙ a₂ → vc g = true → vc a₁ = false → isV a = true →
    ¬ Hungry a₁ ∧ ¬ Hungry a₂
  nb : ∀ v, f = .var v → isV a = false → 0 < occ v a

/-! ### MONO: a step never makes a term hungry (under CP) -/

theorem mono {x x' : VTerm} (s : VStep x x') : Nodes Good x →
    (Hungry x' → Hungry x) ∧
    (∀ g' a', x' = g' ∙ a' → vc g' = true → vc a' = false →
      ∃ g a, x = g ∙ a ∧ vc g = true ∧ vc a = false ∧ isV a = isV a' ∧ (Hungry a' → Hungry a)) := by
  induction s with
  | S p q r =>
    intro hx
    have Gr := hx.app.1
    have hcp : vc r = true → vc q = true := fun h => (vc_app.1 (Gr.cp h)).2
    refine ⟨fun h => ?_, fun g' a' he hg' ha' => ?_⟩
    · rcases h.inv_app with ⟨h1, h2, _⟩ | ⟨g, c₁, hf, hg, hc₁, hc₂, hor⟩
      · rw [vc_app.2 ⟨hcp (vc_app.1 h1).2, (vc_app.1 h1).2⟩] at h2; cases h2
      · cases hf
        cases hq : vc q
        · refine .two (by simp [vc, hg]) hq hc₁ ?_
          rcases hor with h | h
          · exact .inr h
          · rcases h.inv_app with ⟨h1, _, _⟩ | ⟨g₂, c', rfl, hg₂, hc', _, hor'⟩
            · rw [hq] at h1; cases h1
            · rcases hor' with h' | h'
              · exact .inl (.one hg₂ hc' h'.isV)
              · exact .inr h'
        · refine .one (by simp [vc, hg, hq]) hc₁ ?_
          rcases hor with h | h
          · exact h.isV
          · rcases h.inv_app with ⟨_, _, h3⟩ | ⟨_, c', rfl, _, hc', _, _⟩
            · exact h3
            · rw [(vc_app.1 hq).2] at hc'; cases hc'
    · injection he with h1 h2
      subst h1 h2
      rw [vc_app.2 ⟨hcp (vc_app.1 hg').2, (vc_app.1 hg').2⟩] at ha'; cases ha'
  | @left f f' a s ih =>
    intro hx
    have IH := ih hx.app.2.1
    refine ⟨fun h => ?_, fun g' a' he hg' ha' => ?_⟩
    · rcases h.inv_app with ⟨h1, h2, h3⟩ | ⟨g, c₁, rfl, hg, hc₁, hc₂, hor⟩
      · exact .one (by rw [vstep_vc s]; exact h1) h2 h3
      · obtain ⟨g₀, c₀, rfl, hg₀, hc₀, _, hH⟩ := IH.2 _ _ rfl hg hc₁
        exact .two hg₀ hc₀ hc₂ (hor.imp_left hH)
    · injection he with h1 h2
      subst h1 h2
      exact ⟨f, a, rfl, by rw [vstep_vc s]; exact hg', ha', rfl, id⟩
  | @right f a a' s ih =>
    intro hx
    have IH := ih hx.app.2.2
    refine ⟨fun h => ?_, fun g' b' he hg' hb' => ?_⟩
    · rcases h.inv_app with ⟨h1, h2, _⟩ | ⟨g, c₁, rfl, hg, hc₁, hc₂, hor⟩
      · exact .one h1 (by rw [vstep_vc s]; exact h2) (vstep_isV s).1
      · exact .two hg hc₁ (by rw [vstep_vc s]; exact hc₂) (hor.imp_right IH.1)
    · injection he with h1 h2
      subst h1 h2
      exact ⟨f, a, rfl, hg', by rw [vstep_vc s]; exact hb',
        by rw [(vstep_isV s).1, (vstep_isV s).2], IH.1⟩

/-! ### Transfer of `Good` along compatible replacements -/

/-- `a'` replaces `a` compatibly: same variables, closedness and variable-ness, and not newly
    hungry. -/
structure Desc (a a' : VTerm) : Prop where
  hocc : ∀ n, 0 < occ n a ↔ 0 < occ n a'
  hvc : vc a = vc a'
  hisV : isV a = isV a'
  hun : ¬ Hungry a → ¬ Hungry a'

theorem Desc.refl (a : VTerm) : Desc a a := ⟨fun _ => Iff.rfl, rfl, rfl, id⟩

theorem Desc.of_step {x x' : VTerm} (s : VStep x x') (hx : Nodes Good x) : Desc x x' :=
  ⟨vstep_pos s, vstep_vc s, by rw [(vstep_isV s).1, (vstep_isV s).2],
   fun hn h => hn ((mono s hx).1 h)⟩

/-- `F'` replaces the left part `F` of a node compatibly: every pattern that the clauses of
    `Good` read off `F'` is read off `F` as well. -/
structure Rel (F F' : VTerm) : Prop where
  hocc : ∀ n, 0 < occ n F ↔ 0 < occ n F'
  hvc : vc F = vc F'
  hiocc : ∀ n, 0 < iocc n F' → 0 < iocc n F
  hq : ∀ g' a', F' = g' ∙ a' → vc g' = true → vc a' = false →
    ∃ g a, F = g ∙ a ∧ vc g = true ∧ Desc a a'
  he : ∀ g' a₁' a₂', F' = g' ∙ a₁' ∙ a₂' → vc g' = true → vc a₁' = false →
    ∃ g a₁ a₂, F = g ∙ a₁ ∙ a₂ ∧ vc g = true ∧ Desc a₁ a₁' ∧ Desc a₂ a₂'
  hnb : ∀ v, F' = .var v → F = .var v

theorem Rel.refl (F : VTerm) : Rel F F :=
  ⟨fun _ => Iff.rfl, rfl, fun _ => id,
   fun g a he hg _ => ⟨g, a, he, hg, .refl a⟩,
   fun g a₁ a₂ he hg _ => ⟨g, a₁, a₂, he, hg, .refl a₁, .refl a₂⟩,
   fun _ => id⟩

theorem Rel.app {F F' x x' : VTerm} (R : Rel F F') (D : Desc x x') : Rel (F ∙ x) (F' ∙ x') where
  hocc n := by
    show 0 < occ n F + occ n x ↔ 0 < occ n F' + occ n x'
    constructor
    · intro h
      rcases pos_add.1 h with h | h
      · exact pos_add.2 (.inl ((R.hocc n).1 h))
      · exact pos_add.2 (.inr ((D.hocc n).1 h))
    · intro h
      rcases pos_add.1 h with h | h
      · exact pos_add.2 (.inl ((R.hocc n).2 h))
      · exact pos_add.2 (.inr ((D.hocc n).2 h))
  hvc := by show (vc F && vc x) = (vc F' && vc x'); rw [R.hvc, D.hvc]
  hiocc n h := by
    change 0 < iocc n F' + occ n x' at h
    have h1 := R.hiocc n
    have h2 := (D.hocc n).2
    show 0 < iocc n F + occ n x
    rcases Nat.eq_zero_or_pos (iocc n F') with h0 | h0
    · have := h2 (by omega); omega
    · have := h1 h0; omega
  hq g' a' he hg' _ := by
    injection he with h1 h2
    subst h1 h2
    exact ⟨F, x, rfl, by rw [R.hvc]; exact hg', D⟩
  he g' a₁' a₂' he hg' ha₁' := by
    injection he with h1 h2
    subst h2
    obtain ⟨g, a₁, hF, hg, D₁⟩ := R.hq g' a₁' h1 hg' ha₁'
    exact ⟨g, a₁, x, by rw [hF], hg, D₁, D⟩
  hnb _ he := by cases he

theorem Good.transfer {F F' a a' : VTerm} (G : Good F a) (R : Rel F F') (D : Desc a a') :
    Good F' a' where
  cp h := by rw [← R.hvc]; exact G.cp (by rw [D.hvc]; exact h)
  w hv n hn := (D.hocc n).1 (G.w (by rw [D.hisV]; exact hv) n (R.hiocc n hn))
  q g' a₁' he hg' ha₁' hv₁' := by
    obtain ⟨g, a₁, hF, hg, D₁⟩ := R.hq g' a₁' he hg' ha₁'
    rw [← D.hisV]
    exact G.q g a₁ hF hg (by rw [D₁.hvc]; exact ha₁') (by rw [D₁.hisV]; exact hv₁')
  e g' a₁' a₂' he hg' ha₁' hv := by
    obtain ⟨g, a₁, a₂, hF, hg, D₁, D₂⟩ := R.he g' a₁' a₂' he hg' ha₁'
    obtain ⟨n₁, n₂⟩ := G.e g a₁ a₂ hF hg (by rw [D₁.hvc]; exact ha₁') (by rw [D.hisV]; exact hv)
    exact ⟨D₁.hun n₁, D₂.hun n₂⟩
  nb v he hv := (D.hocc v).1 (G.nb v (R.hnb v he) (by rw [D.hisV]; exact hv))

/-! ### Spine contexts -/

/-- `mkl h [r₁, …, r_k] = h r₁ ⋯ r_k` (terms). -/
def mkl (h : VTerm) : List VTerm → VTerm
  | [] => h
  | r :: rs => mkl (h ∙ r) rs

theorem nodes_mkl_base {P : VTerm → VTerm → Prop} :
    ∀ {Y : VTerm} (rs : List VTerm), Nodes P (mkl Y rs) → Nodes P Y
  | _, [], h => h
  | _, _ :: rs, h => (nodes_mkl_base rs h).app.2.1

theorem nodes_mkl_rel : ∀ {Y Y' : VTerm} (rs : List VTerm), Rel Y Y' → Nodes Good Y' →
    Nodes Good (mkl Y rs) → Nodes Good (mkl Y' rs)
  | _, _, [], _, h', _ => h'
  | Y, Y', r :: rs, R, h', h => by
    have hYr := nodes_mkl_base (Y := Y ∙ r) rs h
    exact nodes_mkl_rel (Y := Y ∙ r) (Y' := Y' ∙ r) rs (R.app (.refl r))
      (.mk (hYr.app.1.transfer R (.refl r)) h' hYr.app.2.2) h

/-! ### The root step `S a b c → a c (b c)` inside a spine context -/

section Root
variable {a b c : VTerm}

theorem iocc_Sab (n : Nat) : iocc n (.S ∙ a ∙ b) = occ n a + occ n b := by
  show iocc n .S + occ n a + occ n b = _
  simp [iocc]

theorem vc_root : vc (a ∙ c ∙ (b ∙ c)) = vc (.S ∙ a ∙ b ∙ c) := by
  show ((vc a && vc c) && (vc b && vc c)) = (((true && vc a) && vc b) && vc c)
  cases vc a <;> cases vc b <;> cases vc c <;> rfl

theorem occ_root (n : Nat) : 0 < occ n (.S ∙ a ∙ b ∙ c) ↔ 0 < occ n (a ∙ c ∙ (b ∙ c)) := by
  show 0 < occ n .S + occ n a + occ n b + occ n c ↔ 0 < occ n a + occ n c + (occ n b + occ n c)
  have h0 : occ n .S = 0 := rfl
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem iocc_root (n : Nat) (h : 0 < iocc n (a ∙ c ∙ (b ∙ c))) : 0 < iocc n (.S ∙ a ∙ b ∙ c) := by
  change 0 < iocc n a + occ n c + (occ n b + occ n c) at h
  show 0 < iocc n (.S ∙ a ∙ b) + occ n c
  rw [iocc_Sab]
  have := iocc_le n a
  omega

theorem root0 (h : Nodes Good (.S ∙ a ∙ b ∙ c)) : Nodes Good (a ∙ c ∙ (b ∙ c)) := by
  obtain ⟨Gc, hSab, hc⟩ := h.app
  obtain ⟨Gb, hSa, hb⟩ := hSab.app
  have ha := hSa.app.2.2
  have Gac : Good a c :=
    { cp := fun h => (vc_app.1 (vc_app.1 (Gc.cp h)).1).2
      w := fun hv n hn => Gc.w hv n (by rw [iocc_Sab]; have := iocc_le n a; omega)
      q := fun g a₁ he hg ha₁ hv₁ => by
        subst he
        cases hcv : isV c
        · rfl
        · exact absurd (Hungry.one hg ha₁ hv₁)
            (Gc.e .S (g ∙ a₁) b rfl rfl (vc_app_false_r ha₁) hcv).1
      e := fun g a₁ a₂ he hg ha₁ hcv => by
        subst he
        have hnot := (Gc.e .S _ b rfl rfl (by simp [vc, ha₁]) hcv).1
        have ha₂ : vc a₂ = false := by
          cases h2 : vc a₂
          · rfl
          · have := (vc_app.1 (ha.app.1.cp h2)).2
            rw [ha₁] at this; cases this
        exact ⟨fun h => hnot (.two hg ha₁ ha₂ (.inl h)), fun h => hnot (.two hg ha₁ ha₂ (.inr h))⟩
      nb := fun v he hv => by
        subst he
        exact Gc.w hv v (by rw [iocc_Sab]; have := occ_var_self v; omega) }
  have Gbc : Good b c :=
    { cp := fun h => (vc_app.1 (Gc.cp h)).2
      w := fun hv n hn => Gc.w hv n (by rw [iocc_Sab]; have := iocc_le n b; omega)
      q := fun g a₁ he hg ha₁ hv₁ => by
        subst he
        cases hcv : isV c
        · rfl
        · exfalso
          cases hva : vc a
          · exact (Gc.e .S a (g ∙ a₁) rfl rfl hva hcv).2 (.one hg ha₁ hv₁)
          · have := Gc.q (.S ∙ a) (g ∙ a₁) rfl (by simp [vc, hva]) (vc_app_false_r ha₁) rfl
            rw [hcv] at this; cases this
      e := fun g m₁ m₂ he hg hm₁ hcv => by
        subst he
        cases hva : vc a
        · have hnot := (Gc.e .S a _ rfl rfl hva hcv).2
          have hm₂ : vc m₂ = false := by
            cases h2 : vc m₂
            · rfl
            · have := (vc_app.1 (hb.app.1.cp h2)).2
              rw [hm₁] at this; cases this
          exact ⟨fun h => hnot (.two hg hm₁ hm₂ (.inl h)), fun h => hnot (.two hg hm₁ hm₂ (.inr h))⟩
        · have := Gc.q (.S ∙ a) _ rfl (by simp [vc, hva]) (by simp [vc, hm₁]) rfl
          rw [hcv] at this; cases this
      nb := fun v he hv => by
        subst he
        exact Gc.w hv v (by rw [iocc_Sab]; have := occ_var_self v; omega) }
  have Gtop : Good (a ∙ c) (b ∙ c) :=
    { cp := fun h => by
        obtain ⟨hbv, hcv⟩ := vc_app.1 h
        exact vc_app.2 ⟨(vc_app.1 (vc_app.1 (Gc.cp hcv)).1).2, hcv⟩
      w := fun _ n hn => by
        change 0 < iocc n a + occ n c at hn
        show 0 < occ n b + occ n c
        rcases Nat.eq_zero_or_pos (occ n c) with h0 | h0
        · have hia : 0 < iocc n a := by omega
          cases hvb : isV b
          · have := Gb.w hvb n (by
              show 0 < iocc n .S + occ n a
              have := iocc_le n a
              simp [iocc]; omega)
            omega
          · exfalso
            cases hva : vc a
            · cases hia2 : isV a
              · have := Gb.q .S a rfl rfl hva hia2
                rw [hvb] at this; cases this
              · rw [iocc_var hia2 n] at hia; exact Nat.lt_irrefl 0 hia
            · have h1 := vc_occ hva n
              have h2 := iocc_le n a
              omega
        · omega
      q := fun _ _ _ _ _ _ => rfl
      e := fun _ _ _ _ _ _ h => by cases h
      nb := fun _ he => by cases he }
  exact .mk Gtop (.mk Gac ha hc) (.mk Gbc hb hc)

theorem root1 {r : VTerm} (h : Nodes Good (.S ∙ a ∙ b ∙ c ∙ r)) : Good (a ∙ c ∙ (b ∙ c)) r := by
  obtain ⟨Gr, hX, _⟩ := h.app
  have Gc := hX.app.1
  exact
    { cp := fun h => by rw [vc_root]; exact Gr.cp h
      w := fun hv n hn => Gr.w hv n (iocc_root n hn)
      q := fun g a₁ he hg ha₁ _ => by
        injection he with h1 h2
        subst h1 h2
        rw [vc_app.2 ⟨(vc_app.1 (Gc.cp (vc_app.1 hg).2)).2, (vc_app.1 hg).2⟩] at ha₁
        cases ha₁
      e := fun g a₁ a₂ he hg ha₁ hrv => by
        injection he with h1 h2
        injection h1 with h3 h4
        subst h2 h3 h4
        cases hvb : vc b
        · have := Gr.e (.S ∙ a) b c rfl (by simp [vc, hg]) hvb hrv
          exact ⟨this.2, not_hungry_app hvb this.1 this.2⟩
        · have hq := Gr.q (.S ∙ a ∙ b) c rfl (by simp [vc, hg, hvb]) ha₁
          have hcv : isV c = true := by
            cases h : isV c
            · have := hq h; rw [hrv] at this; cases this
            · rfl
          refine ⟨not_hungry_of_isV hcv, fun h => ?_⟩
          rcases h.inv_app with ⟨_, _, h3⟩ | ⟨_, _, rfl, _, hc₁, _, _⟩
          · rw [hcv] at h3; cases h3
          · rw [(vc_app.1 hvb).2] at hc₁; cases hc₁
      nb := fun _ he => by cases he }

theorem root2 {r₁ r₂ : VTerm} (h : Nodes Good (.S ∙ a ∙ b ∙ c ∙ r₁ ∙ r₂)) :
    Good (a ∙ c ∙ (b ∙ c) ∙ r₁) r₂ := by
  obtain ⟨G₂, h₁, _⟩ := h.app
  have Gc := h₁.app.2.1.app.1
  exact
    { cp := fun h => by
        obtain ⟨hX, hr⟩ := vc_app.1 (G₂.cp h)
        exact vc_app.2 ⟨by rw [vc_root]; exact hX, hr⟩
      w := fun hv n hn => G₂.w hv n (by
        change 0 < iocc n (a ∙ c ∙ (b ∙ c)) + occ n r₁ at hn
        show 0 < iocc n (.S ∙ a ∙ b ∙ c) + occ n r₁
        rcases Nat.eq_zero_or_pos (iocc n (a ∙ c ∙ (b ∙ c))) with h0 | h0
        · omega
        · have := iocc_root n h0; omega)
      q := fun g a₁ he hg ha₁ hv₁ => by
        injection he with h1 h2
        subst h1 h2
        exact G₂.q _ _ rfl (by rw [← vc_root]; exact hg) ha₁ hv₁
      e := fun g a₁ a₂ he hg ha₁ _ => by
        injection he with h1 h2
        injection h1 with h3 h4
        subst h3 h4
        rw [vc_app.2 ⟨(vc_app.1 (Gc.cp (vc_app.1 hg).2)).2, (vc_app.1 hg).2⟩] at ha₁
        cases ha₁
      nb := fun _ he => by cases he }

theorem rel_deep {r₁ r₂ : VTerm} :
    Rel (.S ∙ a ∙ b ∙ c ∙ r₁ ∙ r₂) (a ∙ c ∙ (b ∙ c) ∙ r₁ ∙ r₂) where
  hocc n := by
    have := occ_root (a := a) (b := b) (c := c) n
    show 0 < occ n (.S ∙ a ∙ b ∙ c) + occ n r₁ + occ n r₂ ↔
      0 < occ n (a ∙ c ∙ (b ∙ c)) + occ n r₁ + occ n r₂
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (occ n (.S ∙ a ∙ b ∙ c)) with h0 | h0
      · omega
      · have := this.1 h0; omega
    · intro h
      rcases Nat.eq_zero_or_pos (occ n (a ∙ c ∙ (b ∙ c))) with h0 | h0
      · omega
      · have := this.2 h0; omega
  hvc := by
    show ((vc (.S ∙ a ∙ b ∙ c) && vc r₁) && vc r₂) = ((vc (a ∙ c ∙ (b ∙ c)) && vc r₁) && vc r₂)
    rw [vc_root]
  hiocc n h := by
    change 0 < iocc n (a ∙ c ∙ (b ∙ c)) + occ n r₁ + occ n r₂ at h
    show 0 < iocc n (.S ∙ a ∙ b ∙ c) + occ n r₁ + occ n r₂
    rcases Nat.eq_zero_or_pos (iocc n (a ∙ c ∙ (b ∙ c))) with h0 | h0
    · omega
    · have := iocc_root n h0; omega
  hq g' a' he hg' _ := by
    injection he with h1 h2
    subst h1 h2
    refine ⟨_, _, rfl, ?_, .refl _⟩
    obtain ⟨hX, hr⟩ := vc_app.1 hg'
    exact vc_app.2 ⟨by rw [← vc_root]; exact hX, hr⟩
  he g' a₁' a₂' he hg' _ := by
    injection he with h1 h2
    injection h1 with h3 h4
    subst h2 h3 h4
    exact ⟨_, _, _, rfl, by rw [← vc_root]; exact hg', .refl _, .refl _⟩
  hnb _ he := by cases he

theorem root : ∀ (rs : List VTerm), Nodes Good (mkl (.S ∙ a ∙ b ∙ c) rs) →
    Nodes Good (mkl (a ∙ c ∙ (b ∙ c)) rs)
  | [], h => root0 h
  | [_], h => .mk (root1 h) (root0 h.app.2.1) h.app.2.2
  | r₁ :: r₂ :: rest, h => by
    have hb : Nodes Good (.S ∙ a ∙ b ∙ c ∙ r₁ ∙ r₂) := nodes_mkl_base rest h
    exact nodes_mkl_rel rest rel_deep
      (.mk (root2 hb) (.mk (root1 hb.app.2.1) (root0 hb.app.2.1.app.2.1) hb.app.2.1.app.2.2)
        hb.app.2.2) h

end Root

/-! ### Preservation and the initial term -/

theorem good_step_ctx {u u' : VTerm} (s : VStep u u') :
    ∀ rs, Nodes Good (mkl u rs) → Nodes Good (mkl u' rs) := by
  induction s with
  | S a b c => exact root
  | @left f f' x _ ih => exact fun rs h => ih (x :: rs) h
  | @right f x x' s ih =>
    intro rs h
    have hfx : Nodes Good (f ∙ x) := nodes_mkl_base rs h
    obtain ⟨G, hf, hx⟩ := hfx.app
    have D := Desc.of_step s hx
    exact nodes_mkl_rel rs ((Rel.refl f).app D)
      (.mk (G.transfer (.refl f) D) hf (ih [] hx)) h

theorem good_steps {u u' : VTerm} (s : VSteps u u') : Nodes Good u → Nodes Good u' := by
  induction s with
  | refl => exact id
  | step s _ ih => exact fun h => ih (good_step_ctx s [] h)

theorem good_closed {t : VTerm} (ht : vc t = true) : Nodes Good t := by
  induction t with
  | S => trivial
  | var _ => trivial
  | app f a ihf iha =>
    obtain ⟨hf, ha⟩ := vc_app.1 ht
    refine .mk ⟨fun _ => hf, fun _ n hn => ?_, fun g a₁ he _ ha₁ _ => ?_,
      fun g a₁ a₂ he _ ha₁ _ => ?_, fun v he _ => ?_⟩ (ihf hf) (iha ha)
    · have := Nat.le_trans (iocc_le n f) (Nat.le_of_eq (vc_occ hf n)); omega
    · subst he; rw [(vc_app.1 hf).2] at ha₁; cases ha₁
    · subst he; rw [(vc_app.1 (vc_app.1 hf).1).2] at ha₁; cases ha₁
    · subst he; cases hf

/-- A closed term applied to variables. -/
inductive Spine0 : VTerm → Prop
  | closed {t : VTerm} : vc t = true → Spine0 t
  | var {M : VTerm} (y : Nat) : Spine0 M → Spine0 (M ∙ .var y)

theorem good_snoc {M : VTerm} (hS : Spine0 M) (hM : Nodes Good M) (y : Nat) :
    Nodes Good (M ∙ .var y) := by
  refine .mk ⟨fun h => (by cases h), fun h => (by cases h), fun g a₁ he _ ha₁ hv₁ => ?_,
    fun g a₁ a₂ he _ ha₁ _ => ?_, fun v he _ => ?_⟩ hM trivial
  · subst he
    cases hS with
    | closed h => rw [(vc_app.1 h).2] at ha₁; cases ha₁
    | var _ _ => cases hv₁
  · subst he
    cases hS with
    | closed h => rw [(vc_app.1 (vc_app.1 h).1).2] at ha₁; cases ha₁
    | var _ hS' =>
      refine ⟨?_, not_hungry_of_isV rfl⟩
      cases hS' with
      | closed h => rw [(vc_app.1 h).2] at ha₁; cases ha₁
      | var _ _ => exact not_hungry_of_isV rfl
  · subst he
    cases hS with
    | closed h => cases h

theorem good_vapps : ∀ (M : VTerm) (ys : List Nat), Spine0 M → Nodes Good M →
    Nodes Good (vapps M ys)
  | _, [], _, h => h
  | M, y :: ys, hS, h => good_vapps (M ∙ .var y) ys (.var y hS) (good_snoc hS h y)

/-- Every node of every reduct of `t y⃗` (closed `t`, any variables) is `Good`. -/
theorem good_reach {t u : VTerm} {ys : List Nat} (ht : vc t = true)
    (h : VSteps (vapps t ys) u) : Nodes Good u :=
  good_steps h (good_vapps t ys (.closed ht) (good_closed ht))

/-! ### The theorems -/

/-- **SHAPE (CP).**  For closed `t` and any list of variables `ys` (repeated or unordered), at
    every node `f a` of every reduct of `t y⃗`: if `a` is closed, `f` is closed. -/
theorem shape {t u : VTerm} {ys : List Nat} (ht : vc t = true) (h : VSteps (vapps t ys) u)
    {f a : VTerm} (hs : Sub (f ∙ a) u) : vc a = true → vc f = true :=
  (node_of_sub (good_reach ht h) hs).cp

/-- SHAPE along a spine: an item after a non-closed item is non-closed. -/
theorem shape_item {t u : VTerm} {ys : List Nat} (ht : vc t = true) (h : VSteps (vapps t ys) u)
    {f a p : VTerm} (hs : Sub (f ∙ a) u) (hp : Item p f) (hpc : vc p = false) : vc a = false := by
  cases hc : vc a
  · rfl
  · rw [item_vc hp (shape ht h hs hc)] at hpc; cases hpc

/-- **Theorem W.**  For closed `t` and any list of variables `ys`: at every node `f a` of every
    reduct of `t y⃗` with `a` not a variable, every variable of every item `p` of `f` occurs in
    `a`.  (In spine words: an application item contains every variable of every earlier item.) -/
theorem theorem_W {t u : VTerm} {ys : List Nat} (ht : vc t = true) (h : VSteps (vapps t ys) u)
    {f a p : VTerm} (hs : Sub (f ∙ a) u) (ha : isV a = false) (hp : Item p f) {n : Nat}
    (hn : 0 < occ n p) : 0 < occ n a :=
  (node_of_sub (good_reach ht h) hs).w ha n (Nat.lt_of_lt_of_le hn (item_occ hp n))

/-- **NOB.**  For closed `t` and any list of variables `ys`, no reduct of `t y⃗` contains a node
    `v a` with `v` a variable, `a` not a variable, and `v` not occurring in `a`. -/
theorem nob {t u a : VTerm} {ys : List Nat} (ht : vc t = true) (h : VSteps (vapps t ys) u)
    {v : Nat} (hs : Sub (.var v ∙ a) u) (ha : isV a = false) : 0 < occ v a :=
  (node_of_sub (good_reach ht h) hs).nb v rfl ha

/-- **No junk-B.**  For closed `t`, any list of variables `ys`, and variables `x ≠ y`, `x ≠ z`,
    no reduct of `t y⃗` contains the subterm `x (y z)`. -/
theorem no_B {t u : VTerm} {ys : List Nat} (ht : vc t = true) (h : VSteps (vapps t ys) u)
    {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) : ¬ Sub (.var x ∙ (.var y ∙ .var z)) u := fun hs => by
  have := nob ht h hs rfl
  change 0 < (if y = x then 1 else 0) + (if z = x then 1 else 0) at this
  rw [if_neg (Ne.symm hxy), if_neg (Ne.symm hxz)] at this
  exact Nat.lt_irrefl 0 this

end Routing
