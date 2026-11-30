import Ski.Routing

/-!
# Coloured ORD: Theorem ORD for labelled leaves

`notes/UNIV-R4-TEST.md` §1 (Theorem CORD, with its Wizard section, findings F1–F3) and
`notes/UNIV-R4-POET.md` idea 2; S19, Remark `rem:colour` (Appendix `app:colour`).

A *labelled* term (`LTerm`) is a pure-S term whose S leaves carry a label `S l` (`l : Nat`);
a variable `var n` is a leaf with label `n`.  A step (`LStep`) is the S-rule at any position,
`S_l a b c → a c (b c)`: it ignores labels, the copies of `c` keep theirs, and the label `l` of
the contracted S disappears.  `mu u` is the largest label in `u`.

**Invariant I** (`Nodes Ord u`): every application node `f a` of `u` has `mu f ≤ mu a`,
equivalently `mu (f a) = mu a`.  Under I, `mu f = mu (last f)` (`mu_last`), and `mu u` is the
label of `u`'s rightmost leaf (`mu_eq_rlab`, Wizard F2).

**Theorem CORD** (`cord_step`, `cord_steps`).  If I holds in `u` and `u → u'` (any position),
then I holds in `u'`, and `mu u' = mu u`.  The work is done at the redex root alone (Wizard F1):
`mu_root` shows `mu (a c (b c)) = mu (S_l a b c)` from `Ord (S_l a b) c` only.

**Initial labellings.**
* `ix k t` labels the leaves of `t` left to right by `k, k+1, …`.  For closed `t`, I holds in
  `ix k t` (`ix_nodes`).  Main theorem `colour_ord`: in every reduct `u` of `ix 0 t`, every
  node `f a` has `mu (last f) ≤ mu a` and `mu (f a) = mu a`.
* `block t Ds` labels the leaves of `t` by `0` and those of `D_i` by `i` in `t D₁ ⋯ D_n`
  (all closed).  I holds there (`block_nodes`), hence in every reduct (`block_ord`): a subterm
  containing a leaf of `D_j` (label `j`) is never applied to an argument all of whose labels are
  `< j` (`block_no_passing`).

**Erasure.**  `erase` forgets labels.  A labelled step erases to a `VStep` (`erase_step`), and
every `VStep` from `erase x` lifts to a labelled step from `x` (`lift_step`, `lift_steps`).  So
the labelled theorems cover every reduct of the unlabelled term (`colour_ord_erase`).

Scope: subterms of *finite* reducts.  Nothing here is about the infinite limit `t^∞`
(Wizard F3).  Labels are natural numbers.
-/

namespace ColourOrd
open PureSBasics.Open

/-- Pure S with labelled leaves: `S l` is an S leaf with label `l`; `var n` has label `n`. -/
inductive LTerm
  | S (l : Nat)
  | var (n : Nat)
  | app (f a : LTerm)
  deriving DecidableEq

local infixl:70 " ∙ " => LTerm.app

/-- The S-rule at any position.  Labels are copied with their leaves; the redex's S label is lost. -/
inductive LStep : LTerm → LTerm → Prop
  | S (l : Nat) (a b c : LTerm) : LStep (.S l ∙ a ∙ b ∙ c) (a ∙ c ∙ (b ∙ c))
  | left {f f' : LTerm} (x : LTerm) (h : LStep f f') : LStep (f ∙ x) (f' ∙ x)
  | right (f : LTerm) {x x' : LTerm} (h : LStep x x') : LStep (f ∙ x) (f ∙ x')

inductive LSteps : LTerm → LTerm → Prop
  | refl (t : LTerm) : LSteps t t
  | step {t t' u : LTerm} (h : LStep t t') (hs : LSteps t' u) : LSteps t u

/-- The largest label in a term. -/
def mu : LTerm → Nat
  | .S l => l
  | .var n => n
  | .app f a => max (mu f) (mu a)

/-- The last item of a spine (the term itself if it is a leaf). -/
def last : LTerm → LTerm
  | .app _ a => a
  | t => t

/-- The label of the rightmost leaf. -/
def rlab : LTerm → Nat
  | .S l => l
  | .var n => n
  | .app _ a => rlab a

/-- `P f a` holds at every application node `f a` of the term. -/
def Nodes (P : LTerm → LTerm → Prop) : LTerm → Prop
  | .app f a => P f a ∧ Nodes P f ∧ Nodes P a
  | _ => True

/-- `Sub s u`: `s` is a subterm of `u`. -/
inductive Sub : LTerm → LTerm → Prop
  | refl (t : LTerm) : Sub t t
  | left {s f : LTerm} (a : LTerm) : Sub s f → Sub s (f ∙ a)
  | right (f : LTerm) {s a : LTerm} : Sub s a → Sub s (f ∙ a)

/-- The node condition of invariant I: `μ f ≤ μ a`. -/
def Ord (f a : LTerm) : Prop := mu f ≤ mu a

theorem Nodes.app {P : LTerm → LTerm → Prop} {f a : LTerm} (h : Nodes P (f ∙ a)) :
    P f a ∧ Nodes P f ∧ Nodes P a := h

theorem Nodes.mk {P : LTerm → LTerm → Prop} {f a : LTerm} (h₁ : P f a) (h₂ : Nodes P f)
    (h₃ : Nodes P a) : Nodes P (f ∙ a) := show P f a ∧ Nodes P f ∧ Nodes P a from ⟨h₁, h₂, h₃⟩

theorem nodes_sub {P : LTerm → LTerm → Prop} {s u : LTerm} (hs : Sub s u) :
    Nodes P u → Nodes P s := by
  induction hs with
  | refl => exact id
  | left _ _ ih => exact fun h => ih h.app.2.1
  | right _ _ ih => exact fun h => ih h.app.2.2

theorem node_of_sub {P : LTerm → LTerm → Prop} {f a u : LTerm} (h : Nodes P u)
    (hs : Sub (f ∙ a) u) : P f a := (nodes_sub hs h).app.1

/-! ## Facts about `mu` -/

theorem mu_app (f a : LTerm) : mu (f ∙ a) = max (mu f) (mu a) := rfl

theorem mu_app_of_ord {f a : LTerm} (h : Ord f a) : mu (f ∙ a) = mu a := Nat.max_eq_right h

theorem mu_last_le : ∀ f : LTerm, mu (last f) ≤ mu f
  | .S _ => Nat.le_refl _
  | .var _ => Nat.le_refl _
  | .app f a => Nat.le_max_right (mu f) (mu a)

/-- Under I at the root of `f`, `μ f = μ (last f)`. -/
theorem mu_last {f : LTerm} (h : Nodes Ord f) : mu f = mu (last f) := by
  cases f with
  | S _ => rfl
  | var _ => rfl
  | app g a => exact mu_app_of_ord h.app.1

/-- Wizard F2: under I, `μ u` is the label of the rightmost leaf. -/
theorem mu_eq_rlab : ∀ {u : LTerm}, Nodes Ord u → mu u = rlab u
  | .S _, _ => rfl
  | .var _, _ => rfl
  | .app _ _, h => (mu_app_of_ord h.app.1).trans (mu_eq_rlab h.app.2.2)

/-! ## Theorem CORD -/

/-- Wizard F1: the redex root alone carries the work.  From `μ (S_l a b) ≤ μ c`,
    `μ (a c (b c)) = μ (S_l a b c)`. -/
theorem mu_root {l : Nat} {a b c : LTerm} (h : Ord (.S l ∙ a ∙ b) c) :
    mu (a ∙ c ∙ (b ∙ c)) = mu (.S l ∙ a ∙ b ∙ c) := by
  have h' : max (max l (mu a)) (mu b) ≤ mu c := h
  have ha : mu a ≤ mu c := Nat.le_trans (Nat.le_max_right l (mu a))
    (Nat.le_trans (Nat.le_max_left _ (mu b)) h')
  have hb : mu b ≤ mu c := Nat.le_trans (Nat.le_max_right _ (mu b)) h'
  show max (max (mu a) (mu c)) (max (mu b) (mu c)) = max (max (max l (mu a)) (mu b)) (mu c)
  rw [Nat.max_eq_right h', Nat.max_eq_right ha, Nat.max_eq_right hb, Nat.max_self]

/-- The three new nodes satisfy I, given I at the redex root and I inside `a`, `b`, `c`. -/
theorem nodes_root {l : Nat} {a b c : LTerm} (h : Ord (.S l ∙ a ∙ b) c) (ha : Nodes Ord a)
    (hb : Nodes Ord b) (hc : Nodes Ord c) : Nodes Ord (a ∙ c ∙ (b ∙ c)) := by
  have h' : max (max l (mu a)) (mu b) ≤ mu c := h
  have Da : Ord a c := Nat.le_trans (Nat.le_max_right l (mu a))
    (Nat.le_trans (Nat.le_max_left _ (mu b)) h')
  have Db : Ord b c := Nat.le_trans (Nat.le_max_right _ (mu b)) h'
  have Dac : Ord (a ∙ c) (b ∙ c) := by
    show mu (a ∙ c) ≤ mu (b ∙ c)
    rw [mu_app_of_ord Da, mu_app_of_ord Db]
    exact Nat.le_refl _
  exact .mk Dac (.mk Da ha hc) (.mk Db hb hc)

/-- **CORD, one step.**  A step preserves I and `μ`. -/
theorem cord_step {u u' : LTerm} (s : LStep u u') (h : Nodes Ord u) :
    Nodes Ord u' ∧ mu u' = mu u := by
  induction s with
  | S l a b c =>
    obtain ⟨D, hSab, hc⟩ := h.app
    have ha := hSab.app.2.1.app.2.2
    have hb := hSab.app.2.2
    exact ⟨nodes_root D ha hb hc, mu_root D⟩
  | left x s ih =>
    obtain ⟨D, hf, hx⟩ := h.app
    obtain ⟨hf', e⟩ := ih hf
    refine ⟨.mk ?_ hf' hx, ?_⟩
    · show mu _ ≤ mu x
      rw [e]; exact D
    · rw [mu_app, mu_app, e]
  | right f s ih =>
    obtain ⟨D, hf, hx⟩ := h.app
    obtain ⟨hx', e⟩ := ih hx
    refine ⟨.mk ?_ hf hx', ?_⟩
    · show mu f ≤ mu _
      rw [e]; exact D
    · rw [mu_app, mu_app, e]

/-- **Theorem CORD.**  I holds in every reduct of a term satisfying I, and `μ` is preserved. -/
theorem cord_steps {u u' : LTerm} (s : LSteps u u') (h : Nodes Ord u) :
    Nodes Ord u' ∧ mu u' = mu u := by
  induction s with
  | refl => exact ⟨h, rfl⟩
  | step s _ ih =>
    obtain ⟨h₁, e₁⟩ := cord_step s h
    obtain ⟨h₂, e₂⟩ := ih h₁
    exact ⟨h₂, e₂.trans e₁⟩

/-- CORD at a node of a reduct: `μ (last f) ≤ μ a` and `μ (f a) = μ a`. -/
theorem cord_node {u u' f a : LTerm} (h : Nodes Ord u) (s : LSteps u u') (hs : Sub (f ∙ a) u') :
    mu (last f) ≤ mu a ∧ mu (f ∙ a) = mu a :=
  have D : Ord f a := node_of_sub (cord_steps s h).1 hs
  ⟨Nat.le_trans (mu_last_le f) D, mu_app_of_ord D⟩

/-! ## The left-to-right labelling of a closed term -/

/-- `ix k t` labels the leaves of `t` from left to right by `k, k+1, …` (variables keep their
    own label `n`; the theorems below are for closed `t`). -/
def ix : Nat → VTerm → LTerm
  | k, .S => .S k
  | _, .var n => .var n
  | k, .app f a => ix k f ∙ ix (k + vleaves f) a

theorem ix_lo : ∀ {t : VTerm} (k : Nat), Routing.vc t = true → k ≤ mu (ix k t)
  | .S, _, _ => Nat.le_refl _
  | .var _, _, h => by cases h
  | .app f a, k, h =>
    Nat.le_trans (ix_lo k (Routing.vc_app.1 h).1) (Nat.le_max_left _ _)

theorem ix_hi : ∀ {t : VTerm} (k : Nat), Routing.vc t = true → mu (ix k t) < k + vleaves t
  | .S, _, _ => Nat.lt_succ_self _
  | .var _, _, h => by cases h
  | .app f a, k, h => by
    have h₁ := ix_hi k (Routing.vc_app.1 h).1
    have h₂ := ix_hi (k + vleaves f) (Routing.vc_app.1 h).2
    show max (mu (ix k f)) (mu (ix (k + vleaves f) a)) < k + (vleaves f + vleaves a)
    rw [← Nat.add_assoc]
    exact Nat.max_lt.2 ⟨Nat.lt_of_lt_of_le h₁ (Nat.le_add_right _ _), h₂⟩

/-- I holds in the left-to-right labelling of a closed term: every label of `f` is below every
    label of `a`. -/
theorem ix_nodes : ∀ {t : VTerm} (k : Nat), Routing.vc t = true → Nodes Ord (ix k t)
  | .S, _, _ => trivial
  | .var _, _, _ => trivial
  | .app f _, k, h =>
    .mk (Nat.le_of_lt (Nat.lt_of_lt_of_le (ix_hi k (Routing.vc_app.1 h).1)
          (ix_lo (k + vleaves f) (Routing.vc_app.1 h).2)))
      (ix_nodes k (Routing.vc_app.1 h).1) (ix_nodes (k + vleaves f) (Routing.vc_app.1 h).2)

/-- **Coloured ORD.**  Label the leaves of a closed `t` left to right (`ix 0 t`).  In every
    reduct `u`, every node `f a` has `μ (last f) ≤ μ a`, and indeed `μ (f a) = μ a`. -/
theorem colour_ord {t : VTerm} (ht : Routing.vc t = true) {u : LTerm} (h : LSteps (ix 0 t) u)
    {f a : LTerm} (hs : Sub (f ∙ a) u) : mu (last f) ≤ mu a ∧ mu (f ∙ a) = mu a :=
  cord_node (ix_nodes 0 ht) h hs

/-! ## Erasure: labelled reduction tracks unlabelled reduction -/

/-- Forget the labels. -/
def erase : LTerm → VTerm
  | .S _ => .S
  | .var n => .var n
  | .app f a => .app (erase f) (erase a)

theorem erase_ix : ∀ (k : Nat) (t : VTerm), erase (ix k t) = t
  | _, .S => rfl
  | _, .var _ => rfl
  | k, .app f a => by
    show VTerm.app (erase (ix k f)) (erase (ix (k + vleaves f) a)) = _
    rw [erase_ix k f, erase_ix _ a]

theorem erase_step {x x' : LTerm} (s : LStep x x') : VStep (erase x) (erase x') := by
  induction s with
  | S l a b c => exact .S (erase a) (erase b) (erase c)
  | left x _ ih => exact .left (erase x) ih
  | right f _ ih => exact .right (erase f) ih

theorem erase_steps {x x' : LTerm} (s : LSteps x x') : VSteps (erase x) (erase x') := by
  induction s with
  | refl => exact .refl _
  | step s _ ih => exact .step (erase_step s) ih

theorem erase_eq_app {x : LTerm} {f a : VTerm} (h : erase x = .app f a) :
    ∃ x₁ x₂, x = x₁ ∙ x₂ ∧ erase x₁ = f ∧ erase x₂ = a := by
  cases x with
  | S _ => cases h
  | var _ => cases h
  | app x₁ x₂ =>
    injection h with h₁ h₂
    exact ⟨x₁, x₂, rfl, h₁, h₂⟩

theorem erase_eq_S {x : LTerm} (h : erase x = .S) : ∃ l, x = .S l := by
  cases x with
  | S l => exact ⟨l, rfl⟩
  | var _ => cases h
  | app _ _ => cases h

/-- Every unlabelled step from `erase x` lifts to a labelled step from `x`. -/
theorem lift_step {w v : VTerm} (s : VStep w v) :
    ∀ {x : LTerm}, erase x = w → ∃ x', LStep x x' ∧ erase x' = v := by
  induction s with
  | S f g c =>
    intro x hx
    obtain ⟨x₁, c', rfl, h₁, rfl⟩ := erase_eq_app hx
    obtain ⟨x₂, b, rfl, h₂, rfl⟩ := erase_eq_app h₁
    obtain ⟨x₃, a, rfl, h₃, rfl⟩ := erase_eq_app h₂
    obtain ⟨l, rfl⟩ := erase_eq_S h₃
    exact ⟨_, .S l a b c', rfl⟩
  | left x _ ih =>
    intro y hy
    obtain ⟨y₁, y₂, rfl, h₁, rfl⟩ := erase_eq_app hy
    obtain ⟨y₁', s', e⟩ := ih h₁
    refine ⟨_, .left y₂ s', ?_⟩
    show VTerm.app (erase y₁') (erase y₂) = _
    rw [e]
  | right f _ ih =>
    intro y hy
    obtain ⟨y₁, y₂, rfl, rfl, h₂⟩ := erase_eq_app hy
    obtain ⟨y₂', s', e⟩ := ih h₂
    refine ⟨_, .right y₁ s', ?_⟩
    show VTerm.app (erase y₁) (erase y₂') = _
    rw [e]

theorem lift_steps {w v : VTerm} (s : VSteps w v) :
    ∀ {x : LTerm}, erase x = w → ∃ x', LSteps x x' ∧ erase x' = v := by
  induction s with
  | refl => intro x hx; exact ⟨x, .refl x, hx⟩
  | step s _ ih =>
    intro x hx
    obtain ⟨x₁, s₁, e₁⟩ := lift_step s hx
    obtain ⟨x₂, s₂, e₂⟩ := ih e₁
    exact ⟨x₂, .step s₁ s₂, e₂⟩

/-- Coloured ORD for every unlabelled reduct: each reduct `u` of a closed `t` carries a labelling,
    inherited along the reduction from the left-to-right labelling of `t`, in which I holds. -/
theorem colour_ord_erase {t u : VTerm} (ht : Routing.vc t = true) (h : VSteps t u) :
    ∃ u' : LTerm, erase u' = u ∧ LSteps (ix 0 t) u' ∧ Nodes Ord u' := by
  obtain ⟨u', s, e⟩ := lift_steps h (erase_ix 0 t)
  exact ⟨u', e, s, (cord_steps s (ix_nodes 0 ht)).1⟩

/-! ## Block colouring of closed data: `t D₁ ⋯ D_n` -/

/-- Give every leaf of `t` the label `k` (variables keep their own label). -/
def paint (k : Nat) : VTerm → LTerm
  | .S => .S k
  | .var n => .var n
  | .app f a => paint k f ∙ paint k a

/-- `blockAux M k [D₁, …] = M D₁ ⋯` with the leaves of the i-th datum labelled `k + i - 1`. -/
def blockAux : LTerm → Nat → List VTerm → LTerm
  | M, _, [] => M
  | M, k, D :: Ds => blockAux (M ∙ paint k D) (k + 1) Ds

/-- `block t [D₁, …, D_n]` is `t D₁ ⋯ D_n` with `t`'s leaves labelled `0` and `D_i`'s `i`. -/
def block (t : VTerm) (Ds : List VTerm) : LTerm := blockAux (paint 0 t) 1 Ds

/-- Apply a term to a list of terms. -/
def apps (t : VTerm) : List VTerm → VTerm
  | [] => t
  | D :: Ds => apps (.app t D) Ds

theorem mu_paint : ∀ {t : VTerm} (k : Nat), Routing.vc t = true → mu (paint k t) = k
  | .S, _, _ => rfl
  | .var _, _, h => by cases h
  | .app _ _, k, h => by
    show max _ _ = k
    rw [mu_paint k (Routing.vc_app.1 h).1, mu_paint k (Routing.vc_app.1 h).2, Nat.max_self]

theorem paint_nodes : ∀ {t : VTerm} (k : Nat), Routing.vc t = true → Nodes Ord (paint k t)
  | .S, _, _ => trivial
  | .var _, _, _ => trivial
  | .app _ _, k, h => by
    refine .mk ?_ (paint_nodes k (Routing.vc_app.1 h).1) (paint_nodes k (Routing.vc_app.1 h).2)
    show mu _ ≤ mu _
    rw [mu_paint k (Routing.vc_app.1 h).1, mu_paint k (Routing.vc_app.1 h).2]
    exact Nat.le_refl k

theorem erase_paint : ∀ (k : Nat) (t : VTerm), erase (paint k t) = t
  | _, .S => rfl
  | _, .var _ => rfl
  | k, .app f a => by
    show VTerm.app (erase (paint k f)) (erase (paint k a)) = _
    rw [erase_paint k f, erase_paint k a]

theorem blockAux_nodes : ∀ (M : LTerm) (k : Nat) (Ds : List VTerm), Nodes Ord M → mu M ≤ k →
    (∀ D ∈ Ds, Routing.vc D = true) → Nodes Ord (blockAux M k Ds)
  | _, _, [], h, _, _ => h
  | M, k, D :: Ds, h, hk, hD => by
    have hc := hD D (List.mem_cons_self ..)
    have hm : Ord M (paint k D) := show mu M ≤ mu (paint k D) by rw [mu_paint k hc]; exact hk
    refine blockAux_nodes (M ∙ paint k D) (k + 1) Ds (.mk hm h (paint_nodes k hc)) ?_
      (fun D' hD' => hD D' (List.mem_cons_of_mem _ hD'))
    rw [mu_app_of_ord hm, mu_paint k hc]
    exact Nat.le_succ k

theorem erase_blockAux : ∀ (M : LTerm) (k : Nat) (Ds : List VTerm),
    erase (blockAux M k Ds) = apps (erase M) Ds
  | _, _, [] => rfl
  | M, k, D :: Ds => by
    show erase (blockAux (M ∙ paint k D) (k + 1) Ds) = apps (.app (erase M) D) Ds
    rw [erase_blockAux, show erase (M ∙ paint k D) = .app (erase M) D from
      congrArg (VTerm.app (erase M)) (erase_paint k D)]

theorem erase_block (t : VTerm) (Ds : List VTerm) : erase (block t Ds) = apps t Ds := by
  unfold block
  rw [erase_blockAux, erase_paint]

/-- I holds in the block colouring of `t D₁ ⋯ D_n` (all closed). -/
theorem block_nodes {t : VTerm} {Ds : List VTerm} (ht : Routing.vc t = true)
    (hD : ∀ D ∈ Ds, Routing.vc D = true) : Nodes Ord (block t Ds) :=
  blockAux_nodes _ 1 Ds (paint_nodes 0 ht) (by rw [mu_paint 0 ht]; exact Nat.zero_le 1) hD

/-- **Coloured ORD for closed data.**  In every reduct of the block colouring of `t D₁ ⋯ D_n`
    (all closed), every node `f a` has `μ f ≤ μ a`. -/
theorem block_ord {t : VTerm} {Ds : List VTerm} (ht : Routing.vc t = true)
    (hD : ∀ D ∈ Ds, Routing.vc D = true) {u : LTerm} (h : LSteps (block t Ds) u)
    {f a : LTerm} (hs : Sub (f ∙ a) u) : mu f ≤ mu a :=
  node_of_sub (cord_steps h (block_nodes ht hD)).1 hs

/-- **No passing** (S19, Remark `rem:colour`).  In every reduct of the block colouring, a
    subterm containing a leaf of label `≥ j` (material of `D_j` or later) is never applied to an
    argument all of whose labels are `< j` (built only from `t, D₁, …, D_{j-1}`). -/
theorem block_no_passing {t : VTerm} {Ds : List VTerm} (ht : Routing.vc t = true)
    (hD : ∀ D ∈ Ds, Routing.vc D = true) {u : LTerm} (h : LSteps (block t Ds) u)
    {f a : LTerm} (hs : Sub (f ∙ a) u) {j : Nat} (hf : j ≤ mu f) : j ≤ mu a :=
  Nat.le_trans hf (block_ord ht hD h hs)

/-- Every unlabelled reduct of `t D₁ ⋯ D_n` (all closed) carries a labelling, inherited along the
    reduction from the block colouring, in which I holds. -/
theorem block_ord_erase {t u : VTerm} {Ds : List VTerm} (ht : Routing.vc t = true)
    (hD : ∀ D ∈ Ds, Routing.vc D = true) (h : VSteps (apps t Ds) u) :
    ∃ u' : LTerm, erase u' = u ∧ LSteps (block t Ds) u' ∧ Nodes Ord u' := by
  obtain ⟨u', s, e⟩ := lift_steps h (erase_block t Ds)
  exact ⟨u', e, s, (cord_steps s (block_nodes ht hD)).1⟩

end ColourOrd
