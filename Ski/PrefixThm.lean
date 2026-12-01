import Ski.ColourOrd

/-!
# The prefix theorem: unfired data act as variables

`notes/UNIV-FIRED-LAW.md` §2.4 ("Prefix theorem") and its Wizard section, item 4.

**Setting.**  `t` and the fired data `A₁ ⋯ A_m` are closed; `B₁ ⋯ B_r` are further data.
Label the start `t A₁ ⋯ A_m B₁ ⋯ B_r` by colour (`ColourOrd.block`): `t`'s leaves get `0`, `A_i`'s
get `i`, and `B_i`'s get `m + i`.  A *prefix-fired* reduction (`LStepsLe m`) is a labelled reduction,
at any positions, in which every contracted S leaf has label `≤ m`: no leaf of a colour `j > m`
is ever contracted, including at redexes internal to a datum.

**Projection** (`Proj m σ V u`).  The labelled term `u` is the variable term `V` with
* every `S` of `V` an S leaf of `u` with label `≤ m`, and
* every variable `var j` of `V` (necessarily `j > m`) an *intact* copy `paint j (σ j)` of the
  `j`-th datum: the datum itself, every leaf labelled `j`.
So `erase u` is `V` with `var j := σ j` (`proj_erase`).

**Simulation** (`proj_step`, `proj_steps`).  If `u` projects from `V` and `u → u'` contracts an S
leaf of label `≤ m`, then `V → V'` (a `VStep`) and `u'` projects from `V'`.  An intact copy holds
no such leaf (`paint_not_lowS`), so the redex lies in the `S`-part of `V`.

**Prefix theorem** (`prefix_proj`).  Every prefix-fired reduct `u` of the coloured start projects
from a reduct `V` of `(t A₁ ⋯ A_m) x_{m+1} ⋯ x_{m+r}`, with `x_{m+i}` standing for `B_i`.
**Corollary** (`prefix_good`, `prefix_w_nob`): `V` satisfies Routing's invariant `Good` at every
node (CP, W, Q*, E, NOB) and `Dom` (ORD, for the sorted list `m+1, …, m+r`).
-/

namespace ColourOrd
open PureSBasics.Open

local infixl:70 " ∙ " => LTerm.app

/-! ## Prefix-fired steps -/

/-- The S-rule at any position, restricted to contracted S leaves of label `≤ m`. -/
inductive LStepLe (m : Nat) : LTerm → LTerm → Prop
  | S {l : Nat} (hl : l ≤ m) (a b c : LTerm) : LStepLe m (.S l ∙ a ∙ b ∙ c) (a ∙ c ∙ (b ∙ c))
  | left {f f' : LTerm} (x : LTerm) (h : LStepLe m f f') : LStepLe m (f ∙ x) (f' ∙ x)
  | right (f : LTerm) {x x' : LTerm} (h : LStepLe m x x') : LStepLe m (f ∙ x) (f ∙ x')

inductive LStepsLe (m : Nat) : LTerm → LTerm → Prop
  | refl (t : LTerm) : LStepsLe m t t
  | step {t t' u : LTerm} (h : LStepLe m t t') (hs : LStepsLe m t' u) : LStepsLe m t u

/-- A prefix-fired step is a labelled step. -/
theorem LStepLe.toLStep {m : Nat} {x x' : LTerm} (s : LStepLe m x x') : LStep x x' := by
  induction s with
  | S _ a b c => exact .S _ a b c
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

/-- A prefix-fired reduction is a labelled reduction. -/
theorem LStepsLe.toLSteps {m : Nat} {x x' : LTerm} (s : LStepsLe m x x') : LSteps x x' := by
  induction s with
  | refl t => exact .refl t
  | step s _ ih => exact .step s.toLStep ih

/-- `lowS m x`: some S leaf of `x` has label `≤ m`. -/
def lowS (m : Nat) : LTerm → Prop
  | .S l => l ≤ m
  | .var _ => False
  | .app f a => lowS m f ∨ lowS m a

/-- A prefix-fired step contracts an S leaf of label `≤ m`, so the term has one. -/
theorem lowS_of_step {m : Nat} {x x' : LTerm} (s : LStepLe m x x') : lowS m x := by
  induction s with
  | S hl _ _ _ => exact Or.inl (Or.inl (Or.inl hl))
  | left _ _ ih => exact Or.inl ih
  | right _ _ ih => exact Or.inr ih

/-- An intact copy of a datum of colour `j > m` has no S leaf of label `≤ m`. -/
theorem paint_not_lowS {m j : Nat} (hj : m < j) : ∀ D : VTerm, ¬ lowS m (paint j D)
  | .S => fun h => Nat.lt_irrefl m (Nat.lt_of_lt_of_le hj h)
  | .var _ => fun h => h
  | .app f a => fun h => h.elim (paint_not_lowS hj f) (paint_not_lowS hj a)

/-! ## Projection -/

/-- `Proj m σ V u`: `u` is `V` with each `S` an S leaf of label `≤ m` and each `var j` (`j > m`)
    the intact copy `paint j (σ j)` of the `j`-th datum. -/
inductive Proj (m : Nat) (σ : Nat → VTerm) : VTerm → LTerm → Prop
  | S {l : Nat} (hl : l ≤ m) : Proj m σ .S (.S l)
  | var {j : Nat} {x : LTerm} (hj : m < j) (hx : paint j (σ j) = x) : Proj m σ (.var j) x
  | app {f a : VTerm} {f' a' : LTerm} (hf : Proj m σ f f') (ha : Proj m σ a a') :
      Proj m σ (.app f a) (f' ∙ a')

/-- Substitute `σ n` for every variable `var n`. -/
def vsubst (σ : Nat → VTerm) : VTerm → VTerm
  | .S => .S
  | .var n => σ n
  | .app f a => .app (vsubst σ f) (vsubst σ a)

/-- The erasure of `u` is `V` with `var j := σ j`. -/
theorem proj_erase {m : Nat} {σ : Nat → VTerm} {V : VTerm} {u : LTerm} (h : Proj m σ V u) :
    erase u = vsubst σ V := by
  induction h with
  | S _ => rfl
  | var _ hx => rw [← hx]; exact erase_paint _ _
  | app _ _ ihf iha =>
    show VTerm.app (erase _) (erase _) = _
    rw [ihf, iha]; rfl

theorem proj_app_inv {m : Nat} {σ : Nat → VTerm} {V : VTerm} {f a : LTerm}
    (h : Proj m σ V (f ∙ a)) (hl : lowS m (f ∙ a)) :
    ∃ Vf Va, V = .app Vf Va ∧ Proj m σ Vf f ∧ Proj m σ Va a := by
  cases h with
  | app h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | var hj hx => rw [← hx] at hl; exact absurd hl (paint_not_lowS hj _)

theorem proj_S_inv {m : Nat} {σ : Nat → VTerm} {V : VTerm} {l : Nat}
    (h : Proj m σ V (.S l)) (hl : l ≤ m) : V = .S := by
  cases h with
  | S _ => rfl
  | var hj hx =>
    exact absurd (show lowS m (.S l) from hl) (hx ▸ paint_not_lowS hj _)

/-- **Simulation, one step.**  A prefix-fired step of a projected term is the image of a `VStep`
    of the variable term. -/
theorem proj_step {m : Nat} {σ : Nat → VTerm} {u u' : LTerm} (s : LStepLe m u u') :
    ∀ {V : VTerm}, Proj m σ V u → ∃ V', VStep V V' ∧ Proj m σ V' u' := by
  induction s with
  | S hl a b c =>
    intro V hP
    obtain ⟨V₁, Vc, rfl, h₁, hc⟩ := proj_app_inv hP (Or.inl (Or.inl (Or.inl hl)))
    obtain ⟨V₂, Vb, rfl, h₂, hb⟩ := proj_app_inv h₁ (Or.inl (Or.inl hl))
    obtain ⟨V₃, Va, rfl, h₃, ha⟩ := proj_app_inv h₂ (Or.inl hl)
    obtain rfl := proj_S_inv h₃ hl
    exact ⟨_, .S Va Vb Vc, .app (.app ha hc) (.app hb hc)⟩
  | left x s ih =>
    intro V hP
    obtain ⟨Vf, Vx, rfl, hf, hx⟩ := proj_app_inv hP (Or.inl (lowS_of_step s))
    obtain ⟨Vf', s', hf'⟩ := ih hf
    exact ⟨_, .left Vx s', .app hf' hx⟩
  | right f s ih =>
    intro V hP
    obtain ⟨Vf, Vx, rfl, hf, hx⟩ := proj_app_inv hP (Or.inr (lowS_of_step s))
    obtain ⟨Vx', s', hx'⟩ := ih hx
    exact ⟨_, .right Vf s', .app hf hx'⟩

/-- **Simulation.**  A prefix-fired reduction of a projected term is the image of a reduction of
    the variable term. -/
theorem proj_steps {m : Nat} {σ : Nat → VTerm} {u u' : LTerm} (s : LStepsLe m u u') :
    ∀ {V : VTerm}, Proj m σ V u → ∃ V', VSteps V V' ∧ Proj m σ V' u' := by
  induction s with
  | refl => intro V hP; exact ⟨V, .refl V, hP⟩
  | step s _ ih =>
    intro V hP
    obtain ⟨V₁, s₁, h₁⟩ := proj_step s hP
    obtain ⟨V₂, s₂, h₂⟩ := ih h₁
    exact ⟨V₂, .step s₁ s₂, h₂⟩

/-! ## The coloured start projects from `(t A₁ ⋯ A_m) x_{m+1} ⋯ x_{m+r}` -/

theorem proj_paint {m l : Nat} (σ : Nat → VTerm) (hl : l ≤ m) :
    ∀ {V : VTerm}, Routing.vc V = true → Proj m σ V (paint l V)
  | .S, _ => .S hl
  | .var _, h => by cases h
  | .app _ _, h => .app (proj_paint σ hl (Routing.vc_app.1 h).1) (proj_paint σ hl (Routing.vc_app.1 h).2)

theorem blockAux_append : ∀ (M : LTerm) (k : Nat) (As Bs : List VTerm),
    blockAux M k (As ++ Bs) = blockAux (blockAux M k As) (k + As.length) Bs
  | _, _, [], _ => rfl
  | M, k, D :: As, Bs => by
    show blockAux (M ∙ paint k D) (k + 1) (As ++ Bs) = _
    rw [blockAux_append _ (k + 1) As Bs, Nat.add_right_comm]
    rfl

theorem proj_fired {m : Nat} (σ : Nat → VTerm) : ∀ (M : LTerm) (V : VTerm) (k : Nat)
    (As : List VTerm), Proj m σ V M → (∀ D ∈ As, Routing.vc D = true) → k + As.length ≤ m + 1 →
    Proj m σ (apps V As) (blockAux M k As)
  | _, _, _, [], h, _, _ => h
  | M, V, k, D :: As, h, hA, hk => by
    have hk' : (k + 1) + As.length ≤ m + 1 := by
      rw [Nat.add_right_comm]; exact hk
    have hkm : k ≤ m := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) hk')
    exact proj_fired σ (M ∙ paint k D) (.app V D) (k + 1) As
      (.app h (proj_paint σ hkm (hA D (List.mem_cons_self ..))))
      (fun D' hD' => hA D' (List.mem_cons_of_mem _ hD')) hk'

theorem proj_unfired {m : Nat} (σ : Nat → VTerm) : ∀ (M : LTerm) (V : VTerm) (k : Nat)
    (Bs : List VTerm), Proj m σ V M → m < k → (∀ i, σ (k + i) = Bs.getD i .S) →
    Proj m σ (vapps V (List.range' k Bs.length)) (blockAux M k Bs)
  | _, _, _, [], h, _, _ => h
  | M, V, k, B :: Bs, h, hk, hσ => by
    refine proj_unfired σ (M ∙ paint k B) (.app V (.var k)) (k + 1) Bs
      (.app h (.var hk (by rw [show σ k = B from hσ 0]))) (Nat.lt_succ_of_lt hk) ?_
    intro i
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hσ (i + 1)

/-- The data assignment of the prefix theorem: `var (k + i) ↦ B_{i+1}` (and `S` out of range). -/
def boxData (k : Nat) (Bs : List VTerm) (j : Nat) : VTerm := Bs.getD (j - k) .S

theorem proj_start {t : VTerm} {As Bs : List VTerm} (ht : Routing.vc t = true)
    (hA : ∀ D ∈ As, Routing.vc D = true) :
    Proj As.length (boxData (As.length + 1) Bs)
      (vapps (apps t As) (List.range' (As.length + 1) Bs.length)) (block t (As ++ Bs)) := by
  unfold block
  rw [blockAux_append, Nat.add_comm 1 As.length]
  refine proj_unfired _ _ _ _ Bs ?_ (Nat.lt_succ_self _) ?_
  · exact proj_fired _ _ _ 1 As (proj_paint _ (Nat.zero_le _) ht) hA
      (by rw [Nat.add_comm]; exact Nat.le_refl _)
  · intro i
    show Bs.getD (As.length + 1 + i - (As.length + 1)) .S = _
    rw [Nat.add_sub_cancel_left]

/-! ## The prefix theorem -/

/-- **Prefix theorem.**  Let `t` and `A₁, …, A_m` be closed (`m = As.length`) and `B₁, …, B_r`
    further data (`Bs`).  Colour `t A⃗ B⃗` by `block` (`t` ↦ `0`, `A_i` ↦ `i`, `B_i` ↦ `m + i`).
    Take any labelled reduction of it, at any positions, in which every contracted S leaf has
    label `≤ m` (`LStepsLe m`: no leaf of colour `> m` is ever contracted, inside a datum
    included).  Then the current term `u` projects (`Proj`) from a reduct `V` of the variable term
    `(t A₁ ⋯ A_m) x_{m+1} ⋯ x_{m+r}`: `u` is `V` with every `S` an S leaf of label `≤ m` and every
    `x_{m+i}` an intact, colour-`(m+i)` copy of `B_i`. -/
theorem prefix_proj {t : VTerm} {As Bs : List VTerm} (ht : Routing.vc t = true)
    (hA : ∀ D ∈ As, Routing.vc D = true) {u : LTerm}
    (h : LStepsLe As.length (block t (As ++ Bs)) u) :
    ∃ V, VSteps (vapps (apps t As) (List.range' (As.length + 1) Bs.length)) V ∧
      Proj As.length (boxData (As.length + 1) Bs) V u :=
  proj_steps h (proj_start ht hA)

theorem apps_vc : ∀ {t : VTerm} {As : List VTerm}, Routing.vc t = true →
    (∀ D ∈ As, Routing.vc D = true) → Routing.vc (apps t As) = true
  | _, [], ht, _ => ht
  | _, D :: As, ht, hA =>
    apps_vc (As := As) (Routing.vc_app.2 ⟨ht, hA D (List.mem_cons_self ..)⟩)
      (fun D' hD' => hA D' (List.mem_cons_of_mem _ hD'))

theorem range'_sorted : ∀ (k n : Nat), (List.range' k n).Pairwise (· ≤ ·)
  | _, 0 => .nil
  | k, n + 1 => by
    refine List.Pairwise.cons ?_ (range'_sorted (k + 1) n)
    intro y hy
    exact Nat.le_of_lt (List.mem_range'_1.1 hy).1

/-- **Prefix theorem, Routing form.**  Under the hypotheses of `prefix_proj`, the current term `u`
    projects from a variable term `V` with `erase u = V[x_{m+i} := B_i]`, `V` a reduct of
    `(t A₁ ⋯ A_m) x_{m+1} ⋯ x_{m+r}`, and at every node of `V`:
    * `Routing.Good` (clauses CP, W, Q*, E, NOB of `Routing.good_reach`), and
    * `Routing.Dom` (ORD for the sorted list `m+1, …, m+r`: every variable of `f` is `≤` some
      variable of `a`). -/
theorem prefix_good {t : VTerm} {As Bs : List VTerm} (ht : Routing.vc t = true)
    (hA : ∀ D ∈ As, Routing.vc D = true) {u : LTerm}
    (h : LStepsLe As.length (block t (As ++ Bs)) u) :
    ∃ V, Proj As.length (boxData (As.length + 1) Bs) V u ∧
      erase u = vsubst (boxData (As.length + 1) Bs) V ∧
      VSteps (vapps (apps t As) (List.range' (As.length + 1) Bs.length)) V ∧
      Routing.Nodes Routing.Good V ∧ Routing.Nodes Routing.Dom V := by
  obtain ⟨V, s, hP⟩ := prefix_proj ht hA h
  have hc := apps_vc ht hA
  refine ⟨V, hP, proj_erase hP, s, Routing.good_reach hc s, ?_⟩
  refine Routing.dom_steps s (Routing.dom_vapps _ _ (range'_sorted _ _) (Routing.dom_closed hc) ?_)
  intro n hn
  rw [Routing.vc_occ hc n] at hn
  exact absurd hn (Nat.lt_irrefl 0)

/-- **Prefix theorem, W and NOB.**  Under the hypotheses of `prefix_proj`, `u` projects from a
    reduct `V` of `(t A₁ ⋯ A_m) x_{m+1} ⋯ x_{m+r}` such that at every node `f a` of `V`:
    * (W) if `a` is not a variable, every variable of every item of `f` occurs in `a`;
    * (NOB) if `f` is a variable `x_j` and `a` is not a variable, `x_j` occurs in `a`. -/
theorem prefix_w_nob {t : VTerm} {As Bs : List VTerm} (ht : Routing.vc t = true)
    (hA : ∀ D ∈ As, Routing.vc D = true) {u : LTerm}
    (h : LStepsLe As.length (block t (As ++ Bs)) u) :
    ∃ V, Proj As.length (boxData (As.length + 1) Bs) V u ∧
      ∀ {f a : VTerm}, Routing.Sub (.app f a) V → Routing.isV a = false →
        (∀ {p : VTerm}, Routing.Item p f → ∀ n, 0 < occ n p → 0 < occ n a) ∧
        (∀ v, f = .var v → 0 < occ v a) := by
  obtain ⟨V, hP, _, _, hG, _⟩ := prefix_good ht hA h
  refine ⟨V, hP, fun hs ha => ⟨fun hp n hn => ?_, fun v hv => ?_⟩⟩
  · exact (Routing.node_of_sub hG hs).w ha n (Nat.lt_of_lt_of_le hn (Routing.item_occ hp n))
  · exact (Routing.node_of_sub hG hs).nb v hv ha

end ColourOrd
