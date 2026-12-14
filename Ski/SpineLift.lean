import Ski.Race
import Ski.Ncfp
import Ski.ArrNotRegular
open Term

/-!
# Endlessness at a node below head normal forms lifts to the whole term

**Paths.**  `Child u x`: `x` is an argument of the weak head normal form `u`, one of `S x`, `S x y`, `K x`
(`x` or `y`).  `Below t v`: `v` is reached from `t` by finitely many rounds of "run the head reduction
(`Steps`) to a term `u`, then take an argument `x` of `u` with `Child u x`".  `Below t t` is the empty path.
The head reduction is the library's `Step` (normal order); the terms need not be pure `S`.

**The lift.**
* `normalizing_below`: if `Below t v` and `t` has a normal form (`Ncfp.Normalizing`: some sequence of weak
  contractions, anywhere in the term, ends in a term with no weak contraction), then so does `v`.  By
  Church–Rosser (`Ncfp.wsteps_to_normal`) a head reduct of `t` reduces to the same normal form, and a weak
  reduct of `S x`, `S x y` or `K x` keeps its head and arity, with reducts of the arguments in place
  (`wsteps_S1`, `wsteps_S2`, `wsteps_K1`).
* `not_normalizing_endless`: a term whose head run is endless through `S`-headed terms (`Race.Endless`) has no normal form (a normal
  term is a weak head normal form; `eval_back`, then determinism of the head run).
* `lift`: if `Below t v` and `Race.Endless v`, then `t` has no normal form.  `no_normal_reduct`: the same,
  as "no weak reduct of `t` is normal", i.e. no reduction sequence from `t`, in any order, ends in a
  normal term.

**The checker.**  A path certificate is a list of pairs `(n, i)`: `n` head steps (`iter n`), then argument `i`
(`child?`: `0` is `x` in `S x`, `K x`, `S x y`; `1` is `y` in `S x y`).  `follow` runs it (`follow_sound`:
it yields a node `v` with `Below t v`).  `checkPath node p t` is `true` iff the path runs and the node test
`node` accepts its end; `checkPath_sound`: if every term accepted by `node` has an endless head run, a
`true` answer means `t` has no normal form.  A node test proved sound for `Endless` can be plugged in.

**An instance.**  `botB v`: `v` is pure `S` and its block fold is `36` (`HnfS.fold`), so `v` has no head
normal form (`HnfS.no_hnf_of_bot`) and its head run is endless (`ArrNotRegular.endless`, `botB_endless`).
`census_no_nf`: `S (S (S S)) (S (S S)) (S S) S` has no normal form, by the path `[(6, 1)]`: after `6` head
steps it is `S x y`, and `y` passes `botB`.  The check is by `decide`.

**What is not claimed.**  `t` itself need not diverge: for a non-empty path it has a weak head normal form
(`Diverges` is not concluded and is false in general).  Nothing is said about strong normalization beyond
"no normal form", nor about any Böhm-tree or infinite-normal-form semantics, nor about which argument
paths the census lists; the instance checks one path of one term.  `Child` covers only the arguments of
weak head normal forms; descent into an argument of a term that still has a head redex is not covered
(with `K` it would be unsound).
-/

namespace SpineLift
open Ncfp (Normal Normalizing)
open Race (Endless)

/-! ## Weak reducts of weak head normal forms -/

theorem wstep_S1 {x w : Term} (h : WStep (S ⬝ x) w) : ∃ x', w = S ⬝ x' ∧ WStep x x' := by
  cases h with
  | left _ h => cases h
  | right _ h => exact ⟨_, rfl, h⟩

theorem wstep_K1 {x w : Term} (h : WStep (K ⬝ x) w) : ∃ x', w = K ⬝ x' ∧ WStep x x' := by
  cases h with
  | left _ h => cases h
  | right _ h => exact ⟨_, rfl, h⟩

theorem wstep_S2 {x y w : Term} (h : WStep (S ⬝ x ⬝ y) w) :
    ∃ x' y', w = S ⬝ x' ⬝ y' ∧ WSteps x x' ∧ WSteps y y' := by
  cases h with
  | left _ h =>
    obtain ⟨x', e, h⟩ := wstep_S1 h
    exact ⟨x', y, by rw [e], .single h, .refl y⟩
  | right _ h => exact ⟨x, _, rfl, .refl x, .single h⟩

theorem wsteps_S1 {x w : Term} (h : WSteps (S ⬝ x) w) : ∃ x', w = S ⬝ x' ∧ WSteps x x' := by
  generalize e : S ⬝ x = t at h
  induction h generalizing x with
  | refl => exact ⟨x, e.symm, .refl x⟩
  | step h _ ih =>
    subst e
    obtain ⟨x₁, e₁, h₁⟩ := wstep_S1 h
    obtain ⟨x', e', h'⟩ := ih e₁.symm
    exact ⟨x', e', .step h₁ h'⟩

theorem wsteps_K1 {x w : Term} (h : WSteps (K ⬝ x) w) : ∃ x', w = K ⬝ x' ∧ WSteps x x' := by
  generalize e : K ⬝ x = t at h
  induction h generalizing x with
  | refl => exact ⟨x, e.symm, .refl x⟩
  | step h _ ih =>
    subst e
    obtain ⟨x₁, e₁, h₁⟩ := wstep_K1 h
    obtain ⟨x', e', h'⟩ := ih e₁.symm
    exact ⟨x', e', .step h₁ h'⟩

theorem wsteps_S2 {x y w : Term} (h : WSteps (S ⬝ x ⬝ y) w) :
    ∃ x' y', w = S ⬝ x' ⬝ y' ∧ WSteps x x' ∧ WSteps y y' := by
  generalize e : S ⬝ x ⬝ y = t at h
  induction h generalizing x y with
  | refl => exact ⟨x, y, e.symm, .refl x, .refl y⟩
  | step h _ ih =>
    subst e
    obtain ⟨x₁, y₁, e₁, hx₁, hy₁⟩ := wstep_S2 h
    obtain ⟨x', y', e', hx, hy⟩ := ih e₁.symm
    exact ⟨x', y', e', hx₁.trans hx, hy₁.trans hy⟩

theorem normal_left {f x : Term} (h : Normal (f ⬝ x)) : Normal f := fun _ s => h _ (.left x s)
theorem normal_right {f x : Term} (h : Normal (f ⬝ x)) : Normal x := fun _ s => h _ (.right f s)

/-! ## Paths -/

/-- `x` is an argument of the weak head normal form `u`. -/
inductive Child : Term → Term → Prop
  | s1 (x : Term) : Child (S ⬝ x) x
  | s2l (x y : Term) : Child (S ⬝ x ⬝ y) x
  | s2r (x y : Term) : Child (S ⬝ x ⬝ y) y
  | k1 (x : Term) : Child (K ⬝ x) x

/-- `v` is reached from `t` by rounds of a head run to a weak head normal form and a choice of argument. -/
inductive Below : Term → Term → Prop
  | here (t : Term) : Below t t
  | down {t u x v : Term} : Steps t u → Child u x → Below x v → Below t v

theorem Child.normalizing {u x : Term} (c : Child u x) (h : Normalizing u) : Normalizing x := by
  obtain ⟨n, hn, nf⟩ := h
  cases c with
  | s1 x =>
    obtain ⟨x', e, hx⟩ := wsteps_S1 hn
    subst e
    exact ⟨x', hx, normal_right nf⟩
  | s2l x y =>
    obtain ⟨x', y', e, hx, _⟩ := wsteps_S2 hn
    subst e
    exact ⟨x', hx, normal_right (normal_left nf)⟩
  | s2r x y =>
    obtain ⟨x', y', e, _, hy⟩ := wsteps_S2 hn
    subst e
    exact ⟨y', hy, normal_right nf⟩
  | k1 x =>
    obtain ⟨x', e, hx⟩ := wsteps_K1 hn
    subst e
    exact ⟨x', hx, normal_right nf⟩

theorem normalizing_steps {t u : Term} (h : Steps t u) (ht : Normalizing t) : Normalizing u := by
  obtain ⟨n, hn, nf⟩ := ht
  exact ⟨n, Ncfp.wsteps_to_normal h.weak hn nf, nf⟩

/-- **A normal form above gives one below.** -/
theorem normalizing_below {t v : Term} (h : Below t v) (ht : Normalizing t) : Normalizing v := by
  induction h with
  | here => exact ht
  | down hs c _ ih => exact ih (c.normalizing (normalizing_steps hs ht))

/-! ## Endless head runs have no normal form -/

theorem endless_step {t t' : Term} (h : Endless t) (hs : Step t t') : Endless t' := by
  intro j
  obtain ⟨w, hw, hd⟩ := h (j + 1)
  simp only [_root_.iter, step?_complete hs, Option.bind_some] at hw
  exact ⟨w, hw, hd⟩

theorem endless_not_whnf {t : Term} (h : Endless t) (hw : Whnf t) : False := by
  obtain ⟨w, hw', _⟩ := h 1
  simp [_root_.iter, whnf_iff_step?_none.1 hw] at hw'

theorem endless_not_steps {t u : Term} (h : Endless t) (hs : Steps t u) (hu : Whnf u) : False := by
  induction hs with
  | refl => exact endless_not_whnf h hu
  | step s _ ih => exact ih (endless_step h s) hu

theorem normal_whnf {n : Term} (h : Normal n) : Whnf n := by
  cases progress n with
  | inl hw => exact hw
  | inr hs =>
    obtain ⟨u, s⟩ := hs
    exact absurd s.weak (h u)

/-- **An endless head run through `S`-headed terms means no normal form.** -/
theorem not_normalizing_endless {t : Term} (h : Endless t) : ¬ Normalizing t := by
  intro ⟨n, hn, nf⟩
  obtain ⟨v, ⟨hs, hv⟩, _⟩ := eval_back hn ⟨.refl n, normal_whnf nf⟩
  exact endless_not_steps h hs hv

/-! ## The lift -/

/-- **The lift.**  An endless head run through `S`-headed terms at a node below head normal forms: the whole term has no normal form. -/
theorem lift {t v : Term} (h : Below t v) (hv : Endless v) : ¬ Normalizing t :=
  fun ht => not_normalizing_endless hv (normalizing_below h ht)

/-- The same: no weak reduct of `t` is normal. -/
theorem no_normal_reduct {t v : Term} (h : Below t v) (hv : Endless v) : ∀ u, WSteps t u → ¬ Normal u :=
  fun u hu nu => lift h hv ⟨u, hu, nu⟩

/-! ## The checker -/

/-- Argument `i` of a weak head normal form `S x`, `S x y`, `K x`. -/
def child? : Term → Nat → Option Term
  | S ⬝ x, 0 => some x
  | S ⬝ x ⬝ _, 0 => some x
  | S ⬝ _ ⬝ y, 1 => some y
  | K ⬝ x, 0 => some x
  | _, _ => none

theorem child?_sound {u x : Term} : ∀ {i : Nat}, child? u i = some x → Child u x := by
  intro i h
  match u, i, h with
  | S ⬝ _, 0, h => cases h; exact .s1 _
  | S ⬝ _ ⬝ _, 0, h => cases h; exact .s2l _ _
  | S ⬝ _ ⬝ _, 1, h => cases h; exact .s2r _ _
  | K ⬝ _, 0, h => cases h; exact .k1 _

/-- Run a path certificate: `n` head steps, then argument `i`, for each pair `(n, i)`. -/
def follow : List (Nat × Nat) → Term → Option Term
  | [], t => some t
  | (n, i) :: p, t => (_root_.iter n t).bind fun u => (child? u i).bind (follow p)

theorem follow_sound : ∀ {p : List (Nat × Nat)} {t v : Term}, follow p t = some v → Below t v
  | [], t, v, h => by cases h; exact .here t
  | (n, i) :: p, t, v, h => by
    simp only [follow] at h
    cases hu : _root_.iter n t with
    | none => simp [hu] at h
    | some u =>
      simp only [hu, Option.bind_some] at h
      cases hx : child? u i with
      | none => simp [hx] at h
      | some x =>
        simp only [hx, Option.bind_some] at h
        exact .down (iter_sound hu) (child?_sound hx) (follow_sound h)

/-- The path runs and the node test accepts its end. -/
def checkPath (node : Term → Bool) (p : List (Nat × Nat)) (t : Term) : Bool :=
  match follow p t with
  | some v => node v
  | none => false

/-- **Soundness of the checker.** -/
theorem checkPath_sound {node : Term → Bool} (hnode : ∀ v, node v = true → Endless v)
    {p : List (Nat × Nat)} {t : Term} (h : checkPath node p t = true) : ¬ Normalizing t := by
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    exact lift (follow_sound hv) (hnode v h)

/-! ## A node test without a round certificate, and an instance -/

/-- Pure `S`, with block fold `36`. -/
def botB (v : Term) : Bool := Tower.pureB v && HnfS.fold v == 36

theorem botB_endless {v : Term} (h : botB v = true) : Endless v := by
  simp only [botB, Bool.and_eq_true, beq_iff_eq] at h
  have hp := Tower.pureB_sound h.1
  have hn := HnfS.no_hnf_of_bot hp h.2
  intro j
  obtain ⟨w, hw, _, _⟩ := ArrNotRegular.endless hp hn (j + 1)
  exact hw.iter.2 j (Nat.lt_succ_self j)

/-- A census term with its ω-spine below the root. -/
def census : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

theorem census_check : checkPath botB [(6, 1)] census = true := by decide +kernel

/-- **The instance**: `S (S (S S)) (S (S S)) (S S) S` has no normal form. -/
theorem census_no_nf : ¬ Normalizing census := checkPath_sound (fun _ => botB_endless) census_check

end SpineLift
