import Ski.GapInstall
open Term HnfS

/-!
# Goal Q, stage 10: the no-installer law reduced to a closure without `R`

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 10).  `N = nn u`, `Y = mus (ba e N) 0`,
`V = S ⬝ (T3 ⬝ Y)`, `W = hl Y R = V ⬝ R`.

**The invariant (over the whole term, every nesting depth).**  `Cl q₀` is the least class containing
`q₀` and closed under head runs (`Hd`) and under taking either part of a two-argument `S ⬝ a ⬝ b`.
`LN q₀ R t`: every node `q ⬝ R` anywhere in `t` (spine or argument, any copy of `R`) has `q ∈ Cl q₀`.

**Proved here** (`Inst` pure `S`; `u`, `R` atoms, `u ≠ S`, `R ≠ S`, `R ≠ u`, standing for free
variables; `e`, `b`, `rest` arbitrary):
* `ln_step`, `ln_hd`: `LN` is preserved by every head step (zero-step contacts at any depth included:
  a step `S a₁ a₂ R ↦ a₁ R (a₂ R)` makes new left neighbours `a₁`, `a₂`, the two parts of `S a₁ a₂`).
* `ln_start`: `LN (Inst ⬝ N) R (Inst ⬝ N ⬝ R)`.
* `left_of_R`: in every term reached from `Inst ⬝ N ⬝ R`, every left neighbour of a copy of `R` is in
  `Cl (Inst ⬝ N)`, a class defined by runs of `R`-free terms alone.
* `installer_needs_cl` (**the reduction**): if the head run reaches `R ⬝ W ⬝ rest` then
  `V ∈ Cl (Inst ⬝ N)`.  So `no_installer` follows from `V ∉ Cl (Inst ⬝ N)`.
* `cl_one_arg`, `installer_needs_pair`: a one-argument `S ⬝ α` enters `Cl` only as a part of a
  two-argument `S` (never by a run of ≥ 1 step), so an installer needs `S ⬝ V ⬝ b` or `S ⬝ a ⬝ V` in `Cl`.

**Not proved.**  `V ∉ Cl (Inst ⬝ N)` is NOT proved here, so `no_installer` stays open.  The earlier
results (`good_run`, `contact_good`, `gap_unbuildable`) exclude the parts of `Cl` reached through
right parts and ≥ 1-step contacts; left parts of zero-step contacts remain.  No `Inst` is built; no
endless run.  Nothing about universality.

**Scope (Wizard).**  `u`, `R` are the atoms `K`, `I` (inert under `Hd`), standing for free variables.  The result does
NOT transfer to the real reader `R = rr q t u` by substitution alone: only up to the first time the generic run puts
`R` or `u` at the head, and "copy of `R`" means a copy DESCENDED from the original `R`, not a syntactic match (a real
`R` with a pure-`S` subterm equal to itself could be rebuilt syntactically; `LN` does not track that).  Whether
`V ∉ Cl (Inst ⬝ N)` holds is open: `V` CAN be built as an argument node (by hand), but every direct route into `Cl`
is blocked by the last-argument law (by hand); `Cl` is generous, so the question may need a positional refinement.
-/

namespace NoInstallerAll
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)
open Launch (T3)
open ParityReader (hdS)

/-- `Sub a t`: `a` is a subterm (node) of `t`. -/
def Sub (a : Term) : Term → Prop
  | .app f x => a = .app f x ∨ Sub a f ∨ Sub a x
  | t => a = t

theorem sub_refl : ∀ a : Term, Sub a a
  | .app _ _ => Or.inl rfl
  | .S => rfl
  | .K => rfl
  | .I => rfl

theorem sub_l {a f x : Term} (h : Sub a f) : Sub a (f ⬝ x) := Or.inr (Or.inl h)
theorem sub_r {a f x : Term} (h : Sub a x) : Sub a (f ⬝ x) := Or.inr (Or.inr h)

theorem sub_atom {a u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (h : Sub a u) : a = u := by
  cases u with
  | app f x => exact (hu f x rfl).elim
  | S => exact h
  | K => exact h
  | I => exact h

theorem sub_pure : ∀ {a t : Term}, Sub a t → PureS t → PureS a
  | a, .app f x, h, hp => by
    rcases h with e | h | h
    · exact e ▸ hp
    · exact sub_pure h (PureS.app_inv hp).1
    · exact sub_pure h (PureS.app_inv hp).2
  | _, .S, h, hp => (show _ = _ from h) ▸ hp
  | _, .K, _, hp => (PureS.not_K hp).elim
  | _, .I, _, hp => (PureS.not_I hp).elim

/-- The closure: runs of the `R`-free prefix, and both parts of a two-argument `S`. -/
inductive Cl (q₀ : Term) : Term → Prop
  | base : Cl q₀ q₀
  | run {n : Nat} {a b : Term} : Cl q₀ a → Hd n a b → Cl q₀ b
  | left {a b : Term} : Cl q₀ (S ⬝ a ⬝ b) → Cl q₀ a
  | right {a b : Term} : Cl q₀ (S ⬝ a ⬝ b) → Cl q₀ b

/-- Every left neighbour of a copy of `R` in `t` lies in `Cl q₀`. -/
def LN (q₀ R t : Term) : Prop := ∀ q, Sub (q ⬝ R) t → Cl q₀ q

/-- **`LN` is preserved by every head step.** -/
theorem ln_step {q₀ R : Term} (hR : ∀ f x, R ≠ f ⬝ x) {t : Term} :
    ∀ {t' : Term}, hdS t = true → step? t = some t' → LN q₀ R t → LN q₀ R t' := by
  induction t with
  | S => intro t' _ hs; simp [step?] at hs
  | K => intro t' hh; simp [hdS] at hh
  | I => intro t' hh; simp [hdS] at hh
  | app f x ihf _ =>
    intro t' hh hs hL q hq
    rcases ReloadFix.step_cases hh hs with ⟨y, z, x', ht, rfl⟩ | ⟨f0, x0, f', ht, rfl, hf, h1⟩
    · cases ht
      rcases hq with e | (e | h | h) | (e | h | h)
      · injection e with _ e2; exact (hR _ _ e2).elim
      · injection e with e1 e2; subst e1; subst e2
        exact .left (hL _ (sub_refl _))
      · exact hL q (sub_l (sub_l (sub_r h)))
      · exact hL q (sub_r h)
      · injection e with e1 e2; subst e1; subst e2
        exact .right (hL _ (sub_refl _))
      · exact hL q (sub_l (sub_r h))
      · exact hL q (sub_r h)
    · cases ht
      rcases hq with e | h | h
      · injection e with e1 e2; subst e1; subst e2
        exact .run (hL _ (sub_refl _)) (.step h1 hf (.refl _))
      · exact ihf hf h1 (fun q h => hL q (sub_l h)) q h
      · exact hL q (sub_r h)

theorem ln_hd {q₀ R : Term} (hR : ∀ f x, R ≠ f ⬝ x) :
    ∀ {n : Nat} {t t' : Term}, Hd n t t' → LN q₀ R t → LN q₀ R t'
  | _, _, _, .refl _, h => h
  | _, _, _, .step h1 h2 h3, h => ln_hd hR h3 (ln_step hR h2 h1 h)

/-- At the start the only left neighbour of `R` is `Inst ⬝ N`. -/
theorem ln_start {Inst u R : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x)
    (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u) : LN (Inst ⬝ nn u) R (Inst ⬝ nn u ⬝ R) := by
  intro q hq
  rcases hq with e | (e | h | h) | h
  · injection e with e1 _; subst e1; exact .base
  · injection e with _ e2; exact (hR _ _ e2).elim
  · exact (GapInstall.not_pure_u hR hRS (PureS.app_inv (sub_pure h hP)).2).elim
  · rcases h with e | (e | h | h) | h
    · injection e with _ e2; exact (hRu e2).elim
    · injection e with _ e2; exact (hRS e2).elim
    · exact (show q ⬝ R = S from h) |> fun e => by cases e
    · exact (show q ⬝ R = S from h) |> fun e => by cases e
    · exact (hu q R (sub_atom hu h).symm).elim
  · exact (hR q R (sub_atom hR h).symm).elim

/-- **Every left neighbour of a copy of `R`, at every time, lies in `Cl (Inst ⬝ N)`.** -/
theorem left_of_R {n : Nat} {Inst u R b q : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x)
    (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u) (h : Hd n (Inst ⬝ nn u ⬝ R) b)
    (hq : Sub (q ⬝ R) b) : Cl (Inst ⬝ nn u) q :=
  ln_hd hR h (ln_start hP hu hR hRS hRu) q hq

/-- **The reduction**: an installer puts `V = S ⬝ (T3 ⬝ Y)` into `Cl (Inst ⬝ N)`. -/
theorem installer_needs_cl {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (h : Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest)) :
    Cl (Inst ⬝ nn u) (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) :=
  left_of_R hP hu hR hRS hRu h (sub_l (sub_r (sub_refl (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0) ⬝ R))))


/-- A one-argument `S ⬝ α` enters `Cl` only as a part of a two-argument `S` (or as `q₀`). -/
theorem cl_one_arg {q₀ α : Term} (h : Cl q₀ (S ⬝ α)) :
    S ⬝ α = q₀ ∨ (∃ b, Cl q₀ (S ⬝ (S ⬝ α) ⬝ b)) ∨ ∃ a, Cl q₀ (S ⬝ a ⬝ (S ⬝ α)) := by
  generalize ht : S ⬝ α = t at h
  induction h with
  | base => exact .inl rfl
  | run h1 h2 ih =>
    cases h2 with
    | refl => exact ih ht
    | step h3 h4 h5 => exact (((ReloadFix.hd_not_short (.step h3 h4 h5)).2 α) ht.symm).elim
  | left h1 _ => subst ht; exact .inr (.inl ⟨_, h1⟩)
  | right h1 _ => subst ht; exact .inr (.inr ⟨_, h1⟩)

/-- So an installer needs `S ⬝ V ⬝ b` or `S ⬝ a ⬝ V` in `Cl (Inst ⬝ N)`. -/
theorem installer_needs_pair {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (h : Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest)) :
    (∃ b, Cl (Inst ⬝ nn u) (S ⬝ (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0)) ⬝ b)) ∨
    ∃ a, Cl (Inst ⬝ nn u) (S ⬝ a ⬝ (S ⬝ (T3 ⬝ mus (ba e (nn u)) 0))) := by
  rcases cl_one_arg (installer_needs_cl hP hu hR hRS hRu h) with e0 | h1 | h1
  · injection e0 with _ e1
    injection e1 with e2
    cases e2
  · exact .inl h1
  · exact .inr h1

end NoInstallerAll
