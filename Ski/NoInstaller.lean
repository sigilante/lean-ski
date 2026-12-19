import Ski.Installer
open Term HnfS

/-!
# Goal Q, stage 7: the no-installer law at the first use of `R` (a special case)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 7).

**Proved here** (all terms in free places; `u`, `R`, `Inst`, `P`, `L` arbitrary):
* `rt_antisymm`, `rt_comp`: `Rt` is antisymmetric, and two terms on one right spine are comparable.
* `wrap_origin`: if the last argument of the end of a head run has `z ⬝ x` on its right spine, and `x`
  carries the start's last argument, then the run passes through the redex `S ⬝ y ⬝ z ⬝ x`: every node on
  the last argument's right spine is reached by the run as the redex of a wrap step (unique by determinism; not stated).
* `no_rewrap` (**no `S`-rewrap, for all time**): from `P ⬝ L` (`L ≠ S`) no head run ever gives a last
  argument with `S ⬝ (K ⬝ L)` on its right spine (for any `K`).  `Installer.no_S_rewrap` says this only for
  the step that makes the wrap; here it holds at every later time too.
* `first_use` (**the receiver of `R`**): if the head run of `Inst ⬝ nn u ⬝ R` takes at least one step before
  it first uses `R` (it reaches `S ⬝ a₁ ⬝ a₂ ⬝ R` with the original `R` last), then `a₂ = y ⬝ a₁` and the
  right spine of `a₁` holds no `S ⬝ (K ⬝ nn u)`; in particular no `J (nn u)`.
* `first_use_noW`: so for every `q` on the right spine of `a₁` and every `e`,
  `q ⬝ R ≠ hl (mus (ba e (nn u)) 0) R`: the wrap `W` is not made from `R` by any part of the receiver's (and `first_use_noW₂`: nor is `a₂ ⬝ R = W`, since that forces `a₁ = T3 ⬝ Y`, whose right spine carries `S ⬝ (S S ⬝ nn u)`; so at R's first use W is formed by NEITHER half of the redex)
  right spine.  The one remaining pair `a₂ ⬝ R` is `W` only if `a₁ = T3 ⬝ Y`, and then `Installer.orig_R_run`
  shows that the first `R`-headed term has first argument `Y ⬝ R`, not `W`.

**Not proved.**  The full law, over all copies of `R` made after its first use (the part of `a₁` off its
right spine, `a₂ ⬝ R`'s later copies, and junk run later); the case where `Inst ⬝ nn u` is already
`S ⬝ a₁ ⬝ a₂` with no step (then `Inst = S ⬝ a₁` and `a₂ = nn u`; `a₁` does not depend on `u`).  No
`Inst` is built.  No endless run.  Nothing about universality.
-/

namespace NoInstaller
open SteeredLoop (J)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)
open Launch (T3)
open ReloadKeep (Rt last hd_last)
open Installer (rt_sz sz_wrap keep_prefix two_wrap)

theorem rt_wrap_absurd {z x : Term} (h : Rt (z ⬝ x) x) : False := sz_wrap z x (rt_sz h)

theorem rt_antisymm {a b : Term} (h : Rt a b) (h' : Rt b a) : a = b := by
  cases h with
  | refl => rfl
  | app c h1 => exact (rt_wrap_absurd (h'.trans h1)).elim

theorem rt_comp : ∀ {p q L : Term}, Rt p L → Rt q L → Rt p q ∨ Rt q p
  | _, _, _, .refl _, hq => .inr hq
  | _, _, _, .app c hp, .refl _ => .inl (.app c hp)
  | _, _, _, .app _ hp, .app _ hq => rt_comp hp hq

/-- Two wraps of one argument on one right spine have the same wrapper. -/
theorem rt_same {z z' x L : Term} (h : Rt (z ⬝ x) L) (h' : Rt (z' ⬝ x) L) : z' = z := by
  rcases rt_comp h h' with e | e
  · cases e with
    | refl => rfl
    | app _ e => exact (rt_wrap_absurd e).elim
  · cases e with
    | refl => rfl
    | app _ e => exact (rt_wrap_absurd e).elim

/-- **Every node on the last argument's right spine was made by a wrap step.** -/
theorem wrap_origin : ∀ {n : Nat} {a b z x : Term}, ParityStack.Hd n a b → Rt (z ⬝ x) (last b) →
    Rt (last a) x → ∃ m y, ParityStack.Hd m a (S ⬝ y ⬝ z ⬝ x)
  | _, _, _, _, _, .refl _, hb, hx => (rt_wrap_absurd (hb.trans hx)).elim
  | _, _, _, z, x, .step h1 h2 h3, hb, hx => by
    rcases ReloadFix.step_cases h2 h1 with ⟨y', z', x', rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, _, _⟩
    · have hl1 : Rt (z' ⬝ x') (last _) := hd_last h3
      have hxb : Rt x (last _) := (Rt.app z (.refl x)).trans hb
      have go : Rt (z' ⬝ x') x → ∃ m y, ParityStack.Hd m (S ⬝ y' ⬝ z' ⬝ x') (S ⬝ y ⬝ z ⬝ x) :=
        fun e => (wrap_origin h3 hb e).elim fun m h => h.elim fun y h => ⟨m + 1, y, .step h1 h2 h⟩
      rcases rt_comp hl1 hxb with e | e
      · exact go e
      · cases e with
        | refl => exact go (.refl _)
        | app _ e =>
          have ex : x = x' := rt_antisymm e hx
          subst ex
          have ez : z' = z := rt_same hb hl1
          subst ez
          exact ⟨0, y', .refl _⟩
    · exact (wrap_origin h3 hb hx).elim fun m h => h.elim fun y h => ⟨m + 1, y, .step h1 h2 h⟩

/-- **No `S`-rewrap of the last argument, at any time.** -/
theorem no_rewrap {n : Nat} {P L b Kw : Term} (hL : L ≠ S) (h : ParityStack.Hd n (P ⬝ L) b) :
    ¬ Rt (S ⬝ (Kw ⬝ L)) (last b) := fun hb => by
  obtain ⟨m, y, hm⟩ := wrap_origin h hb (.app Kw (.refl L))
  rcases two_wrap hm with e | ⟨y', e, _⟩
  · exact hL e.symm
  · cases e

theorem nn_ne_S (u : Term) : nn u ≠ S := fun e => by cases e

/-- **The receiver of `R` at its first use** carries no `S ⬝ (K ⬝ nn u)` on its right spine. -/
theorem first_use {n : Nat} {Inst u R a₁ a₂ : Term}
    (h : ParityStack.Hd (n + 1) (Inst ⬝ nn u ⬝ R) (S ⬝ a₁ ⬝ a₂ ⬝ R)) :
    (∃ y, a₂ = y ⬝ a₁) ∧ ∀ Kw, ¬ Rt (S ⬝ (Kw ⬝ nn u)) a₁ := by
  obtain ⟨y, hy, h2⟩ := ReloadFix.hd_two (keep_prefix h)
  exact ⟨⟨y, hy⟩, fun Kw => no_rewrap (nn_ne_S u) h2⟩

/-- **No part of the receiver's right spine makes `W` from `R`.** -/
theorem first_use_noW {n : Nat} {Inst u R a₁ a₂ : Term}
    (h : ParityStack.Hd (n + 1) (Inst ⬝ nn u ⬝ R) (S ⬝ a₁ ⬝ a₂ ⬝ R)) {q : Term} (hq : Rt q a₁) (e : Term) :
    q ⬝ R ≠ hl (mus (ba e (nn u)) 0) R := fun hw => by
  rw [Installer.target] at hw
  injection hw with hw _
  subst hw
  exact (first_use h).2 (S ⬝ S) ((Rt.app S (.app T3 (.app _ (.refl _)))).trans hq)


/-- **Nor does the other half of the redex.**  At R's first use the pair `a₂ ⬝ R` is not `W` either:
`a₂ ⬝ R = W` forces `a₂ = S ⬝ (T3 ⬝ Y)`, hence `a₁ = T3 ⬝ Y`, whose right spine carries `S ⬝ (S S ⬝ nn u)`, which
`first_use` excludes. -/
theorem first_use_noW₂ {n : Nat} {Inst u R a₁ a₂ : Term}
    (h : ParityStack.Hd (n + 1) (Inst ⬝ nn u ⬝ R) (S ⬝ a₁ ⬝ a₂ ⬝ R)) (e : Term) :
    a₂ ⬝ R ≠ hl (mus (ba e (nn u)) 0) R := fun hw => by
  obtain ⟨⟨y, hy⟩, hno⟩ := first_use h
  rw [Installer.target] at hw
  injection hw with hw _
  subst hy
  injection hw with hy ha
  subst ha
  exact hno (S ⬝ S) (Rt.app T3 (.app _ (.refl _)))

end NoInstaller
