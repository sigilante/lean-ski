import Ski.NoInstaller
open Term HnfS

/-!
# Goal Q, stage 8: the no-installer law past R's first use (partial), and the zero-step case

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 8).  `N = nn u = S ⬝ S ⬝ u`, `W = hl (mus (ba e N) 0) R`.

**Proved here** (real terms; `u` an atom where stated, standing for a free variable):
* `zero_step` (**zero-step case**): if `Inst ⬝ N = S ⬝ a₁ ⬝ a₂` then `Inst = S ⬝ a₁`, `a₂ = N`, `a₂ ⬝ R ≠ W`, and,
  when `sz Inst ≤ sz u` (so `a₁` cannot contain `u`), `q ⬝ R ≠ W` for every `q` smaller than `Inst`, in
  particular every node of `a₁`'s right spine (`zero_step_spine`).
* `wrap_origin'`: `NoInstaller.wrap_origin` with the rest of the run.  `two_wrap_any` (**two-wrap law at any time**):
  if `X` is a wrap of the start's last argument (`Rt (last a) X`) and `Z ⬝ (K ⬝ X)` lies on the end's last
  argument's right spine, then `Z = X` or `Z = y ⬝ a'` with `X` on `a'`'s right spine.  `no_S_wrap_any`: so
  `S ⬝ (K ⬝ X)` never lies there (`X ≠ S`).
* `Good u q`: every node `Z ⬝ (K ⬝ N)` on `q`'s right spine has `Z = N`, `Z = u`, or `Z = y ⬝ a'` with `N` on
  `a'`'s right spine.  `good_run` (**closure**): if `Good u q₀` then `Good u (last b)` for every head run
  `q₀ ↠ b` (`u` not an application).  `good_start`: `Good u (Inst ⬝ N)` for every `Inst`.  `good_noW`:
  `Good u q → q ⬝ R ≠ W` (`u ≠ S`).
* `contact_good`: at a contact `S ⬝ α ⬝ β` reached in ≥ 1 step from a `Good` prefix, `α` and `β` are `Good`, so
  neither new pair `α ⬝ R`, `β ⬝ R` is `W`.  `first_use_good` (all `Inst`), `second_use_noW` (the next contact on
  the main line after R's first use, when the receiver runs ≥ 1 step).
* `gap_run` (kernel-checked datum): from the zero-step contact `S ⬝ α ⬝ β ⬝ R` with
  `α = S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (T3 ⬝ Y))`, ten head steps reach `R ⬝ W ⬝ …`.

**Not proved (exactly what is left).**  The left part `α` of a ZERO-step contact (a prefix that is already
`S ⬝ α ⬝ β` when `R` becomes its third argument) is off the right spine, and `Good` says nothing about it;
`α ⬝ R` becomes the new head prefix.  `gap_run` shows this gap is real: the full law needs that no such `α`
of the shape above (more generally, of the `S ⬝ y ⬝ (… S ⬝ (T3 ⬝ Y))` family) ever arises, e.g. as the left
part of the first-use receiver `a₁ = S ⬝ α ⬝ β`.  So `no_installer` is NOT proved.  No `Inst` is built.
Nothing about universality.
-/

namespace NoInstallerLate
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open FirstReader (hl)
open Launch (T3)
open ReloadKeep (Rt last hd_last hd_two_last)
open Installer (rt_sz sz_wrap keep_prefix two_wrap hd_zero)
open TransferLoop (sz sz_pos)
open NoInstaller (rt_comp)

theorem rt_last : ∀ t : Term, Rt (last t) t
  | .app f x => .app f (.refl x)
  | .S => .refl _
  | .K => .refl _
  | .I => .refl _

theorem sz_u_lt (u : Term) : sz u < sz (nn u) := by
  have := sz_pos (S ⬝ S)
  show sz u < sz (S ⬝ S) + sz u
  omega

/-- `nn u` lies on the right spine of `W`'s left part. -/
theorem rt_W (e u : Term) : Rt (S ⬝ (S ⬝ S ⬝ nn u))
    (S ⬝ (T3 ⬝ (S ⬝ (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ nn u))))) :=
  .app S (.app T3 (.app _ (.refl _)))

theorem rt_N (e u : Term) : Rt (nn u)
    (S ⬝ (T3 ⬝ (S ⬝ (S ⬝ (SteeredLoop.J e ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ u)))))) :=
  (Rt.app S (.app (S ⬝ S) (.refl _))).trans (rt_W e u)

/-! ## (1) The zero-step case -/

theorem zero_step {Inst u a₁ a₂ : Term} (h : Inst ⬝ nn u = S ⬝ a₁ ⬝ a₂) (e R : Term) :
    Inst = S ⬝ a₁ ∧ a₂ = nn u ∧ a₂ ⬝ R ≠ hl (mus (ba e (nn u)) 0) R ∧
    (sz Inst ≤ sz u → ∀ q, sz q < sz Inst → q ⬝ R ≠ hl (mus (ba e (nn u)) 0) R) := by
  injection h with h1 h2
  subst h2
  refine ⟨h1, rfl, fun hw => ?_, fun hu q hq hw => ?_⟩
  · rw [Installer.target] at hw
    injection hw with hw _
    injection hw with hw _
    cases hw
  · rw [Installer.target] at hw
    injection hw with hw _
    subst hw
    have h3 := rt_sz (rt_N e u)
    have h4 := sz_u_lt u
    omega

theorem zero_step_spine {Inst u a₁ a₂ : Term} (h : Inst ⬝ nn u = S ⬝ a₁ ⬝ a₂) (hu : sz Inst ≤ sz u)
    (e R : Term) {q : Term} (hq : Rt q a₁) : q ⬝ R ≠ hl (mus (ba e (nn u)) 0) R := by
  obtain ⟨h1, -, -, h4⟩ := zero_step h e R
  refine h4 hu q ?_
  have := rt_sz hq
  have := sz_pos S
  rw [h1]
  show sz q < sz S + sz a₁
  omega

/-! ## (2) The two-wrap law at any time -/

/-- `NoInstaller.wrap_origin`, with the rest of the run. -/
theorem wrap_origin' : ∀ {n : Nat} {a b z x : Term}, Hd n a b → Rt (z ⬝ x) (last b) →
    Rt (last a) x → ∃ m k y, Hd m a (S ⬝ y ⬝ z ⬝ x) ∧ Hd k (S ⬝ y ⬝ z ⬝ x) b
  | _, _, _, _, _, .refl _, hb, hx => (NoInstaller.rt_wrap_absurd (hb.trans hx)).elim
  | _, _, _, z, x, .step h1 h2 h3, hb, hx => by
    rcases ReloadFix.step_cases h2 h1 with ⟨y', z', x', rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, _, _⟩
    · have hl1 : Rt (z' ⬝ x') (last _) := hd_last h3
      have hxb : Rt x (last _) := (Rt.app z (.refl x)).trans hb
      have go : Rt (z' ⬝ x') x → ∃ m k y, Hd m (S ⬝ y' ⬝ z' ⬝ x') (S ⬝ y ⬝ z ⬝ x) ∧
          Hd k (S ⬝ y ⬝ z ⬝ x) _ := fun e => by
        obtain ⟨m, k, y, h, h'⟩ := wrap_origin' h3 hb e
        exact ⟨m + 1, k, y, .step h1 h2 h, h'⟩
      rcases rt_comp hl1 hxb with e | e
      · exact go e
      · cases e with
        | refl => exact go (.refl _)
        | app _ e =>
          have ex : x = x' := NoInstaller.rt_antisymm e hx
          subst ex
          have ez : z' = z := NoInstaller.rt_same hb hl1
          subst ez
          exact ⟨0, _, y', .refl _, .step h1 h2 h3⟩
    · obtain ⟨m, k, y, h, h'⟩ := wrap_origin' h3 hb hx
      exact ⟨m + 1, k, y, .step h1 h2 h, h'⟩

/-- **The two-wrap law, at any time, for any wrap `X` of the start's last argument.** -/
theorem two_wrap_any {n : Nat} {a b X Kw Z : Term} (h : Hd n a b) (hX : Rt (last a) X)
    (hb : Rt (Z ⬝ (Kw ⬝ X)) (last b)) : Z = X ∨ ∃ y a', Z = y ⬝ a' ∧ Rt X a' := by
  obtain ⟨_, _, y, h1, _⟩ := wrap_origin' h hb (.app Kw hX)
  obtain ⟨_, _, _, _, h4⟩ := wrap_origin' h1 (.refl (Kw ⬝ X)) hX
  rcases two_wrap h4 with e | ⟨y'', e, hr⟩
  · exact .inl e
  · exact .inr ⟨y'', y, e, hr⟩

theorem no_S_wrap_any {n : Nat} {a b X Kw : Term} (h : Hd n a b) (hX : Rt (last a) X) (hS : X ≠ S) :
    ¬ Rt (S ⬝ (Kw ⬝ X)) (last b) := fun hb => by
  rcases two_wrap_any h hX hb with e | ⟨_, _, e, _⟩
  · exact hS e.symm
  · cases e

/-! ## (3) A class of receivers closed under head runs -/

/-- Allowed second wrappers `Z` of `nn u`. -/
def CX (u Z : Term) : Prop := Z = nn u ∨ Z = u ∨ ∃ y a', Z = y ⬝ a' ∧ Rt (nn u) a'

/-- Every node `Z ⬝ (Kw ⬝ nn u)` on `q`'s right spine has an allowed `Z`. -/
def Good (u q : Term) : Prop := ∀ Z Kw, Rt (Z ⬝ (Kw ⬝ nn u)) q → CX u Z

theorem Good.mono {u q q' : Term} (hg : Good u q) (h : Rt q' q) : Good u q' :=
  fun Z Kw hz => hg Z Kw (hz.trans h)

theorem cx_of_rt {u Z : Term} (h : Rt (nn u) Z) : CX u Z := by
  cases h with
  | refl => exact .inl rfl
  | app c h => exact .inr (.inr ⟨c, _, rfl, h⟩)

theorem hd_atom {t b : Term} {m : Nat} (ht : ∀ f x, t ≠ f ⬝ x) (h : Hd (m + 1) t b) : False := by
  cases h with
  | step h1 _ _ =>
    cases t with
    | app f x => exact ht f x rfl
    | S => simp [step?] at h1
    | K => simp [step?] at h1
    | I => simp [step?] at h1

theorem hd_nn {u b : Term} {m : Nat} (h : Hd (m + 1) (nn u) b) : False := by
  cases h with
  | step h1 _ _ => simp [step?, nn] at h1

/-- **Closure**: a `Good` start gives a `Good` last argument at every time. -/
theorem good_run {u q₀ b : Term} {n : Nat} (hu : ∀ f x, u ≠ f ⬝ x) (hg : Good u q₀) (h : Hd n q₀ b) :
    Good u (last b) := by
  intro Z Kw hb
  rcases rt_comp hb (hd_last h) with e | e
  · exact hg Z Kw (e.trans (rt_last q₀))
  · generalize hL : last q₀ = L at e
    cases e with
    | refl => exact hg Z Kw (hL ▸ rt_last q₀)
    | app _ e2 =>
      cases e2 with
      | app _ e3 =>
        rcases two_wrap_any h (by rw [hL]; exact e3) hb with e | ⟨y, a', e, hr⟩
        · exact .inl e
        · exact .inr (.inr ⟨y, a', e, hr⟩)
      | refl =>
        obtain ⟨m, _, y₁, h1, _⟩ := wrap_origin' h hb (by rw [hL]; exact .refl _)
        cases q₀ with
        | app P x =>
          change x = _ at hL
          subst hL
          have hP : CX u P := hg P Kw (.refl _)
          have h2 := keep_prefix h1
          cases m with
          | zero =>
            have e := hd_zero h2
            subst e
            rcases hP with e | e | ⟨y, a', e, hr⟩
            · change S ⬝ y₁ ⬝ Z = S ⬝ S ⬝ u at e
              injection e with _ e2
              exact .inr (.inl e2)
            · exact (hu _ _ e.symm).elim
            · injection e with _ e2
              subst e2
              exact cx_of_rt hr
          | succ m =>
            obtain ⟨y, hy, _⟩ := ReloadFix.hd_two h2
            have hr1 := hd_two_last h2
            rcases hP with e | e | ⟨y', a', e, hr⟩
            · subst e; exact (hd_nn h2).elim
            · subst e; exact (hd_atom hu h2).elim
            · subst e; exact .inr (.inr ⟨y, y₁, hy, hr.trans hr1⟩)
        | S => cases hL
        | K => cases hL
        | I => cases hL

theorem good_start (Inst u : Term) : Good u (Inst ⬝ nn u) := fun Z Kw hz => by
  exfalso
  generalize hq : Inst ⬝ nn u = q at hz
  cases hz with
  | refl =>
    injection hq with _ h2
    exact sz_wrap Kw (nn u) (Nat.le_of_eq (congrArg sz h2).symm)
  | app c e =>
    injection hq with _ h2
    subst h2
    exact sz_wrap Kw (nn u) (Nat.le_trans (rt_sz (Rt.app Z (.refl (Kw ⬝ nn u)))) (rt_sz e))

theorem good_noW {u q : Term} (hS : u ≠ S) (hg : Good u q) (e R : Term) :
    q ⬝ R ≠ hl (mus (ba e (nn u)) 0) R := fun hw => by
  rw [Installer.target] at hw
  injection hw with hw _
  subst hw
  rcases hg S (S ⬝ S) (rt_W e u) with h | h | ⟨_, _, h, _⟩
  · simp [nn] at h
  · exact hS h.symm
  · cases h

/-! ## (4) Contacts -/

/-- **At a contact reached in ≥ 1 step from a `Good` prefix both receivers are `Good`.** -/
theorem contact_good {m : Nat} {u q₀ α β : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hg : Good u q₀)
    (h : Hd (m + 1) q₀ (S ⬝ α ⬝ β)) : Good u α ∧ Good u β := by
  have hb : Good u β := good_run hu hg h
  obtain ⟨y, hy, _⟩ := ReloadFix.hd_two h
  exact ⟨hb.mono (by rw [hy]; exact .app y (.refl α)), hb⟩

/-- At a zero-step contact only the second receiver is controlled. -/
theorem contact_zero {u α β : Term} (hg : Good u (S ⬝ α ⬝ β)) : Good u β := hg.mono (.app _ (.refl _))

/-- R's first use, for every `Inst`: both receivers are `Good`. -/
theorem first_use_good {n : Nat} {Inst u R a₁ a₂ : Term} (hu : ∀ f x, u ≠ f ⬝ x)
    (h : Hd (n + 1) (Inst ⬝ nn u ⬝ R) (S ⬝ a₁ ⬝ a₂ ⬝ R)) : Good u a₁ ∧ Good u a₂ :=
  contact_good hu (good_start Inst u) (keep_prefix h)

/-- **The next contact on the main line** (receiver `a₁` runs ≥ 1 step): neither new pair is `W`. -/
theorem second_use_noW {n k : Nat} {Inst u R a₁ a₂ α β : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (h : Hd (n + 1) (Inst ⬝ nn u ⬝ R) (S ⬝ a₁ ⬝ a₂ ⬝ R))
    (h' : Hd (k + 1) (a₁ ⬝ R ⬝ (a₂ ⬝ R)) (S ⬝ α ⬝ β ⬝ R ⬝ (a₂ ⬝ R))) (e : Term) :
    α ⬝ R ≠ hl (mus (ba e (nn u)) 0) R ∧ β ⬝ R ≠ hl (mus (ba e (nn u)) 0) R := by
  have hc := contact_good hu (first_use_good hu h).1 (keep_prefix (keep_prefix h'))
  exact ⟨good_noW hS hc.1 e R, good_noW hS hc.2 e R⟩

/-- **The gap is real** (datum): a zero-step contact whose left part is `S (S (S S S)) (S (T3 Y))` reaches
`R ⬝ hl Y R ⬝ …` in ten head steps (with `Y = mus (ba e (nn u)) 0`, `hl Y R = W`). -/
theorem gap_run (Y R β : Term) : Hd 10 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (T3 ⬝ Y))) ⬝ β ⬝ R)
    (R ⬝ hl Y R ⬝ (Y ⬝ (R ⬝ hl Y R)) ⬝ (R ⬝ (R ⬝ hl Y R)) ⬝
      (Y ⬝ (R ⬝ hl Y R) ⬝ (R ⬝ hl Y R ⬝ (Y ⬝ (R ⬝ hl Y R))) ⬝ (R ⬝ (R ⬝ hl Y R))) ⬝
      (S ⬝ hl Y R ⬝ (R ⬝ hl Y R)) ⬝ (β ⬝ R)) := .of_runH rfl

end NoInstallerLate
