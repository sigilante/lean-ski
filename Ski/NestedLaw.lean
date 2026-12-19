import Ski.ClosureGrammar
open Term HnfS

/-!
# Goal Q, stage 13: a hereditary `Good` kept by both parts; `Nested` reduced to one root shape

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 13).  `N = nn u`, `V = S (T3 Y)`.

**The invariant.**  `HG u t` (hereditarily good): `Good u t`, and for every `S ⬝ c` and every
`S ⬝ c ⬝ d` on `t`'s right spine, `HG u c`.

**Proved here** (`u` an atom other than `S`; `Inst` pure; `R` an atom, `R ≠ S`, `R ≠ u`):
* `hg_pure`, `hg_start`: pure terms and `Inst ⬝ N` are `HG`.  `HG.mono`: kept on the right spine.
* `hg_left`, `hg_right`: BOTH parts of a two-argument `S ⬝ a ⬝ b` inherit `HG` (what `Good` lacks).
* `hg_step`, `hg_hd`: `HG` is kept by every head step and run, EXCEPT a root step from exactly
  `S ⬝ y ⬝ (S ⬝ c) ⬝ x` with `c` not `HG` (the only step that puts a new `S ⬝ c ⬝ d` on the spine with
  an unchecked `c`).
* `cl_hg`: if every member of `Cl (Inst ⬝ N)` of the shape `S ⬝ y ⬝ (S ⬝ c) ⬝ x` has `HG u c` (`MidOK`),
  every member of `Cl (Inst ⬝ N)` is `HG`.  Hence `no_nested_of_mid` (`¬ Nested`) and
  `no_installer_of_mid` (no head run `Inst ⬝ N ⬝ R ↠ R ⬝ W ⬝ rest`).

**Not proved.**  `MidOK` itself, so neither `¬ Nested` nor `no_installer` is proved outright.  By hand
(not mechanized): a `Mid` member reached by a root step has `c` on the previous last argument (covered
by `HG`); the open cases are (i) a prefix chain `S S S c x ↦ S c (S c) x`, regressing through prefixes whose
last argument is `S`; (also open, Wizard: (ii) a Mid member entering Cl as a PART, via Cl.left/Cl.right of some S A B with A or B of the form S y (S c) x — its middle c is not on the parent's spine, so the parent's HG does not cover it.)
No witness is built.  Nothing about universality.
-/

namespace NestedLaw
open ParityStack (Hd)
open SameCopy (ba nn)
open MuPair (mus)
open Launch (T3)
open FirstReader (hl)
open ParityReader (hdS)
open ReloadKeep (Rt)
open NoInstallerAll (Cl)
open NoInstallerLate (Good)
open ClosureV (rt_inv)
open ClosureGrammar (Nested)

/-- Hereditarily good. -/
inductive HG (u : Term) : Term → Prop
  | mk {t : Term} : Good u t → (∀ c, Rt (S ⬝ c) t → HG u c) →
      (∀ c d, Rt (S ⬝ c ⬝ d) t → HG u c) → HG u t

theorem HG.good {u t : Term} : HG u t → Good u t | .mk h _ _ => h
theorem HG.one {u t c : Term} : HG u t → Rt (S ⬝ c) t → HG u c | .mk _ h _ => h c
theorem HG.two {u t c d : Term} : HG u t → Rt (S ⬝ c ⬝ d) t → HG u c | .mk _ _ h => h c d

theorem HG.mono {u t t' : Term} (h : HG u t) (r : Rt t' t) : HG u t' :=
  .mk (h.good.mono r) (fun _ hc => h.one (hc.trans r)) (fun _ _ hc => h.two (hc.trans r))

theorem hg_left {u a b : Term} (h : HG u (S ⬝ a ⬝ b)) : HG u a := h.two (.refl _)
theorem hg_right {u a b : Term} (h : HG u (S ⬝ a ⬝ b)) : HG u b := h.mono (.app _ (.refl _))

theorem hg_pure {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    ∀ {a : Term}, PureS a → HG u a
  | .app f x, ha => by
    have hf := hg_pure hu hS (PureS.app_inv ha).1
    have hx := hg_pure hu hS (PureS.app_inv ha).2
    refine .mk (ClosureGrammar.good_pure hu hS ha) (fun c hc => ?_) (fun c d hc => ?_)
    · rcases rt_inv hc with e | hc
      · injection e with e1 e2; subst e1; subst e2; exact hx
      · exact hx.one hc
    · rcases rt_inv hc with e | hc
      · injection e with e1 _; subst e1; exact hf.one (.refl _)
      · exact hx.two hc
  | .S, _ => .mk (ClosureGrammar.good_pure hu hS .S) (fun _ h => by cases h) (fun _ _ h => by cases h)
  | .K, ha => (PureS.not_K ha).elim
  | .I, ha => (PureS.not_I ha).elim

theorem rt_atom {u x : Term} (hu : ∀ f x, u ≠ f ⬝ x) {c : Term} (h : Rt (c ⬝ x) u) : False := by
  cases h with
  | refl => exact hu _ _ rfl
  | app _ _ => exact hu _ _ rfl

theorem hg_N {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) : HG u (nn u) := by
  refine .mk (fun Z Kw hz => ?_) (fun c hc => ?_) (fun c d hc => ?_)
  · rcases rt_inv hz with e | hz
    · injection e with _ e2; exact (hu _ _ e2.symm).elim
    · exact (rt_atom hu hz).elim
  · rcases rt_inv hc with e | hc
    · injection e with e1; cases e1
    · exact (rt_atom hu hc).elim
  · rcases rt_inv hc with e | hc
    · injection e with e1; injection e1 with _ e2; subst e2; exact hg_pure hu hS .S
    · exact (rt_atom hu hc).elim

theorem hg_start {Inst u : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    HG u (Inst ⬝ nn u) := by
  have hN := hg_N hu hS
  refine .mk (NoInstallerLate.good_start Inst u) (fun c hc => ?_) (fun c d hc => ?_)
  · rcases rt_inv hc with e | hc
    · injection e with _ e2; subst e2; exact hN
    · exact hN.one hc
  · rcases rt_inv hc with e | hc
    · injection e with e1 _; subst e1; exact hg_pure hu hS (PureS.app_inv hP).2
    · exact hN.two hc

/-- The one unchecked root shape. -/
def MidOK (u t : Term) : Prop := ∀ y c x, t = S ⬝ y ⬝ (S ⬝ c) ⬝ x → HG u c

/-- **`HG` survives one head step**, given `MidOK` at the step's source. -/
theorem hg_step {u t t' : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hh : hdS t = true)
    (hs : step? t = some t') (hg : HG u t) (hm : MidOK u t) : HG u t' := by
  refine .mk (ClosureGrammar.good_step hu hS hh hs hg.good) (fun c hc => ?_) (fun c d hc => ?_)
  · rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, hf, h1⟩
    · rcases rt_inv hc with e | hc
      · injection e with e1; cases e1
      rcases rt_inv hc with e | hc
      · injection e with e1 e2; subst e1; subst e2; exact hg.mono (.app _ (.refl _))
      · exact hg.one (.app _ hc)
    · rcases rt_inv hc with e | hc
      · injection e with e1; exact ((ReloadFix.step_not_short hf h1).1 e1.symm).elim
      · exact hg.one (.app _ hc)
  · rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, hf, h1⟩
    · rcases rt_inv hc with e | hc
      · injection e with e1 _; injection e1 with e3 e4; subst e3; subst e4
        exact hg.mono (.app _ (.refl _))
      rcases rt_inv hc with e | hc
      · injection e with e1 _; subst e1; exact hm y c x rfl
      · exact hg.two (.app _ hc)
    · rcases rt_inv hc with e | hc
      · injection e with e1; exact ((ReloadFix.step_not_short hf h1).2 c e1.symm).elim
      · exact hg.two (.app _ hc)

/-- **`HG` survives a head run** whose intermediate terms are all `MidOK`. -/
theorem hg_hd {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    ∀ {n : Nat} {a b : Term}, Hd n a b → HG u a → (∀ m t, Hd m a t → MidOK u t) → HG u b
  | _, _, _, .refl _, h, _ => h
  | _, _, _, .step h1 h2 h3, h, hm =>
    hg_hd hu hS h3 (hg_step hu hS h2 h1 h (hm 0 _ (.refl _)))
      (fun m t ht => hm (m + 1) t (.step h1 h2 ht))

/-- **Induction over `Cl`**: under `MidOK` on `Cl`, every member is `HG`. -/
theorem cl_hg {Inst u t : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → MidOK u t) (h : Cl (Inst ⬝ nn u) t) : HG u t := by
  induction h with
  | base => exact hg_start hP hu hS
  | run h1 h2 ih => exact hg_hd hu hS h2 ih (fun m t ht => hM t (.run h1 ht))
  | left _ ih => exact hg_left ih
  | right _ ih => exact hg_right ih

theorem no_nested_of_mid {Inst u : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → MidOK u t) : ¬ Nested u (Inst ⬝ nn u) := by
  rintro ⟨c, d, A, B, h1, e, hc⟩
  have h := cl_hg hP hu hS hM h1
  rcases e with e | e
  · exact hc (hg_left (e ▸ hg_left h)).good
  · exact hc (hg_left (e ▸ hg_right h)).good

theorem no_installer_of_mid {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → MidOK u t) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest) := fun h =>
  no_nested_of_mid hP hu hS hM (ClosureGrammar.installer_nested hP hu hS hR hRS hRu h)

end NestedLaw
