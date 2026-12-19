import Ski.NestedLaw
open Term HnfS

/-!
# Goal Q, stage 14: MidOK pushed into the invariant; case (ii) closed, case (i) isolated

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 14).  `N = nn u`.

**The invariant.**  `HG3 u t`: `Good u t`, and on `t`'s right spine every `S ⬝ c` and every
`S ⬝ c ⬝ d` has `HG3 u c`, and every three-argument `S ⬝ y ⬝ z ⬝ x` has `HG3 u z` (the middle).

**Proved here** (`u` an atom other than `S`; `Inst` pure; `R` an atom, `R ≠ S`, `R ≠ u`):
* `hg3_pure`, `hg3_start`: pure terms and `Inst ⬝ N` are `HG3`.  `HG3.mono`: kept on the right spine.
* `hg3_left`, `hg3_right`: both parts of `S ⬝ a ⬝ b` inherit `HG3`.
* `hg3_hg`, `hg3_mid`: `HG3 → HG` and `HG3 → MidOK`.  So the Wizard's case (ii) (a `Mid` member
  entering `Cl` as a part) is covered: the part inherits `HG3`, and `HG3` checks the middle.
* `hg3_step`: `HG3` is kept by every head step (root steps included: the old `MidOK` exception is now
  covered), EXCEPT the step `S ⬝ S ⬝ b ⬝ c ⬝ r ↦ S ⬝ c ⬝ (b ⬝ c) ⬝ r` with `b ⬝ c` not `HG3`
  (`ChainOK` below): the only step putting a new three-argument node on the spine whose middle is
  not a part of a checked node.  This is the general prefix-chain step `S S b c r ↦ S c (b c) r` for every `b` (case (i) is its instance `b = S`: `S S S c r ↦ S c (S c) r`).
* `cl_hg3`, `no_installer_of_chain`: under `ChainOK` on `Cl (Inst ⬝ N)`, every member is `HG3`, so
  `MidOK` holds on `Cl` and no installer exists.

**ChainOK is FALSE in general** (`ChainReg.chain_fails`, `ChainReg.chain_hyp_false`): for the pure `inst0 = S (S (S S S)) S`, a member of `Cl (inst0 ⬝ N)` violates `ChainOK`, so `cl_hg3`'s conclusion fails and the hypothesis of `no_installer_of_chain` is false for it.  That theorem is an honest conditional that cannot prove `no_installer` for all pure `Inst`.  `NestedLaw`'s weaker `MidOK` route is not refuted.

**Not proved.**  `ChainOK` itself, so `no_installer` stays open.  By hand (not mechanized): adding
the clause "four-argument `S S b c r` on the spine gives `HG (b c)`" fails at the root step from
`S (S S b) z c` (needs `HG (b c)`, a clause on a five-argument prefix) and at `z ⬝ x` with
`z = S S b c` (needs a clause on `S S b c`); the clauses regress through ever longer prefixes, so no
finite extension of this shape closes.  No violating `Inst` is built.  Nothing about universality.
-/

namespace MidOK
open ParityStack (Hd)
open SameCopy (nn)
open MuPair (mus)
open SameCopy (ba)
open FirstReader (hl)
open ParityReader (hdS)
open ReloadKeep (Rt)
open NoInstallerAll (Cl)
open NoInstallerLate (Good)
open ClosureV (rt_inv)
open NestedLaw (HG MidOK rt_atom)

/-- Hereditarily good, middles of three-argument spine nodes included. -/
inductive HG3 (u : Term) : Term → Prop
  | mk {t : Term} : Good u t → (∀ c, Rt (S ⬝ c) t → HG3 u c) →
      (∀ c d, Rt (S ⬝ c ⬝ d) t → HG3 u c) → (∀ y z x, Rt (S ⬝ y ⬝ z ⬝ x) t → HG3 u z) → HG3 u t

theorem HG3.good {u t : Term} : HG3 u t → Good u t | .mk h _ _ _ => h
theorem HG3.one {u t c : Term} : HG3 u t → Rt (S ⬝ c) t → HG3 u c | .mk _ h _ _ => h c
theorem HG3.two {u t c d : Term} : HG3 u t → Rt (S ⬝ c ⬝ d) t → HG3 u c | .mk _ _ h _ => h c d
theorem HG3.three {u t y z x : Term} : HG3 u t → Rt (S ⬝ y ⬝ z ⬝ x) t → HG3 u z
  | .mk _ _ _ h => h y z x

theorem HG3.mono {u t t' : Term} (h : HG3 u t) (r : Rt t' t) : HG3 u t' :=
  .mk (h.good.mono r) (fun _ hc => h.one (hc.trans r)) (fun _ _ hc => h.two (hc.trans r))
    (fun _ _ _ hc => h.three (hc.trans r))

theorem hg3_left {u a b : Term} (h : HG3 u (S ⬝ a ⬝ b)) : HG3 u a := h.two (.refl _)
theorem hg3_right {u a b : Term} (h : HG3 u (S ⬝ a ⬝ b)) : HG3 u b := h.mono (.app _ (.refl _))

theorem hg3_hg {u t : Term} (h : HG3 u t) : HG u t := by
  induction h with
  | mk hg _ _ _ ih1 ih2 _ => exact .mk hg (fun c hc => ih1 c hc) (fun c d hc => ih2 c d hc)

theorem hg3_mid {u t : Term} (h : HG3 u t) : MidOK u t := fun y c x e => by
  subst e; exact hg3_hg ((h.three (.refl _) : HG3 u (S ⬝ c)).one (.refl _))

theorem hg3_pure {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    ∀ {a : Term}, PureS a → HG3 u a
  | .app f x, ha => by
    have hf := hg3_pure hu hS (PureS.app_inv ha).1
    have hx := hg3_pure hu hS (PureS.app_inv ha).2
    refine .mk (ClosureGrammar.good_pure hu hS ha) (fun c hc => ?_) (fun c d hc => ?_)
      (fun y z w hc => ?_)
    · rcases rt_inv hc with e | hc
      · injection e with e1 e2; subst e1; subst e2; exact hx
      · exact hx.one hc
    · rcases rt_inv hc with e | hc
      · injection e with e1 _; subst e1; exact hf.one (.refl _)
      · exact hx.two hc
    · rcases rt_inv hc with e | hc
      · injection e with e1 _; subst e1; exact hf.mono (.app _ (.refl _))
      · exact hx.three hc
  | .S, _ => .mk (ClosureGrammar.good_pure hu hS .S) (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h)
  | .K, ha => (PureS.not_K ha).elim
  | .I, ha => (PureS.not_I ha).elim

theorem hg3_N {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) : HG3 u (nn u) := by
  refine .mk (NestedLaw.hg_N hu hS).good (fun c hc => ?_) (fun c d hc => ?_) (fun y z x hc => ?_)
  · rcases rt_inv hc with e | hc
    · injection e with e1; cases e1
    · exact (rt_atom hu hc).elim
  · rcases rt_inv hc with e | hc
    · injection e with e1; injection e1 with _ e2; subst e2; exact hg3_pure hu hS .S
    · exact (rt_atom hu hc).elim
  · rcases rt_inv hc with e | hc
    · injection e with e1; injection e1 with e2; cases e2
    · exact (rt_atom hu hc).elim

theorem hg3_start {Inst u : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    HG3 u (Inst ⬝ nn u) := by
  have hN := hg3_N hu hS
  have hI := hg3_pure hu hS hP
  refine .mk (NoInstallerLate.good_start Inst u) (fun c hc => ?_) (fun c d hc => ?_)
    (fun y z x hc => ?_)
  · rcases rt_inv hc with e | hc
    · injection e with _ e2; subst e2; exact hN
    · exact hN.one hc
  · rcases rt_inv hc with e | hc
    · injection e with e1 _; subst e1; exact hI.one (.refl _)
    · exact hN.two hc
  · rcases rt_inv hc with e | hc
    · injection e with e1 _; subst e1; exact hI.mono (.app _ (.refl _))
    · exact hN.three hc

/-- The one unchecked shape: the prefix chain `S S b c r`. -/
def ChainOK (u t : Term) : Prop := ∀ b c r, t = S ⬝ S ⬝ b ⬝ c ⬝ r → HG3 u (b ⬝ c)

/-- **`HG3` survives one head step**, given `ChainOK` at the step's source. -/
theorem hg3_step {u t t' : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hh : hdS t = true)
    (hs : step? t = some t') (hg : HG3 u t) (hc : ChainOK u t) : HG3 u t' := by
  have hgd := ClosureGrammar.good_step hu hS hh hs hg.good
  rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x0, f', rfl, rfl, hf, h1⟩
  · have hx : HG3 u x := hg.mono (.app _ (.refl _))
    have hz : HG3 u z := hg.three (.refl _)
    refine .mk hgd (fun c h => ?_) (fun c d h => ?_) (fun y' z' x' h => ?_)
    · rcases rt_inv h with e | h
      · injection e with e1; cases e1
      rcases rt_inv h with e | h
      · injection e with e1 e2; subst e1; subst e2; exact hx
      · exact hx.one h
    · rcases rt_inv h with e | h
      · injection e with e1 _; injection e1 with e3 e4; subst e3; subst e4; exact hx
      rcases rt_inv h with e | h
      · injection e with e1 _; subst e1; exact hz.one (.refl _)
      · exact hx.two h
    · rcases rt_inv h with e | h
      · injection e with e1 _; injection e1 with _ e4; subst e4; exact hx
      rcases rt_inv h with e | h
      · injection e with e1 _; subst e1; exact hz.mono (.app _ (.refl _))
      · exact hx.three h
  · have hx : HG3 u x0 := hg.mono (.app _ (.refl _))
    refine .mk hgd (fun c h => ?_) (fun c d h => ?_) (fun y' z' x' h => ?_)
    · rcases rt_inv h with e | h
      · injection e with e1; exact ((ReloadFix.step_not_short hf h1).1 e1.symm).elim
      · exact hx.one h
    · rcases rt_inv h with e | h
      · injection e with e1; exact ((ReloadFix.step_not_short hf h1).2 c e1.symm).elim
      · exact hx.two h
    · rcases rt_inv h with e | h
      · injection e with e1 e2; subst e2
        obtain ⟨b, e3, e4⟩ := ReloadFix.step_two hf (e1 ▸ h1)
        subst e3; subst e4; exact hc b y' x' rfl
      · exact hx.three h

theorem hg3_hd {u : Term} (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) :
    ∀ {n : Nat} {a b : Term}, Hd n a b → HG3 u a → (∀ m t, Hd m a t → ChainOK u t) → HG3 u b
  | _, _, _, .refl _, h, _ => h
  | _, _, _, .step h1 h2 h3, h, hm =>
    hg3_hd hu hS h3 (hg3_step hu hS h2 h1 h (hm 0 _ (.refl _)))
      (fun m t ht => hm (m + 1) t (.step h1 h2 ht))

/-- **Induction over `Cl`**: under `ChainOK` on `Cl`, every member is `HG3`. -/
theorem cl_hg3 {Inst u t : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → ChainOK u t) (h : Cl (Inst ⬝ nn u) t) : HG3 u t := by
  induction h with
  | base => exact hg3_start hP hu hS
  | run h1 h2 ih => exact hg3_hd hu hS h2 ih (fun m t ht => hM t (.run h1 ht))
  | left _ ih => exact hg3_left ih
  | right _ ih => exact hg3_right ih

theorem cl_mid_of_chain {Inst u : Term} (hP : PureS Inst) (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → ChainOK u t) : ∀ t, Cl (Inst ⬝ nn u) t → MidOK u t :=
  fun _ h => hg3_mid (cl_hg3 hP hu hS hM h)

theorem no_installer_of_chain {n : Nat} {Inst u e R rest : Term} (hP : PureS Inst)
    (hu : ∀ f x, u ≠ f ⬝ x) (hS : u ≠ S) (hR : ∀ f x, R ≠ f ⬝ x) (hRS : R ≠ S) (hRu : R ≠ u)
    (hM : ∀ t, Cl (Inst ⬝ nn u) t → ChainOK u t) :
    ¬ Hd n (Inst ⬝ nn u ⬝ R) (R ⬝ hl (mus (ba e (nn u)) 0) R ⬝ rest) :=
  NestedLaw.no_installer_of_mid hP hu hS hR hRS hRu (cl_mid_of_chain hP hu hS hM)

end MidOK
