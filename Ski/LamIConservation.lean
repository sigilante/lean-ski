import Ski.LamIFpBohm
import Ski.BConfluence

/-!
# Church's Conservation Theorem (`WN ↔ SN`) in Non-Erasing Combinator Bases & $\lambda I$, Plus $\lambda I$-Solvability vs. HNF

This module formalizes Church's Conservation Theorem (Barendregt Ch. 9) across both sides of our
programme — every non-erasing combinator basis on the 3-axis cube (`WeakBases.BTerm`) and the
de Bruijn $\lambda I$-calculus (`Ski/Lambda.lean` + `Ski/LamIBasis.lean`) — strictly constructively
(`{propext, Quot.sound}` only, zero `Classical.choice`).

## Part 1 — Combinatory Conservation (`BWN bs t ↔ BSN bs t`) & Sharp Contrast with `K`
Every combinator in `{S, B, C, W, T, I, J}` is non-erasing. Using Takahashi-style factorization
of `BConfluence.Par` into leftmost weak head reduction `BHSteps` followed by spine-preserving
internal parallel reduction `BIntPar`, we prove:
- **`bsteps_standard`**: every reduction `BSteps bs t u` factors as `BHSteps bs t h` followed by
  `BIntSteps bs h u` (same spine head and length, `BSteps` on each spine argument).
- **`bsn_bhstep_back`**: `BSN` is preserved backward under every non-erasing head contraction.
- **`bwn_iff_bsn`**: **`∀ bs t, BWN bs t ↔ BSN bs t`** — weak normalization equals strong
  normalization for **every** non-erasing basis on the 3-axis cube (`{S}`, `{S, I}`, `{S, B, I}`,
  `{S, B, W, I}`, `{S, B, C, I}`, `{J, I}`).
- **`bsn_bstep_back`**: `BStep bs t u → BSN bs u → BSN bs t`.
- **`wn_not_sn_with_K`**: sharp contrast on `Ski.Term` — `K ⬝ I ⬝ Ω` is weakly normalizing
  (`K ⬝ I ⬝ Ω → I`) yet NOT strongly normalizing (because `Ω` loops forever).

## Part 2 — $\lambda I$ Conservation (`HasLnf t ↔ LSN t`) & $\lambda I$-Solvability vs. HNF
Using the analogous Takahashi factorization `lpar_sub_factor` for `Lam.LPar` into weak head
β-reduction `LHSteps` followed by `LIntPar`, plus non-erasing substitution descent
(`lstep_sub_pos` / `lsn_of_sub_hasFree`), we prove:
- **`lamI_wn_iff_sn`**: **`∀ t, IsLamI t → (HasLnf t ↔ LSN t)`**.
- **`lsn_lstep_back_lamI`**: `IsLamI t → LStep t u → LSN u → LSN t`.
- **`lamI_subterm_wn`**: every subterm of a weakly normalizing $\lambda I$-term is strongly
  normalizing (`IsLamI (.app f a) → HasLnf (.app f a) → LSN f ∧ LSN a`).
- **`lamI_solvable_implies_sn`**: every $\lambda I$-solvable `IsLamI` term is strongly normalizing.
- **Sharp $\lambda I$ vs. $\lambda K$ witness (`hOmega := λ x. x Ω`)**: closed, `IsLamI`,
  genuinely in head normal form (`IsHNF hOmega`, i.e., `λ x₁…xₙ. xᵢ M₁…Mₖ`), and
  $\lambda K$-solvable via `hOmega (λ y. I) →* I`, yet **`¬ HasLnf hOmega`** and
  **`¬ LamISolvable hOmega`**.
-/

namespace LamIConservation
open Lam LamIBasis LamIFpBohm WeakBases BConfluence

/-! ## Part 1: Combinatory Conservation (`BWN bs t ↔ BSN bs t`) & `K` Contrast -/

section Part1CombConservation

/-- Inductive strong normalization for `BTerm` under full reduction `BStep bs`. -/
def BSN (bs : Basis) (t : BTerm) : Prop := Acc (fun u t => BStep bs t u) t

/-- Weak normalization for `BTerm` under `BSteps bs`. -/
def BWN (bs : Basis) (t : BTerm) : Prop := ∃ u, BSteps bs t u ∧ Normal bs u

theorem BSN.step {bs : Basis} {t u : BTerm} (ht : BSN bs t) (h : BStep bs t u) : BSN bs u :=
  Acc.inv ht h

theorem BSN.steps {bs : Basis} {t u : BTerm} (ht : BSN bs t) (h : BSteps bs t u) : BSN bs u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (ht.step s)

theorem bsn_of_normal {bs : Basis} {t : BTerm} (hn : Normal bs t) : BSN bs t :=
  Acc.intro t (fun _ s => absurd s (hn _))

theorem bsn_appL {bs : Basis} {f a : BTerm} (h : BSN bs (f ⋄ a)) : BSN bs f := by
  have haux : ∀ {t}, BSN bs t → ∀ {f a}, t = f ⋄ a → BSN bs f := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro f a heq
      subst heq
      exact Acc.intro f (fun f' hf => ih (f' ⋄ a) (.appL a hf) rfl)
  exact haux h rfl

theorem bsn_appR {bs : Basis} {f a : BTerm} (h : BSN bs (f ⋄ a)) : BSN bs a := by
  have haux : ∀ {t}, BSN bs t → ∀ {f a}, t = f ⋄ a → BSN bs a := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro f a heq
      subst heq
      exact Acc.intro a (fun a' ha => ih (f ⋄ a') (.appR f ha) rfl)
  exact haux h rfl

theorem bsn_subterms {bs : Basis} {f a : BTerm} (h : BSN bs (f ⋄ a)) :
    BSN bs f ∧ BSN bs a :=
  ⟨bsn_appL h, bsn_appR h⟩

theorem bsn_bapps_head {bs : Basis} {f : BTerm} {l : List BTerm} (h : BSN bs (bapps f l)) :
    BSN bs f := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih => exact bsn_appL (ih h)

/-- One-step reduction inside a list of `BTerm`s. -/
inductive BListStep (bs : Basis) : List BTerm → List BTerm → Prop
  | head {a a' : BTerm} (l : List BTerm) : BStep bs a a' → BListStep bs (a :: l) (a' :: l)
  | tail (a : BTerm) {l l' : List BTerm} : BListStep bs l l' → BListStep bs (a :: l) (a :: l')

theorem bListStep_length {bs : Basis} {l l' : List BTerm} (h : BListStep bs l l') :
    l'.length = l.length := by
  induction h with
  | head _ _ => rfl
  | tail _ _ ih => simp only [List.length_cons, ih]

theorem bstep_bapps_left {bs : Basis} {f f' : BTerm} (l : List BTerm) (h : BStep bs f f') :
    BStep bs (bapps f l) (bapps f' l) := by
  induction l generalizing f f' with
  | nil => exact h
  | cons a l ih => exact ih (.appL a h)

theorem bsteps_bapps_left {bs : Basis} {f f' : BTerm} (l : List BTerm) (h : BSteps bs f f') :
    BSteps bs (bapps f l) (bapps f' l) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (bstep_bapps_left l s) ih

theorem bstep_bapps_list {bs : Basis} (f : BTerm) {l l' : List BTerm} (h : BListStep bs l l') :
    BStep bs (bapps f l) (bapps f l') := by
  induction h generalizing f with
  | head l s => exact bstep_bapps_left l (.appR f s)
  | tail a _ ih => exact ih (f ⋄ a)

/-- Strong normalization of a list of `BTerm`s under `BListStep bs`. -/
def BListSN (bs : Basis) (l : List BTerm) : Prop :=
  Acc (fun l' l => BListStep bs l l') l

theorem bListSN_nil (bs : Basis) : BListSN bs [] :=
  Acc.intro [] (fun _ h => by cases h)

theorem bListSN_cons {bs : Basis} {a : BTerm} (ha : BSN bs a) :
    ∀ {l : List BTerm}, BListSN bs l → BListSN bs (a :: l) := by
  induction ha with
  | intro a _ iha =>
    intro l hl
    induction hl with
    | intro l accl ihl =>
      refine Acc.intro (a :: l) (fun l' hs => ?_)
      cases hs with
      | head _ sa => exact iha _ sa (Acc.intro l accl)
      | tail _ sl => exact ihl _ sl

theorem bListSN_of_forall {bs : Basis} : ∀ {l : List BTerm},
    (∀ a ∈ l, BSN bs a) → BListSN bs l
  | [], _ => bListSN_nil bs
  | a :: _, h =>
    bListSN_cons (h a (List.mem_cons_self ..))
      (bListSN_of_forall (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem bsn_bapps_listSN {bs : Basis} {f : BTerm} {l : List BTerm} (h : BSN bs (bapps f l)) :
    BListSN bs l := by
  apply bListSN_of_forall
  induction l generalizing f with
  | nil => intro _ hx; cases hx
  | cons x l ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact bsn_appR (bsn_bapps_head h)
    · exact ih h a hmem

/-- Constructive 1-step redex finder for `BStep bs` (zero `Classical.choice`). -/
def hasBStep (bs : Basis) : BTerm → Option BTerm
  | .comb _ => none
  | .var _ => none
  | .app f a =>
    let root : Option BTerm :=
      match f with
      | .comb .I => if bs .I then some a else none
      | .app (.comb .W) x => if bs .W then some ((x ⋄ a) ⋄ a) else none
      | .app (.comb .T) x => if bs .T then some (a ⋄ x) else none
      | .app (.app (.comb .S) x) y => if bs .S then some ((x ⋄ a) ⋄ (y ⋄ a)) else none
      | .app (.app (.comb .B) x) y => if bs .B then some (x ⋄ (y ⋄ a)) else none
      | .app (.app (.comb .C) x) y => if bs .C then some ((x ⋄ a) ⋄ y) else none
      | .app (.app (.app (.comb .J) x) y) z =>
          if bs .J then some ((x ⋄ y) ⋄ ((x ⋄ a) ⋄ z)) else none
      | _ => none
    match root with
    | some u => some u
    | none =>
      match hasBStep bs f with
      | some f' => some (f' ⋄ a)
      | none =>
        match hasBStep bs a with
        | some a' => some (f ⋄ a')
        | none => none

theorem hasBStep_sound {bs : Basis} : ∀ {t u : BTerm}, hasBStep bs t = some u → BStep bs t u
  | .comb _, _, h => by cases h
  | .var _, _, h => by cases h
  | .app f a, u, h => by
    unfold hasBStep at h
    dsimp only at h
    split at h
    · rename_i r hr
      injection h with hEq; subst hEq
      cases f with
      | comb c =>
        cases c <;> simp only at hr
        · cases hr
        · cases hr
        · cases hr
        · cases hr
        · cases hr
        · cases hc : bs .I with
          | false => rw [hc] at hr; cases hr
          | true => rw [hc] at hr; injection hr with h1; subst h1; exact .I a hc
        · cases hr
      | var _ => cases hr
      | app f1 f2 =>
        cases f1 with
        | comb c =>
          cases c <;> simp only at hr
          · cases hr
          · cases hr
          · cases hr
          · cases hc : bs .W with
            | false => rw [hc] at hr; cases hr
            | true => rw [hc] at hr; injection hr with h1; subst h1; exact .W f2 a hc
          · cases hc : bs .T with
            | false => rw [hc] at hr; cases hr
            | true => rw [hc] at hr; injection hr with h1; subst h1; exact .T f2 a hc
          · cases hr
          · cases hr
        | var _ => cases hr
        | app f11 f12 =>
          cases f11 with
          | comb c =>
            cases c <;> simp only at hr
            · cases hc : bs .S with
              | false => rw [hc] at hr; cases hr
              | true => rw [hc] at hr; injection hr with h1; subst h1; exact .S f12 f2 a hc
            · cases hc : bs .B with
              | false => rw [hc] at hr; cases hr
              | true => rw [hc] at hr; injection hr with h1; subst h1; exact .B f12 f2 a hc
            · cases hc : bs .C with
              | false => rw [hc] at hr; cases hr
              | true => rw [hc] at hr; injection hr with h1; subst h1; exact .C f12 f2 a hc
            · cases hr
            · cases hr
            · cases hr
            · cases hr
          | var _ => cases hr
          | app f111 f112 =>
            cases f111 with
            | comb c =>
              cases c <;> simp only at hr
              · cases hr
              · cases hr
              · cases hr
              · cases hr
              · cases hr
              · cases hr
              · cases hc : bs .J with
                | false => rw [hc] at hr; cases hr
                | true => rw [hc] at hr; injection hr with h1; subst h1; exact .J f112 f12 f2 a hc
            | var _ => cases hr
            | app _ _ => cases hr
    · split at h
      · rename_i f' hf'
        injection h with hEq; subst hEq
        exact .appL a (hasBStep_sound hf')
      · split at h
        · rename_i a' ha'
          injection h with hEq; subst hEq
          exact .appR f (hasBStep_sound ha')
        · cases h

theorem hasBStep_none {bs : Basis} : ∀ {t : BTerm}, hasBStep bs t = none → Normal bs t
  | .comb _, _ => fun _ s => by cases s
  | .var _, _ => fun _ s => by cases s
  | .app f a, h => by
    unfold hasBStep at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hroot
      split at h
      · cases h
      · rename_i hf_none
        split at h
        · cases h
        · rename_i ha_none
          intro u s
          cases s with
          | S x y z hS => simp only [hS, ite_true] at hroot; cases hroot
          | B x y z hB => simp only [hB, ite_true] at hroot; cases hroot
          | C x y z hC => simp only [hC, ite_true] at hroot; cases hroot
          | W x y hW => simp only [hW, ite_true] at hroot; cases hroot
          | T x y hT => simp only [hT, ite_true] at hroot; cases hroot
          | I x hI => simp only [hI, ite_true] at hroot; cases hroot
          | J a b c d hJ => simp only [hJ, ite_true] at hroot; cases hroot
          | appL _ sf => exact hasBStep_none hf_none _ sf
          | appR _ sa => exact hasBStep_none ha_none _ sa

theorem bsn_to_bwn {bs : Basis} {t : BTerm} (h : BSN bs t) : BWN bs t := by
  induction h with
  | intro t _ ih =>
    cases hst : hasBStep bs t with
    | none => exact ⟨t, .refl t, hasBStep_none hst⟩
    | some u =>
      have s := hasBStep_sound hst
      obtain ⟨n, hn, hnorm⟩ := ih u s
      exact ⟨n, .step s hn, hnorm⟩

/-- Spine-preserving internal parallel reduction `BIntPar bs t u`. -/
inductive BIntPar (bs : Basis) : BTerm → BTerm → Prop
  | comb (c : Comb) : BIntPar bs (.comb c) (.comb c)
  | var (n : Nat) : BIntPar bs (.var n) (.var n)
  | app {f f' a a' : BTerm} : BIntPar bs f f' → Par bs a a' → BIntPar bs (f ⋄ a) (f' ⋄ a')

/-- Reflexive-transitive closure of `BIntPar`. -/
inductive BIntPars (bs : Basis) : BTerm → BTerm → Prop
  | refl (t : BTerm) : BIntPars bs t t
  | step {t u v : BTerm} : BIntPar bs t u → BIntPars bs u v → BIntPars bs t v

/-- Spine-preserving internal multi-step reduction `BIntSteps bs t u`. -/
inductive BIntSteps (bs : Basis) : BTerm → BTerm → Prop
  | comb (c : Comb) : BIntSteps bs (.comb c) (.comb c)
  | var (n : Nat) : BIntSteps bs (.var n) (.var n)
  | app {f f' a a' : BTerm} : BIntSteps bs f f' → BSteps bs a a' → BIntSteps bs (f ⋄ a) (f' ⋄ a')

theorem BIntSteps.refl (bs : Basis) : ∀ t : BTerm, BIntSteps bs t t
  | .comb c => .comb c
  | .var n => .var n
  | .app f a => .app (BIntSteps.refl bs f) (.refl a)

theorem BIntSteps.trans {bs : Basis} {a b c : BTerm}
    (h1 : BIntSteps bs a b) (h2 : BIntSteps bs b c) : BIntSteps bs a c := by
  induction h1 generalizing c with
  | comb _ => exact h2
  | var _ => exact h2
  | app _ ha ihf =>
    cases h2 with
    | app hf2 ha2 => exact .app (ihf hf2) (ha.trans ha2)

theorem bintSteps_of_bintPar {bs : Basis} {t u : BTerm} (h : BIntPar bs t u) :
    BIntSteps bs t u := by
  induction h with
  | comb c => exact .comb c
  | var n => exact .var n
  | app _ ha ih => exact .app ih (bsteps_of_par ha)

theorem bintSteps_of_bintPars {bs : Basis} {t u : BTerm} (h : BIntPars bs t u) :
    BIntSteps bs t u := by
  induction h with
  | refl t => exact BIntSteps.refl bs t
  | step h1 _ ih => exact (bintSteps_of_bintPar h1).trans ih

/-- Takahashi factorization: every `Par bs t u` factors as `BHSteps bs t w` followed by
`BIntPar bs w u`. -/
theorem par_factor {bs : Basis} {t u : BTerm} (h : Par bs t u) :
    ∃ w, BHSteps bs t w ∧ BIntPar bs w u := by
  induction h with
  | comb c => exact ⟨.comb c, .refl _, .comb c⟩
  | var n => exact ⟨.var n, .refl _, .var n⟩
  | app hf ha ihf _ =>
    obtain ⟨w1, hs1, hi1⟩ := ihf
    exact ⟨w1 ⋄ _, bhsteps_bapps [_] hs1, .app hi1 ha⟩
  | S3 hS hx hy hz ihx _ _ =>
    obtain ⟨w1, hs1, hi1⟩ := ihx
    exact ⟨(w1 ⋄ _) ⋄ (_ ⋄ _),
      .step (.S _ _ _ hS) (bhsteps_bapps [_] (bhsteps_bapps [_] hs1)),
      .app (.app hi1 hz) (.app hy hz)⟩
  | B3 hB hx hy hz ihx _ _ =>
    obtain ⟨w1, hs1, hi1⟩ := ihx
    exact ⟨w1 ⋄ (_ ⋄ _),
      .step (.B _ _ _ hB) (bhsteps_bapps [_] hs1),
      .app hi1 (.app hy hz)⟩
  | C3 hC hx hy hz ihx _ _ =>
    obtain ⟨w1, hs1, hi1⟩ := ihx
    exact ⟨(w1 ⋄ _) ⋄ _,
      .step (.C _ _ _ hC) (bhsteps_bapps [_] (bhsteps_bapps [_] hs1)),
      .app (.app hi1 hz) hy⟩
  | W2 hW hx hy ihx _ =>
    obtain ⟨w1, hs1, hi1⟩ := ihx
    exact ⟨(w1 ⋄ _) ⋄ _,
      .step (.W _ _ hW) (bhsteps_bapps [_] (bhsteps_bapps [_] hs1)),
      .app (.app hi1 hy) hy⟩
  | T2 hT hx hy _ ihy =>
    obtain ⟨w2, hs2, hi2⟩ := ihy
    exact ⟨w2 ⋄ _,
      .step (.T _ _ hT) (bhsteps_bapps [_] hs2),
      .app hi2 hx⟩
  | I1 hI hx ihx =>
    obtain ⟨w1, hs1, hi1⟩ := ihx
    exact ⟨w1, .step (.I _ hI) hs1, hi1⟩
  | J4 hJ ha hb hc hd iha _ _ _ =>
    obtain ⟨w1, hs1, hi1⟩ := iha
    exact ⟨(w1 ⋄ _) ⋄ ((_ ⋄ _) ⋄ _),
      .step (.J _ _ _ _ hJ) (bhsteps_bapps [_] (bhsteps_bapps [_] hs1)),
      .app (.app hi1 hb) (.app (.app ha hd) hc)⟩

/-- Postponement of `BIntPar` past `BHStep`. -/
theorem bintPar_bhstep_postpone {bs : Basis} {t u v : BTerm}
    (hi : BIntPar bs t u) (hs : BHStep bs u v) :
    ∃ w, BHSteps bs t w ∧ Par bs w v := by
  induction hs generalizing t with
  | S x' y' z' hS =>
    cases hi with
    | app h1 hz =>
      cases h1 with
      | app h2 hy =>
        cases h2 with
        | app h3 hx =>
          cases h3 with
          | comb =>
            exact ⟨(_ ⋄ _) ⋄ (_ ⋄ _), .step (.S _ _ _ hS) (.refl _),
              .app (.app hx hz) (.app hy hz)⟩
  | B x' y' z' hB =>
    cases hi with
    | app h1 hz =>
      cases h1 with
      | app h2 hy =>
        cases h2 with
        | app h3 hx =>
          cases h3 with
          | comb =>
            exact ⟨_ ⋄ (_ ⋄ _), .step (.B _ _ _ hB) (.refl _), .app hx (.app hy hz)⟩
  | C x' y' z' hC =>
    cases hi with
    | app h1 hz =>
      cases h1 with
      | app h2 hy =>
        cases h2 with
        | app h3 hx =>
          cases h3 with
          | comb =>
            exact ⟨(_ ⋄ _) ⋄ _, .step (.C _ _ _ hC) (.refl _), .app (.app hx hz) hy⟩
  | W x' y' hW =>
    cases hi with
    | app h1 hy =>
      cases h1 with
      | app h2 hx =>
        cases h2 with
        | comb =>
          exact ⟨(_ ⋄ _) ⋄ _, .step (.W _ _ hW) (.refl _), .app (.app hx hy) hy⟩
  | T x' y' hT =>
    cases hi with
    | app h1 hy =>
      cases h1 with
      | app h2 hx =>
        cases h2 with
        | comb =>
          exact ⟨_ ⋄ _, .step (.T _ _ hT) (.refl _), .app hy hx⟩
  | I x' hI =>
    cases hi with
    | app h1 hx =>
      cases h1 with
      | comb =>
        exact ⟨_, .step (.I _ hI) (.refl _), hx⟩
  | J a' b' c' d' hJ =>
    cases hi with
    | app h1 hd =>
      cases h1 with
      | app h2 hc =>
        cases h2 with
        | app h3 hb =>
          cases h3 with
          | app h4 ha =>
            cases h4 with
            | comb =>
              exact ⟨(_ ⋄ _) ⋄ ((_ ⋄ _) ⋄ _), .step (.J _ _ _ _ hJ) (.refl _),
                .app (.app ha hb) (.app (.app ha hd) hc)⟩
  | left a' s ih =>
    cases hi with
    | app hf ha =>
      obtain ⟨w1, hs1, hp1⟩ := ih hf
      exact ⟨w1 ⋄ _, bhsteps_bapps [_] hs1, .app hp1 ha⟩

theorem bintPar_bhsteps_postpone {bs : Basis} {t u v : BTerm}
    (hi : BIntPar bs t u) (hs : BHSteps bs u v) :
    ∃ w, BHSteps bs t w ∧ BIntPar bs w v := by
  induction hs generalizing t with
  | refl _ => exact ⟨t, .refl t, hi⟩
  | step s _ ih =>
    obtain ⟨w1, hs1, hp1⟩ := bintPar_bhstep_postpone hi s
    obtain ⟨w2, hs2, hi2⟩ := par_factor hp1
    obtain ⟨w3, hs3, hi3⟩ := ih hi2
    exact ⟨w3, hs1.trans (hs2.trans hs3), hi3⟩

/-- **Standardization for `BTerm`**: every `BSteps bs t u` factors as `BHSteps bs t w` followed
by spine-preserving `BIntSteps bs w u`. -/
theorem bsteps_standard {bs : Basis} {t u : BTerm} (h : BSteps bs t u) :
    ∃ w, BHSteps bs t w ∧ BIntSteps bs w u := by
  have haux : ∀ {a b}, BSteps bs a b → ∃ w, BHSteps bs a w ∧ BIntPars bs w b := by
    intro a b hab
    induction hab with
    | refl a => exact ⟨a, .refl a, .refl a⟩
    | step s _ ih =>
      obtain ⟨w1, hs1, hi1⟩ := par_factor (par_of_bstep s)
      obtain ⟨w2, hs2, hi2⟩ := ih
      obtain ⟨w3, hs3, hi3⟩ := bintPar_bhsteps_postpone hi1 hs2
      exact ⟨w3, hs1.trans hs3, .step hi3 hi2⟩
  obtain ⟨w, hs, hip⟩ := haux h
  exact ⟨w, hs, bintSteps_of_bintPars hip⟩

/-- Size of a `BTerm` (for strong induction on normal form size). -/
def bsize : BTerm → Nat
  | .comb _ => 1
  | .var _ => 1
  | .app f a => bsize f + bsize a

theorem bsize_pos : ∀ t : BTerm, 1 ≤ bsize t
  | .comb _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .app f _ => Nat.le_trans (bsize_pos f) (Nat.le_add_right _ _)

/-- Spine arity of a combinator. -/
def combArity : Comb → Nat
  | .I => 1
  | .W => 2
  | .T => 2
  | .S => 3
  | .B => 3
  | .C => 3
  | .J => 4

/-- Spine decomposition of `bapps`. -/
theorem bapps_append (f : BTerm) (l1 l2 : List BTerm) :
    bapps f (l1 ++ l2) = bapps (bapps f l1) l2 := by
  induction l1 generalizing f with
  | nil => rfl
  | cons a l1 ih => exact ih (f ⋄ a)

/-- Reverse (snoc) induction on lists (constructive, axiom-free). -/
theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (l : List α) (a : α), P l → P (l ++ [a])) :
    ∀ l : List α, P l := by
  intro l
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons a r ih =>
      rw [List.reverse_cons]
      exact hsnoc r.reverse a ih
  rw [← List.reverse_reverse l]
  exact hrev l.reverse

/-- Uniqueness of spine head and length for `bapps`. -/
theorem bapps_head_eq {t1 t2 : BTerm} {l1 l2 : List BTerm}
    (ht1 : (∃ c, t1 = .comb c) ∨ (∃ k, t1 = .var k))
    (ht2 : (∃ c, t2 = .comb c) ∨ (∃ k, t2 = .var k))
    (he : bapps t1 l1 = bapps t2 l2) : t1 = t2 ∧ l1.length = l2.length := by
  induction l1 using list_snoc_ind generalizing l2 with
  | hnil =>
    induction l2 using list_snoc_ind with
    | hnil => exact ⟨he, rfl⟩
    | hsnoc l2' z2 _ =>
      rw [bapps_append] at he; simp only [bapps] at he
      rcases ht1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases he
  | hsnoc l1' z1 ih1 =>
    induction l2 using list_snoc_ind with
    | hnil =>
      rw [bapps_append] at he; simp only [bapps] at he
      rcases ht2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases he
    | hsnoc l2' z2 _ =>
      rw [bapps_append, bapps_append] at he; simp only [bapps] at he
      injection he with h1 _
      obtain ⟨ht, hl⟩ := ih1 h1
      exact ⟨ht, by simp only [List.length_append, List.length_singleton, hl]⟩

/-- If `bapps head l` has `head` atomic (`.comb c` or `.var k`) and cannot form a root redex
(either `head = .var k`, or `bs c = false`, or `l.length < combArity c`), then any `BStep`
from `bapps head l` must step inside `l`. -/
theorem bstep_bapps_inert {bs : Basis} {head : BTerm} {l : List BTerm} {u : BTerm}
    (hinert : (∃ k, head = .var k) ∨
      ∃ c, head = .comb c ∧ (bs c = false ∨ l.length < combArity c))
    (hs : BStep bs (bapps head l) u) :
    ∃ l', BListStep bs l l' ∧ u = bapps head l' := by
  induction l using list_snoc_ind generalizing u with
  | hnil =>
    rcases hinert with ⟨k, rfl⟩ | ⟨c, rfl, _⟩ <;> cases hs
  | hsnoc l a ih =>
    rw [bapps_append] at hs
    simp only [bapps] at hs
    have hatom : (∃ c, head = .comb c) ∨ (∃ k, head = .var k) := by
      rcases hinert with hk | ⟨c, hc, _⟩
      · exact .inr hk
      · exact .inl ⟨c, hc⟩
    have hcontra : ∀ (c : Comb) (xs : List BTerm), xs.length + 1 = combArity c →
        bs c = true → bapps head l = bapps (.comb c) xs → False := by
      intro c xs hlen hbc heq
      obtain ⟨hh, hl⟩ := bapps_head_eq hatom (.inl ⟨c, rfl⟩) heq
      rcases hinert with ⟨_, hvar⟩ | ⟨c', hc', hbf | hlt⟩
      · rw [hh] at hvar; cases hvar
      · rw [hh] at hc'; injection hc' with hce; subst hce
        rw [hbf] at hbc; cases hbc
      · rw [hh] at hc'; injection hc' with hce; subst hce
        simp only [List.length_append, List.length_singleton, hl] at hlt
        omega
    generalize hq : bapps head l = q at hs
    cases hs with
    | S x y _ hS => exact absurd hq (hcontra .S [x, y] rfl hS)
    | B x y _ hB => exact absurd hq (hcontra .B [x, y] rfl hB)
    | C x y _ hC => exact absurd hq (hcontra .C [x, y] rfl hC)
    | W x _ hW => exact absurd hq (hcontra .W [x] rfl hW)
    | T x _ hT => exact absurd hq (hcontra .T [x] rfl hT)
    | I _ hI => exact absurd hq (hcontra .I [] rfl hI)
    | J a1 b1 c1 _ hJ => exact absurd hq (hcontra .J [a1, b1, c1] rfl hJ)
    | appL _ sf =>
      subst hq
      have hinert' : (∃ k, head = .var k) ∨
          ∃ c, head = .comb c ∧ (bs c = false ∨ l.length < combArity c) := by
        rcases hinert with h | ⟨c, hc, h1 | h2⟩
        · exact .inl h
        · exact .inr ⟨c, hc, .inl h1⟩
        · exact .inr ⟨c, hc, .inr (by simp only [List.length_append, List.length_singleton] at h2; omega)⟩
      obtain ⟨l', hl', rfl⟩ := ih hinert' sf
      have hls : BListStep bs (l ++ [a]) (l' ++ [a]) := by
        clear hinert hinert' hatom hcontra sf ih
        induction hl' with
        | head _ s => exact .head _ s
        | tail _ _ ihs => exact .tail _ ihs
      exact ⟨l' ++ [a], hls, by rw [bapps_append]; rfl⟩
    | @appR _ _ a' sa =>
      subst hq
      have hls : BListStep bs (l ++ [a]) (l ++ [a']) := by
        clear hinert hatom hcontra ih
        induction l with
        | nil => exact .head [] sa
        | cons x xs ihs => exact .tail x ihs
      exact ⟨l ++ [a'], hls, by rw [bapps_append]; rfl⟩

/-- Any inert spine `bapps head l` with `BListSN bs l` is strongly normalizing. -/
theorem bsn_bapps_inert {bs : Basis} {head : BTerm} {l : List BTerm}
    (hinert : (∃ k, head = .var k) ∨
      ∃ c, head = .comb c ∧ (bs c = false ∨ l.length < combArity c))
    (hl : BListSN bs l) : BSN bs (bapps head l) := by
  induction hl with
  | intro l _ ih =>
    refine Acc.intro (bapps head l) (fun u hs => ?_)
    obtain ⟨l', hl', rfl⟩ := bstep_bapps_inert hinert hs
    have hinert' : (∃ k, head = .var k) ∨
        ∃ c, head = .comb c ∧ (bs c = false ∨ l'.length < combArity c) := by
      rw [bListStep_length hl']
      exact hinert
    exact ih l' hl' hinert'

/-- Any `BIntSteps bs h n` to a normal form `n` decomposes `h` as an inert spine `bapps head l`
whose arguments all reduce to strictly smaller normal subterms of `n`. -/
theorem bintSteps_normal_spine {bs : Basis} {h n : BTerm}
    (hi : BIntSteps bs h n) (hn : Normal bs n) :
    ∃ (head : BTerm) (l nl : List BTerm),
      h = bapps head l ∧ n = bapps head nl ∧ l.length = nl.length ∧
      ((∃ k, head = .var k) ∨
        ∃ c, head = .comb c ∧ (bs c = false ∨ l.length < combArity c)) ∧
      (∀ a ∈ l, ∃ na, BSteps bs a na ∧ Normal bs na ∧ bsize na < bsize n) := by
  have haux : ∀ {h' n'}, BIntSteps bs h' n' → Normal bs n' →
      ∃ (head : BTerm) (l nl : List BTerm),
        h' = bapps head l ∧ n' = bapps head nl ∧ l.length = nl.length ∧
        ((∃ k, head = .var k) ∨
          ∃ c, head = .comb c ∧ (bs c = false ∨ l.length < combArity c)) ∧
        (∀ a ∈ l, ∃ na, BSteps bs a na ∧ Normal bs na ∧ bsize na < bsize n') := by
    intro h' n' hi' hn'
    induction hi' with
    | comb c =>
      exact ⟨.comb c, [], [], rfl, rfl, rfl,
        .inr ⟨c, rfl, .inr (by cases c <;> decide)⟩, fun _ ha => by cases ha⟩
    | var k =>
      exact ⟨.var k, [], [], rfl, rfl, rfl, .inl ⟨k, rfl⟩, fun _ ha => by cases ha⟩
    | @app f f' a a' hf ha ihf =>
      have hnf' : Normal bs f' := fun w s => hn' _ (.appL a' s)
      have hna' : Normal bs a' := fun w s => hn' _ (.appR f' s)
      obtain ⟨head, l, nl, rfl, rfl, hlen, hin, hmem⟩ := ihf hnf'
      refine ⟨head, l ++ [a], nl ++ [a'], by rw [bapps_append]; rfl, by rw [bapps_append]; rfl,
        by simp only [List.length_append, List.length_singleton, hlen], ?_, ?_⟩
      · rcases hin with hk | ⟨c, rfl, hbc | hlt⟩
        · exact .inl hk
        · exact .inr ⟨c, rfl, .inl hbc⟩
        · refine .inr ⟨c, rfl, ?_⟩
          cases hbc : bs c with
          | false => exact .inl rfl
          | true =>
            right
            simp only [List.length_append, List.length_singleton]
            -- If `l.length + 1 = combArity c`, then `bapps (.comb c) (nl ++ [a'])` is a redex, contradicting `hn'`!
            have hne : l.length + 1 ≠ combArity c := by
              intro heq
              have hnl : nl.length + 1 = combArity c := by omega
              cases c with
              | I =>
                cases nl with
                | nil => exact hn' _ (.I a' hbc)
                | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | W =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => exact hn' _ (.W x a' hbc)
                  | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | T =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => exact hn' _ (.T x a' hbc)
                  | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | S =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => simp only [combArity, List.length_cons, List.length_nil] at hnl; omega
                  | cons y nl2 =>
                    cases nl2 with
                    | nil => exact hn' _ (.S x y a' hbc)
                    | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | B =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => simp only [combArity, List.length_cons, List.length_nil] at hnl; omega
                  | cons y nl2 =>
                    cases nl2 with
                    | nil => exact hn' _ (.B x y a' hbc)
                    | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | C =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => simp only [combArity, List.length_cons, List.length_nil] at hnl; omega
                  | cons y nl2 =>
                    cases nl2 with
                    | nil => exact hn' _ (.C x y a' hbc)
                    | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
              | J =>
                cases nl with
                | nil => simp only [combArity, List.length_nil] at hnl; omega
                | cons x nl1 =>
                  cases nl1 with
                  | nil => simp only [combArity, List.length_cons, List.length_nil] at hnl; omega
                  | cons y nl2 =>
                    cases nl2 with
                    | nil => simp only [combArity, List.length_cons, List.length_nil] at hnl; omega
                    | cons z nl3 =>
                      cases nl3 with
                      | nil => exact hn' _ (.J x y z a' hbc)
                      | cons _ _ => simp only [combArity, List.length_cons] at hnl; omega
            omega
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxl | rfl
        · obtain ⟨nx, hxn, hnx, hsz⟩ := hmem x hxl
          have hpa := bsize_pos a'
          exact ⟨nx, hxn, hnx, by simp only [bsize]; omega⟩
        · have hpf := bsize_pos (bapps head nl)
          exact ⟨a', ha, hna', by simp only [bsize]; omega⟩
  exact haux hi hn

/-- Helper: a saturated head redex `r` (a combinator applied to its full arity) applied to `l`
can only step inside `r`, at `r`'s root, or inside `l` (no new root redex with `l`). -/
theorem bstep_bapps_saturated {bs : Basis} {r : BTerm} {l : List BTerm} {u : BTerm}
    (hsat : (∃ x, r = cI ⋄ x) ∨ (∃ x y, r = cW ⋄ x ⋄ y) ∨ (∃ x y, r = cT ⋄ x ⋄ y) ∨
            (∃ x y z, r = cS ⋄ x ⋄ y ⋄ z) ∨ (∃ x y z, r = cB ⋄ x ⋄ y ⋄ z) ∨
            (∃ x y z, r = cC ⋄ x ⋄ y ⋄ z) ∨ (∃ a b c d, r = cJ ⋄ a ⋄ b ⋄ c ⋄ d))
    (hs : BStep bs (bapps r l) u) :
    (∃ r', BStep bs r r' ∧ u = bapps r' l) ∨ (∃ l', BListStep bs l l' ∧ u = bapps r l') := by
  induction l using list_snoc_ind generalizing u with
  | hnil => exact .inl ⟨u, hs, rfl⟩
  | hsnoc l a ih =>
    rw [bapps_append] at hs; simp only [bapps] at hs
    have hnotroot : ∀ (c : Comb) (xs : List BTerm), xs.length < combArity c →
        bapps r l ≠ bapps (.comb c) xs := by
      intro c xs hlt heq
      rcases hsat with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩ |
          ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨a1, b1, c1, d1, rfl⟩
      · have heq' : bapps cI ([x] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.I, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_singleton] at hlt hl; omega
      · have heq' : bapps cW ([x, y] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.W, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
      · have heq' : bapps cT ([x, y] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.T, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
      · have heq' : bapps cS ([x, y, z] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.S, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
      · have heq' : bapps cB ([x, y, z] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.B, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
      · have heq' : bapps cC ([x, y, z] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.C, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
      · have heq' : bapps cJ ([a1, b1, c1, d1] ++ l) = bapps (.comb c) xs := by rw [bapps_append]; exact heq
        obtain ⟨hc, hl⟩ := bapps_head_eq (.inl ⟨.J, rfl⟩) (.inl ⟨c, rfl⟩) heq'
        injection hc with hce; subst hce; simp only [combArity, List.length_append, List.length_cons, List.length_nil] at hlt hl; omega
    generalize hq : bapps r l = q at hs
    cases hs with
    | I _ _ => exact absurd hq (hnotroot .I [] (by simp only [List.length_nil, combArity]; omega))
    | W x _ _ => exact absurd hq (hnotroot .W [x] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | T x _ _ => exact absurd hq (hnotroot .T [x] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | S x y _ _ => exact absurd hq (hnotroot .S [x, y] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | B x y _ _ => exact absurd hq (hnotroot .B [x, y] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | C x y _ _ => exact absurd hq (hnotroot .C [x, y] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | J a1 b1 c1 _ _ => exact absurd hq (hnotroot .J [a1, b1, c1] (by simp only [List.length_cons, List.length_nil, combArity]; omega))
    | appL _ sf =>
      subst hq
      rcases ih sf with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
      · exact .inl ⟨r', sr', by rw [bapps_append]; rfl⟩
      · have hls : BListStep bs (l ++ [a]) (l' ++ [a]) := by
          clear hnotroot hsat ih sf
          induction sl' with
          | head _ s => exact .head _ s
          | tail _ _ ihs => exact .tail _ ihs
        exact .inr ⟨l' ++ [a], hls, by rw [bapps_append]; rfl⟩
    | @appR _ _ a' sa =>
      subst hq
      have hls : BListStep bs (l ++ [a]) (l ++ [a']) := by
        clear hnotroot hsat ih
        induction l with
        | nil => exact .head [] sa
        | cons x xs ihs => exact .tail x ihs
      exact .inr ⟨l ++ [a'], hls, by rw [bapps_append]; rfl⟩

/-- Backward `BSN` preservation for each non-erasing combinator head contraction. -/
theorem bsn_I_bapps {bs : Basis} (_hI : bs .I = true) :
    ∀ {x}, BSN bs x → ∀ {l}, BListSN bs l → BSN bs (bapps x l) → BSN bs (bapps (cI ⋄ x) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro l hl; induction hl with
    | intro l accl ihl =>
      intro hu
      refine Acc.intro _ (fun v hs => ?_)
      rcases bstep_bapps_saturated (.inl ⟨x, rfl⟩) hs with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
      · cases sr' with
        | I _ _ => exact hu
        | appL _ s => cases s
        | appR _ sx => exact ihx _ sx (Acc.intro l accl) (hu.step (bstep_bapps_left l sx))
      · exact ihl _ sl' (hu.step (bstep_bapps_list x sl'))

theorem bsn_W_bapps {bs : Basis} (_hW : bs .W = true) :
    ∀ {x}, BSN bs x → ∀ {y}, BSN bs y → ∀ {l}, BListSN bs l →
    BSN bs (bapps ((x ⋄ y) ⋄ y) l) → BSN bs (bapps (cW ⋄ x ⋄ y) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro y hy; induction hy with
    | intro y accy ihy =>
      intro l hl; induction hl with
      | intro l accl ihl =>
        intro hu
        refine Acc.intro _ (fun v hs => ?_)
        rcases bstep_bapps_saturated (.inr (.inl ⟨x, y, rfl⟩)) hs with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
        · cases sr' with
          | W _ _ _ => exact hu
          | appL _ s1 =>
            cases s1 with
            | appL _ s2 => cases s2
            | appR _ sx =>
              exact ihx _ sx (Acc.intro y accy) (Acc.intro l accl)
                (hu.step (bstep_bapps_left l (.appL y (.appL y sx))))
          | appR _ sy =>
            exact ihy _ sy (Acc.intro l accl)
              (hu.steps (.step (bstep_bapps_left l (.appL y (.appR x sy)))
                (.step (bstep_bapps_left l (.appR (x ⋄ _) sy)) (.refl _))))
        · exact ihl _ sl' (hu.step (bstep_bapps_list ((x ⋄ y) ⋄ y) sl'))

theorem bsn_T_bapps {bs : Basis} (_hT : bs .T = true) :
    ∀ {x}, BSN bs x → ∀ {y}, BSN bs y → ∀ {l}, BListSN bs l →
    BSN bs (bapps (y ⋄ x) l) → BSN bs (bapps (cT ⋄ x ⋄ y) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro y hy; induction hy with
    | intro y accy ihy =>
      intro l hl; induction hl with
      | intro l accl ihl =>
        intro hu
        refine Acc.intro _ (fun v hs => ?_)
        rcases bstep_bapps_saturated (.inr (.inr (.inl ⟨x, y, rfl⟩))) hs with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
        · cases sr' with
          | T _ _ _ => exact hu
          | appL _ s1 =>
            cases s1 with
            | appL _ s2 => cases s2
            | appR _ sx =>
              exact ihx _ sx (Acc.intro y accy) (Acc.intro l accl)
                (hu.step (bstep_bapps_left l (.appR y sx)))
          | appR _ sy =>
            exact ihy _ sy (Acc.intro l accl)
              (hu.step (bstep_bapps_left l (.appL x sy)))
        · exact ihl _ sl' (hu.step (bstep_bapps_list (y ⋄ x) sl'))

theorem bsn_S_bapps {bs : Basis} (_hS : bs .S = true) :
    ∀ {x}, BSN bs x → ∀ {y}, BSN bs y → ∀ {z}, BSN bs z → ∀ {l}, BListSN bs l →
    BSN bs (bapps ((x ⋄ z) ⋄ (y ⋄ z)) l) → BSN bs (bapps (cS ⋄ x ⋄ y ⋄ z) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro y hy; induction hy with
    | intro y accy ihy =>
      intro z hz; induction hz with
      | intro z accz ihz =>
        intro l hl; induction hl with
        | intro l accl ihl =>
          intro hu
          refine Acc.intro _ (fun v hs => ?_)
          rcases bstep_bapps_saturated (.inr (.inr (.inr (.inl ⟨x, y, z, rfl⟩)))) hs with
            ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
          · cases sr' with
            | S _ _ _ _ => exact hu
            | appL _ s1 =>
              cases s1 with
              | appL _ s2 =>
                cases s2 with
                | appL _ s3 => cases s3
                | appR _ sx =>
                  exact ihx _ sx (Acc.intro y accy) (Acc.intro z accz) (Acc.intro l accl)
                    (hu.step (bstep_bapps_left l (.appL (y ⋄ z) (.appL z sx))))
              | appR _ sy =>
                exact ihy _ sy (Acc.intro z accz) (Acc.intro l accl)
                  (hu.step (bstep_bapps_left l (.appR (x ⋄ z) (.appL z sy))))
            | appR _ sz =>
              exact ihz _ sz (Acc.intro l accl)
                (hu.steps (.step (bstep_bapps_left l (.appL (y ⋄ z) (.appR x sz)))
                  (.step (bstep_bapps_left l (.appR (x ⋄ _) (.appR y sz))) (.refl _))))
          · exact ihl _ sl' (hu.step (bstep_bapps_list ((x ⋄ z) ⋄ (y ⋄ z)) sl'))

theorem bsn_B_bapps {bs : Basis} (_hB : bs .B = true) :
    ∀ {x}, BSN bs x → ∀ {y}, BSN bs y → ∀ {z}, BSN bs z → ∀ {l}, BListSN bs l →
    BSN bs (bapps (x ⋄ (y ⋄ z)) l) → BSN bs (bapps (cB ⋄ x ⋄ y ⋄ z) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro y hy; induction hy with
    | intro y accy ihy =>
      intro z hz; induction hz with
      | intro z accz ihz =>
        intro l hl; induction hl with
        | intro l accl ihl =>
          intro hu
          refine Acc.intro _ (fun v hs => ?_)
          rcases bstep_bapps_saturated (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, rfl⟩))))) hs with
            ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
          · cases sr' with
            | B _ _ _ _ => exact hu
            | appL _ s1 =>
              cases s1 with
              | appL _ s2 =>
                cases s2 with
                | appL _ s3 => cases s3
                | appR _ sx =>
                  exact ihx _ sx (Acc.intro y accy) (Acc.intro z accz) (Acc.intro l accl)
                    (hu.step (bstep_bapps_left l (.appL (y ⋄ z) sx)))
              | appR _ sy =>
                exact ihy _ sy (Acc.intro z accz) (Acc.intro l accl)
                  (hu.step (bstep_bapps_left l (.appR x (.appL z sy))))
            | appR _ sz =>
              exact ihz _ sz (Acc.intro l accl)
                (hu.step (bstep_bapps_left l (.appR x (.appR y sz))))
          · exact ihl _ sl' (hu.step (bstep_bapps_list (x ⋄ (y ⋄ z)) sl'))

theorem bsn_C_bapps {bs : Basis} (_hC : bs .C = true) :
    ∀ {x}, BSN bs x → ∀ {y}, BSN bs y → ∀ {z}, BSN bs z → ∀ {l}, BListSN bs l →
    BSN bs (bapps ((x ⋄ z) ⋄ y) l) → BSN bs (bapps (cC ⋄ x ⋄ y ⋄ z) l) := by
  intro x hx; induction hx with
  | intro x _ ihx =>
    intro y hy; induction hy with
    | intro y accy ihy =>
      intro z hz; induction hz with
      | intro z accz ihz =>
        intro l hl; induction hl with
        | intro l accl ihl =>
          intro hu
          refine Acc.intro _ (fun v hs => ?_)
          rcases bstep_bapps_saturated (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, rfl⟩)))))) hs with
            ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
          · cases sr' with
            | C _ _ _ _ => exact hu
            | appL _ s1 =>
              cases s1 with
              | appL _ s2 =>
                cases s2 with
                | appL _ s3 => cases s3
                | appR _ sx =>
                  exact ihx _ sx (Acc.intro y accy) (Acc.intro z accz) (Acc.intro l accl)
                    (hu.step (bstep_bapps_left l (.appL y (.appL z sx))))
              | appR _ sy =>
                exact ihy _ sy (Acc.intro z accz) (Acc.intro l accl)
                  (hu.step (bstep_bapps_left l (.appR (x ⋄ z) sy)))
            | appR _ sz =>
              exact ihz _ sz (Acc.intro l accl)
                (hu.step (bstep_bapps_left l (.appL y (.appR x sz))))
          · exact ihl _ sl' (hu.step (bstep_bapps_list ((x ⋄ z) ⋄ y) sl'))

theorem bsn_J_bapps {bs : Basis} (_hJ : bs .J = true) :
    ∀ {a}, BSN bs a → ∀ {b}, BSN bs b → ∀ {c}, BSN bs c → ∀ {d}, BSN bs d →
    ∀ {l}, BListSN bs l →
    BSN bs (bapps ((a ⋄ b) ⋄ ((a ⋄ d) ⋄ c)) l) → BSN bs (bapps (cJ ⋄ a ⋄ b ⋄ c ⋄ d) l) := by
  intro a ha; induction ha with
  | intro a _ iha =>
    intro b hb; induction hb with
    | intro b accb ihb =>
      intro c hc; induction hc with
      | intro c accc ihc =>
        intro d hd; induction hd with
        | intro d accd ihd =>
          intro l hl; induction hl with
          | intro l accl ihl =>
            intro hu
            refine Acc.intro _ (fun v hs => ?_)
            rcases bstep_bapps_saturated (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, b, c, d, rfl⟩)))))) hs with
              ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
            · cases sr' with
              | J _ _ _ _ _ => exact hu
              | appL _ s1 =>
                cases s1 with
                | appL _ s2 =>
                  cases s2 with
                  | appL _ s3 =>
                    cases s3 with
                    | appL _ s4 => cases s4
                    | appR _ sa =>
                      exact iha _ sa (Acc.intro b accb) (Acc.intro c accc) (Acc.intro d accd)
                        (Acc.intro l accl)
                        (hu.steps (.step (bstep_bapps_left l (.appL ((a ⋄ d) ⋄ c) (.appL b sa)))
                          (.step (bstep_bapps_left l (.appR (_ ⋄ b) (.appL c (.appL d sa)))) (.refl _))))
                  | appR _ sb =>
                    exact ihb _ sb (Acc.intro c accc) (Acc.intro d accd) (Acc.intro l accl)
                      (hu.step (bstep_bapps_left l (.appL ((a ⋄ d) ⋄ c) (.appR a sb))))
                | appR _ sc =>
                  exact ihc _ sc (Acc.intro d accd) (Acc.intro l accl)
                    (hu.step (bstep_bapps_left l (.appR (a ⋄ b) (.appR (a ⋄ d) sc))))
              | appR _ sd =>
                exact ihd _ sd (Acc.intro l accl)
                  (hu.step (bstep_bapps_left l (.appR (a ⋄ b) (.appL c (.appR a sd)))))
            · exact ihl _ sl' (hu.step (bstep_bapps_list ((a ⋄ b) ⋄ ((a ⋄ d) ⋄ c)) sl'))

/-- Backward `BSN` preservation along any leftmost weak head step `BHStep bs`. -/
theorem bsn_bhstep_back {bs : Basis} {t u : BTerm} (h : BHStep bs t u) (hu : BSN bs u) :
    BSN bs t := by
  have haux : ∀ {t u}, BHStep bs t u → ∀ (l : List BTerm), BSN bs (bapps u l) → BSN bs (bapps t l) := by
    intro t u hs
    induction hs with
    | I x hI =>
      intro l hu
      exact bsn_I_bapps hI (bsn_bapps_head hu) (bsn_bapps_listSN hu) hu
    | W x y hW =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_W_bapps hW (bsn_appL (bsn_appL hh)) (bsn_appR hh) (bsn_bapps_listSN hu) hu
    | T x y hT =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_T_bapps hT (bsn_appR hh) (bsn_appL hh) (bsn_bapps_listSN hu) hu
    | S x y z hS =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_S_bapps hS (bsn_appL (bsn_appL hh)) (bsn_appL (bsn_appR hh))
        (bsn_appR (bsn_appL hh)) (bsn_bapps_listSN hu) hu
    | B x y z hB =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_B_bapps hB (bsn_appL hh) (bsn_appL (bsn_appR hh))
        (bsn_appR (bsn_appR hh)) (bsn_bapps_listSN hu) hu
    | C x y z hC =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_C_bapps hC (bsn_appL (bsn_appL hh)) (bsn_appR hh)
        (bsn_appR (bsn_appL hh)) (bsn_bapps_listSN hu) hu
    | J a b c d hJ =>
      intro l hu
      have hh := bsn_bapps_head hu
      exact bsn_J_bapps hJ (bsn_appL (bsn_appL hh)) (bsn_appR (bsn_appL hh))
        (bsn_appR (bsn_appR hh)) (bsn_appR (bsn_appL (bsn_appR hh)))
        (bsn_bapps_listSN hu) hu
    | left a _ ih =>
      intro l hu
      exact ih (a :: l) hu
  exact haux h [] hu

theorem bsn_bhsteps_back {bs : Basis} {t u : BTerm} (h : BHSteps bs t u) (hu : BSN bs u) :
    BSN bs t := by
  induction h with
  | refl _ => exact hu
  | step s _ ih => exact bsn_bhstep_back s (ih hu)

/-- **Church's Conservation Theorem (Combinatory Logic)**: for EVERY non-erasing basis `bs` on
the 3-axis cube (`{S}`, `{S, I}`, `{S, B, I}`, `{S, B, W, I}`, `{S, B, C, I}`, `{J, I}`),
weak normalization implies strong normalization (`BWN bs t → BSN bs t`). -/
theorem bwn_to_bsn {bs : Basis} {t : BTerm} (h : BWN bs t) : BSN bs t := by
  have haux : ∀ (N : Nat) (t n : BTerm), bsize n ≤ N → BSteps bs t n → Normal bs n → BSN bs t := by
    intro N
    induction N with
    | zero =>
      intro _ n hsz _ _
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (bsize_pos n) hsz))
    | succ N ih =>
      intro t n hsz hsteps hnorm
      obtain ⟨w, hw, hint⟩ := bsteps_standard hsteps
      obtain ⟨head, l, nl, rfl, _, _, hinert, hargs⟩ := bintSteps_normal_spine hint hnorm
      have hl_sn : BListSN bs l := bListSN_of_forall (fun a ha => by
        obtain ⟨na, hana, hna_norm, hlt⟩ := hargs a ha
        exact ih a na (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hsz)) hana hna_norm)
      exact bsn_bhsteps_back hw (bsn_bapps_inert hinert hl_sn)
  obtain ⟨n, hn, hnorm⟩ := h
  exact haux (bsize n) t n (Nat.le_refl _) hn hnorm

/-- **Church's Conservation Theorem (`BWN bs t ↔ BSN bs t`)** across all non-erasing bases. -/
theorem bwn_iff_bsn (bs : Basis) (t : BTerm) : BWN bs t ↔ BSN bs t :=
  ⟨bwn_to_bsn, bsn_to_bwn⟩

/-- Non-erasing backward SN preservation under ANY single step `BStep bs`. -/
theorem bsn_bstep_back {bs : Basis} {t u : BTerm} (h : BStep bs t u) (hu : BSN bs u) :
    BSN bs t := by
  obtain ⟨n, hn, hnorm⟩ := bsn_to_bwn hu
  exact bwn_to_bsn ⟨n, .step h hn, hnorm⟩

/-! ### Sharp Contrast with `K` on `Ski.Term`: `K ⬝ I ⬝ Ω` is WN but NOT SN -/

/-- Strong normalization on `Ski.Term` under full weak reduction `WStep`. -/
def TermSN (t : Term) : Prop := Acc (fun u t => WStep t u) t

/-- Weak normalization on `Ski.Term` under `WSteps`. -/
def TermWN (t : Term) : Prop := ∃ u, WSteps t u ∧ ∀ v, ¬ WStep u v

theorem termSN_appR {f a : Term} (h : TermSN (f ⬝ a)) : TermSN a := by
  have haux : ∀ {t}, TermSN t → ∀ {f a}, t = f ⬝ a → TermSN a := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      intro f a heq
      subst heq
      exact Acc.intro a (fun a' ha => ih (f ⬝ a') (.right f ha) rfl)
  exact haux h rfl

theorem termSN_wsteps {t u : Term} (ht : TermSN t) (h : WSteps t u) : TermSN u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (Acc.inv ht s)

/-- **Sharp contrast with `K`**: `K ⬝ I ⬝ Ω` is weakly normalizing (`K ⬝ I ⬝ Ω → I`) yet NOT
strongly normalizing (because `Ω` has a 3-step `WStep` cycle). -/
theorem wn_not_sn_with_K :
    TermWN (Term.K ⬝ Term.I ⬝ WeakBases.omega_term) ∧
    ¬ TermSN (Term.K ⬝ Term.I ⬝ WeakBases.omega_term) := by
  constructor
  · exact ⟨Term.I, .step (.K Term.I WeakBases.omega_term) (.refl _), fun _ h => by cases h⟩
  · intro hsn
    have h_om : TermSN WeakBases.omega_term := termSN_appR hsn
    have haux : ∀ {t}, TermSN t → t ≠ WeakBases.omega_term := by
      intro t ht
      induction ht with
      | intro t hacc ih =>
        intro heq
        subst heq
        obtain ⟨u, h1, h2⟩ := WeakBases.omega_wstep_cycle
        -- Step 1: `omega_term → u` gives `Acc` at `u`; walk `h2 : WSteps u omega_term`!
        have hstep_ih : ∀ {a b}, TermSN a → WSteps a b → (∀ c, WStep a c → c ≠ WeakBases.omega_term) →
            b ≠ WeakBases.omega_term → False → False := fun _ _ _ _ h => h
        clear hstep_ih
        -- Even simpler: prove `∀ t, TermSN t → ∀ u, WSteps t u → u ≠ WeakBases.omega_term`?
        -- No, `hacc u h1` gives `TermSN u`, and `ih u h1` gives `u ≠ omega_term`;
        -- just induct on `Acc (fun v t => ∃ c, WStep t c ∧ WSteps c v) t`!
        have hplus : ∀ {a}, TermSN a → ∀ {b}, WSteps a b → b = WeakBases.omega_term →
            ∀ {c}, WStep b c → False := by
          intro a ha
          induction ha with
          | intro a _ iha =>
            intro b hab hb c hbc
            cases hab with
            | refl _ =>
              subst hb
              exact iha u h1 h2 rfl h1
            | step s hrest =>
              exact iha _ s hrest hb hbc
        exact hplus (hacc u h1) h2 rfl h1
    exact haux h_om rfl

end Part1CombConservation

/-! ## Part 2: Church's Conservation Theorem in $\lambda I$ (`HasLnf t ↔ LSN t`) & $\lambda I$-Solvability vs. HNF -/

section Part2LamIConservation

/-- Inductive strong normalization for `Lam` under full β-reduction `LStep`. -/
def LSN (t : Lam) : Prop := Acc (fun u t => LStep t u) t

theorem LSN.step {t u : Lam} (ht : LSN t) (h : LStep t u) : LSN u := Acc.inv ht h

theorem LSN.steps {t u : Lam} (ht : LSN t) (h : LSteps t u) : LSN u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (ht.step s)

theorem lsn_of_normal {t : Lam} (hn : LNormal t) : LSN t :=
  Acc.intro t (fun _ s => absurd s (hn _))

theorem lsn_appL {f a : Lam} (h : LSN (.app f a)) : LSN f := by
  have haux : ∀ {t}, LSN t → ∀ {f a}, t = .app f a → LSN f := by
    intro t ht; induction ht with
    | intro t _ ih =>
      intro f a heq; subst heq
      exact Acc.intro f (fun f' hf => ih (.app f' a) (.appL a hf) rfl)
  exact haux h rfl

theorem lsn_appR {f a : Lam} (h : LSN (.app f a)) : LSN a := by
  have haux : ∀ {t}, LSN t → ∀ {f a}, t = .app f a → LSN a := by
    intro t ht; induction ht with
    | intro t _ ih =>
      intro f a heq; subst heq
      exact Acc.intro a (fun a' ha => ih (.app f a') (.appR f ha) rfl)
  exact haux h rfl

theorem lsn_lam_inv {b : Lam} (h : LSN (.lam b)) : LSN b := by
  have haux : ∀ {t}, LSN t → ∀ {b}, t = .lam b → LSN b := by
    intro t ht; induction ht with
    | intro t _ ih =>
      intro b heq; subst heq
      exact Acc.intro b (fun b' hb => ih (Lam.lam b') (LStep.lam hb) rfl)
  exact haux h rfl

theorem lsn_lam {b : Lam} (h : LSN b) : LSN (.lam b) := by
  induction h with
  | intro b _ ih =>
    refine Acc.intro (Lam.lam b) (fun u hs => ?_)
    cases hs with
    | lam sb => exact ih _ sb

theorem lsn_lapps_head {f : Lam} {l : List Lam} (h : LSN (lapps f l)) : LSN f := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih => exact lsn_appL (ih h)

/-- Every strongly normalizing `Lam` term is weakly normalizing (constructive via `lstep?`). -/
theorem lsn_to_hasLnf {t : Lam} (h : LSN t) : HasLnf t := by
  induction h with
  | intro t _ ih =>
    cases hst : lstep? t with
    | none => exact ⟨t, .refl t, lstep?_none hst⟩
    | some u =>
      have s := lstep?_sound hst
      obtain ⟨n, hn, hnorm⟩ := ih u s
      exact ⟨n, .step s hn, hnorm⟩

/-- One-step β-reduction inside a list of `Lam` arguments. -/
inductive LListStep : List Lam → List Lam → Prop
  | head {a a' : Lam} (l : List Lam) : LStep a a' → LListStep (a :: l) (a' :: l)
  | tail (a : Lam) {l l' : List Lam} : LListStep l l' → LListStep (a :: l) (a :: l')

def LListSN (l : List Lam) : Prop := Acc (fun l' l => LListStep l l') l

theorem lListSN_nil : LListSN [] := Acc.intro [] (fun _ h => by cases h)

theorem lListSN_cons {a : Lam} (ha : LSN a) : ∀ {l : List Lam}, LListSN l → LListSN (a :: l) := by
  induction ha with
  | intro a _ iha =>
    intro l hl; induction hl with
    | intro l accl ihl =>
      refine Acc.intro (a :: l) (fun l' hs => ?_)
      cases hs with
      | head _ sa => exact iha _ sa (Acc.intro l accl)
      | tail _ sl => exact ihl _ sl

theorem lListSN_of_forall : ∀ {l : List Lam}, (∀ a ∈ l, LSN a) → LListSN l
  | [], _ => lListSN_nil
  | a :: _, h =>
    lListSN_cons (h a (List.mem_cons_self ..))
      (lListSN_of_forall (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem lsn_lapps_listSN {f : Lam} {l : List Lam} (h : LSN (lapps f l)) : LListSN l := by
  apply lListSN_of_forall
  induction l generalizing f with
  | nil => intro _ hx; cases hx
  | cons x l ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact lsn_appR (lsn_lapps_head h)
    · exact ih h a hmem

theorem lapps_append (f : Lam) (l1 l2 : List Lam) :
    lapps f (l1 ++ l2) = lapps (lapps f l1) l2 := by
  induction l1 generalizing f with
  | nil => rfl
  | cons a l1 ih => exact ih (.app f a)

theorem lstep_lapps_left {f f' : Lam} (l : List Lam) (h : LStep f f') :
    LStep (lapps f l) (lapps f' l) := by
  induction l generalizing f f' with
  | nil => exact h
  | cons a l ih => exact ih (.appL a h)

theorem lsteps_lapps_left {f f' : Lam} (l : List Lam) (h : LSteps f f') :
    LSteps (lapps f l) (lapps f' l) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (lstep_lapps_left l s) ih

theorem lstep_lapps_list (f : Lam) {l l' : List Lam} (h : LListStep l l') :
    LStep (lapps f l) (lapps f l') := by
  induction h generalizing f with
  | head l s => exact lstep_lapps_left l (.appR f s)
  | tail a _ ih => exact ih (.app f a)

/-- Weak head β-reduction `LHStep` on `Lam`. -/
inductive LHStep : Lam → Lam → Prop
  | beta (b a : Lam) : LHStep (.app (.lam b) a) (sub (beta1 a) b)
  | appL {f f' : Lam} (a : Lam) : LHStep f f' → LHStep (.app f a) (.app f' a)

inductive LHSteps : Lam → Lam → Prop
  | refl (t : Lam) : LHSteps t t
  | step {t u v : Lam} : LHStep t u → LHSteps u v → LHSteps t v

theorem LHSteps.trans {a b c : Lam} (h1 : LHSteps a b) (h2 : LHSteps b c) : LHSteps a c := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem lhstep_lstep {t u : Lam} (h : LHStep t u) : LStep t u := by
  induction h with
  | beta b a => exact .beta b a
  | appL a _ ih => exact .appL a ih

theorem lhsteps_appL (a : Lam) {f f' : Lam} (h : LHSteps f f') :
    LHSteps (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

/-- Internal parallel reduction `LIntPar` (preserves spine head `.var`/`.lam` without contracting
a head β-redex). -/
inductive LIntPar : Lam → Lam → Prop
  | var (n : Nat) : LIntPar (.var n) (.var n)
  | lam {b b' : Lam} : LPar b b' → LIntPar (.lam b) (.lam b')
  | app {f f' a a' : Lam} : LIntPar f f' → LPar a a' → LIntPar (.app f a) (.app f' a')

inductive LIntPars : Lam → Lam → Prop
  | refl (t : Lam) : LIntPars t t
  | step {t u v : Lam} : LIntPar t u → LIntPars u v → LIntPars t v

inductive LIntSteps : Lam → Lam → Prop
  | var (n : Nat) : LIntSteps (.var n) (.var n)
  | lam {b b' : Lam} : LSteps b b' → LIntSteps (.lam b) (.lam b')
  | app {f f' a a' : Lam} : LIntSteps f f' → LSteps a a' → LIntSteps (.app f a) (.app f' a')

theorem LIntSteps.refl : ∀ t : Lam, LIntSteps t t
  | .var n => .var n
  | .lam b => .lam (.refl b)
  | .app f a => .app (LIntSteps.refl f) (.refl a)

theorem LIntSteps.trans {a b c : Lam} (h1 : LIntSteps a b) (h2 : LIntSteps b c) : LIntSteps a c := by
  induction h1 generalizing c with
  | var _ => exact h2
  | lam hb =>
    cases h2 with
    | lam hb2 => exact .lam (hb.trans hb2)
  | app _ ha ihf =>
    cases h2 with
    | app hf2 ha2 => exact .app (ihf hf2) (ha.trans ha2)

theorem lintSteps_of_lintPar {t u : Lam} (h : LIntPar t u) : LIntSteps t u := by
  induction h with
  | var n => exact .var n
  | lam hb => exact .lam hb.steps
  | app _ ha ih => exact .app ih ha.steps

theorem lintSteps_of_lintPars {t u : Lam} (h : LIntPars t u) : LIntSteps t u := by
  induction h with
  | refl t => exact LIntSteps.refl t
  | step h1 _ ih => exact (lintSteps_of_lintPar h1).trans ih

/-- Takahashi substitution-factorization for `LPar`: every `sub σ b ⇒ sub σ' b'` factors into
weak head β-steps followed by `LIntPar`. -/
theorem lpar_sub_factor {b b' : Lam} (hb : LPar b b') :
    ∀ {σ σ' : Nat → Lam},
      (∀ n, LPar (σ n) (σ' n)) →
      (∀ n, ∃ w, LHSteps (σ n) w ∧ LIntPar w (σ' n)) →
      ∃ w, LHSteps (sub σ b) w ∧ LIntPar w (sub σ' b') := by
  induction hb with
  | var n =>
    intro σ σ' _ hfac
    exact hfac n
  | lam hc =>
    intro σ σ' hpar _
    exact ⟨.lam (sub (up σ) _), .refl _, .lam (LPar.sub hc (LPar.up hpar))⟩
  | app hf ha ihf _ =>
    intro σ σ' hpar hfac
    obtain ⟨w1, hs1, hi1⟩ := ihf hpar hfac
    exact ⟨.app w1 (sub σ _), lhsteps_appL _ hs1, .app hi1 (LPar.sub ha hpar)⟩
  | @beta c c' d d' hc hd ihc ihd =>
    intro σ σ' hpar hfac
    obtain ⟨wd, hsd, hid⟩ := ihd hpar hfac
    let τ : Nat → Lam := fun k => match k with | 0 => sub σ d | k + 1 => σ k
    let τ' : Nat → Lam := fun k => match k with | 0 => sub σ' d' | k + 1 => σ' k
    have hτ_par : ∀ n, LPar (τ n) (τ' n) := by
      intro n; cases n with
      | zero => exact LPar.sub hd hpar
      | succ k => exact hpar k
    have hτ_fac : ∀ n, ∃ w, LHSteps (τ n) w ∧ LIntPar w (τ' n) := by
      intro n; cases n with
      | zero => exact ⟨wd, hsd, hid⟩
      | succ k => exact hfac k
    obtain ⟨w, hs, hi⟩ := ihc hτ_par hτ_fac
    have hsub1 : sub (beta1 (sub σ d)) (sub (up σ) c) = sub τ c := by
      rw [sub_sub]
      congr 1; funext k; cases k with
      | zero => rfl
      | succ j =>
        change sub (beta1 (sub σ d)) (ren Nat.succ (σ j)) = σ j
        rw [sub_ren]
        exact sub_var (σ j)
    have hsub2 : sub (beta1 (sub σ' d')) (sub (up σ') c') = sub τ' c' := by
      rw [sub_sub]
      congr 1; funext k; cases k with
      | zero => rfl
      | succ j =>
        change sub (beta1 (sub σ' d')) (ren Nat.succ (σ' j)) = σ' j
        rw [sub_ren]
        exact sub_var (σ' j)
    refine ⟨w, .step (.beta _ _) (by rw [hsub1]; exact hs), ?_⟩
    rw [sub_beta1]
    rw [hsub2]
    exact hi

theorem lpar_factor {t u : Lam} (h : LPar t u) : ∃ w, LHSteps t w ∧ LIntPar w u := by
  have := lpar_sub_factor h (σ := Lam.var) (σ' := Lam.var)
    (fun n => .var n) (fun n => ⟨.var n, .refl _, .var n⟩)
  rw [sub_var, sub_var] at this
  exact this

/-- Postponement of `LIntPar` past `LHStep`. -/
theorem lintPar_lhstep_postpone {t u v : Lam} (hi : LIntPar t u) (hs : LHStep u v) :
    ∃ w, LHSteps t w ∧ LPar w v := by
  induction hs generalizing t with
  | beta b' a' =>
    cases hi with
    | app hf ha =>
      cases hf with
      | lam hb =>
        exact ⟨sub (beta1 _) _, .step (.beta _ _) (.refl _), LPar.sub hb (beta1_par ha)⟩
  | appL a' _ ih =>
    cases hi with
    | app hf ha =>
      obtain ⟨w1, hs1, hp1⟩ := ih hf
      exact ⟨.app w1 _, lhsteps_appL _ hs1, .app hp1 ha⟩

theorem lintPar_lhsteps_postpone {t u v : Lam} (hi : LIntPar t u) (hs : LHSteps u v) :
    ∃ w, LHSteps t w ∧ LIntPar w v := by
  induction hs generalizing t with
  | refl _ => exact ⟨t, .refl t, hi⟩
  | step s _ ih =>
    obtain ⟨w1, hs1, hp1⟩ := lintPar_lhstep_postpone hi s
    obtain ⟨w2, hs2, hi2⟩ := lpar_factor hp1
    obtain ⟨w3, hs3, hi3⟩ := ih hi2
    exact ⟨w3, hs1.trans (hs2.trans hs3), hi3⟩

/-- **Standardization for `Lam`**: every `LSteps t u` factors as `LHSteps t w` followed by
`LIntSteps w u`. -/
theorem lsteps_standard {t u : Lam} (h : LSteps t u) :
    ∃ w, LHSteps t w ∧ LIntSteps w u := by
  have haux : ∀ {a b}, LSteps a b → ∃ w, LHSteps a w ∧ LIntPars w b := by
    intro a b hab
    induction hab with
    | refl a => exact ⟨a, .refl a, .refl a⟩
    | step s _ ih =>
      obtain ⟨w1, hs1, hi1⟩ := lpar_factor s.par
      obtain ⟨w2, hs2, hi2⟩ := ih
      obtain ⟨w3, hs3, hi3⟩ := lintPar_lhsteps_postpone hi1 hs2
      exact ⟨w3, hs1.trans hs3, .step hi3 hi2⟩
  obtain ⟨w, hs, hip⟩ := haux h
  exact ⟨w, hs, lintSteps_of_lintPars hip⟩

/-- Renaming preserves `LStep`. -/
theorem lstep_ren {t t' : Lam} (h : LStep t t') : ∀ ξ : Nat → Nat, LStep (ren ξ t) (ren ξ t') := by
  induction h with
  | beta b a =>
    intro ξ
    rw [ren_beta1]
    exact .beta _ _
  | appL a _ ih => intro ξ; exact .appL _ (ih ξ)
  | appR f _ ih => intro ξ; exact .appR _ (ih ξ)
  | lam _ ih => intro ξ; exact .lam (ih (upr ξ))

/-- Substitution into a stepping body preserves `LStep`. -/
theorem lstep_sub_body {b b' : Lam} (h : LStep b b') :
    ∀ σ : Nat → Lam, LStep (sub σ b) (sub σ b') := by
  induction h with
  | beta c a =>
    intro σ
    rw [sub_beta1]
    exact .beta _ _
  | appL a _ ih => intro σ; exact .appL _ (ih σ)
  | appR f _ ih => intro σ; exact .appR _ (ih σ)
  | lam _ ih => intro σ; exact .lam (ih (up σ))

/-- Non-empty multi-step β-reduction (`≥ 1` step). -/
def LStepsPlus (t u : Lam) : Prop := ∃ v, LStep t v ∧ LSteps v u

theorem LStepsPlus.appL (a : Lam) {f f' : Lam} (h : LStepsPlus f f') :
    LStepsPlus (.app f a) (.app f' a) := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨.app v a, .appL a h1, LSteps.appL a h2⟩

theorem LStepsPlus.appR (f : Lam) {a a' : Lam} (h : LStepsPlus a a') :
    LStepsPlus (.app f a) (.app f a') := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨.app f v, .appR f h1, LSteps.appR f h2⟩

theorem LStepsPlus.lam {b b' : Lam} (h : LStepsPlus b b') :
    LStepsPlus (.lam b) (.lam b') := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨.lam v, .lam h1, LSteps.lam h2⟩

theorem LStepsPlus.trans_steps {a b c : Lam} (h1 : LStepsPlus a b) (h2 : LSteps b c) :
    LStepsPlus a c := by
  obtain ⟨v, s, hs⟩ := h1
  exact ⟨v, s, hs.trans h2⟩

theorem LSteps.trans_plus {a b c : Lam} (h1 : LSteps a b) (h2 : LStepsPlus b c) :
    LStepsPlus a c := by
  cases h1 with
  | refl _ => exact h2
  | step s hrest =>
    obtain ⟨v, s2, h3⟩ := h2
    exact ⟨_, s, hrest.trans (.step s2 h3)⟩

/-- **Non-erasing substitution step simulation**: if variable `k` occurs free in `b`, and `σ k`
steps to `τ k` (with `σ n = τ n` for `n ≠ k`), then `sub σ b` takes **at least one** β-step
to `sub τ b`. -/
theorem lstep_sub_pos : ∀ (b : Lam) (k : Nat) (σ τ : Nat → Lam),
    LStep (σ k) (τ k) → (∀ n, n ≠ k → σ n = τ n) →
    hasFree k b = true → LStepsPlus (sub σ b) (sub τ b)
  | .var m, k, σ, τ, hstep, _, hfree => by
    simp only [hasFree, beq_iff_eq] at hfree
    subst hfree
    exact ⟨τ m, hstep, .refl _⟩
  | .app f a, k, σ, τ, hstep, heq, hfree => by
    have hpar_sub : ∀ t, LSteps (sub σ t) (sub τ t) := fun t =>
      (LPar.sub (LPar.refl t) (fun n =>
        if hn : n = k then hn ▸ hstep.par else (heq n hn) ▸ LPar.refl (σ n))).steps
    simp only [hasFree, Bool.or_eq_true] at hfree
    rcases hfree with hf | ha
    · exact (lstep_sub_pos f k σ τ hstep heq hf).appL (sub σ a) |>.trans_steps
        (LSteps.appR (sub τ f) (hpar_sub a))
    · exact LSteps.trans_plus (LSteps.appL (sub σ a) (hpar_sub f))
        ((lstep_sub_pos a k σ τ hstep heq ha).appR (sub τ f))
  | .lam b, k, σ, τ, hstep, heq, hfree => by
    have hstep' : LStep (up σ (k + 1)) (up τ (k + 1)) := lstep_ren hstep Nat.succ
    have heq' : ∀ n, n ≠ k + 1 → up σ n = up τ n := by
      intro n hn
      cases n with
      | zero => rfl
      | succ j =>
        simp only [up, heq j (fun h => hn (congrArg Nat.succ h))]
    exact (lstep_sub_pos b (k + 1) (up σ) (up τ) hstep' heq' hfree).lam

theorem lsn_plus_acc {t : Lam} (h : LSN t) : Acc (fun u t => LStepsPlus t u) t := by
  induction h with
  | intro t _ ih =>
    refine Acc.intro t (fun u hu => ?_)
    obtain ⟨v, s, hs⟩ := hu
    have hv := ih v s
    clear ih s
    induction hs with
    | refl _ => exact hv
    | step s2 _ ih2 => exact ih2 (Acc.inv hv ⟨_, s2, .refl _⟩)

/-- **Non-erasing substitution descent**: if `hasFree 0 b = true` and `LSN (sub (beta1 a) b)`,
then BOTH `LSN a` AND `LSN b`. -/
theorem lsn_of_sub_hasFree {b a : Lam} (hfree : hasFree 0 b = true)
    (h : LSN (sub (beta1 a) b)) : LSN a ∧ LSN b := by
  constructor
  · have haux : ∀ {u}, Acc (fun v u => LStepsPlus u v) u →
        ∀ {a}, u = sub (beta1 a) b → LSN a := by
      intro u hu
      induction hu with
      | intro u _ ih =>
        intro a heq; subst heq
        refine Acc.intro a (fun a' ha' => ?_)
        have hplus : LStepsPlus (sub (beta1 a) b) (sub (beta1 a') b) :=
          lstep_sub_pos b 0 (beta1 a) (beta1 a') ha' (fun n hn => by cases n with | zero => exact absurd rfl hn | succ _ => rfl) hfree
        exact ih _ hplus rfl
    exact haux (lsn_plus_acc h) rfl
  · have haux : ∀ {u}, LSN u → ∀ {b}, u = sub (beta1 a) b → LSN b := by
      intro u hu
      induction hu with
      | intro u _ ih =>
        intro b heq; subst heq
        exact Acc.intro b (fun b' hb' => ih _ (lstep_sub_body hb' (beta1 a)) rfl)
    exact haux h rfl

/-- Any `LStep` from a neutral spine `lapps (.var n) l` must step inside `l`. -/
theorem lstep_lapps_var {n : Nat} {l : List Lam} {u : Lam}
    (hs : LStep (lapps (.var n) l) u) :
    ∃ l', LListStep l l' ∧ u = lapps (.var n) l' := by
  induction l using list_snoc_ind generalizing u with
  | hnil => cases hs
  | hsnoc l a ih =>
    rw [lapps_append] at hs; simp only [lapps] at hs
    have hnotlam : ∀ b, lapps (.var n) l ≠ .lam b := by
      intro b heq
      induction l using list_snoc_ind with
      | hnil => cases heq
      | hsnoc l' z _ => rw [lapps_append] at heq; simp only [lapps] at heq; cases heq
    generalize hq : lapps (.var n) l = q at hs
    cases hs with
    | beta b _ => exact absurd hq (hnotlam b)
    | appL _ sf =>
      subst hq
      obtain ⟨l', hl', rfl⟩ := ih sf
      have hls : LListStep (l ++ [a]) (l' ++ [a]) := by
        clear hnotlam ih sf
        induction hl' with
        | head _ s => exact .head _ s
        | tail _ _ ihs => exact .tail _ ihs
      exact ⟨l' ++ [a], hls, by rw [lapps_append]; rfl⟩
    | @appR _ _ a' sa =>
      subst hq
      have hls : LListStep (l ++ [a]) (l ++ [a']) := by
        clear hnotlam ih
        induction l with
        | nil => exact .head [] sa
        | cons x xs ihs => exact .tail x ihs
      exact ⟨l ++ [a'], hls, by rw [lapps_append]; rfl⟩

theorem lsn_lapps_var (n : Nat) {l : List Lam} (hl : LListSN l) : LSN (lapps (.var n) l) := by
  induction hl with
  | intro l _ ih =>
    refine Acc.intro _ (fun u hs => ?_)
    obtain ⟨l', hl', rfl⟩ := lstep_lapps_var hs
    exact ih l' hl'

/-- Any `LStep` from `lapps (.app (.lam b) a) l` is either inside `.app (.lam b) a` (or its
root β-redex) or inside `l`. -/
theorem lstep_lapps_beta {b a : Lam} {l : List Lam} {u : Lam}
    (hs : LStep (lapps (.app (.lam b) a) l) u) :
    (∃ r', LStep (.app (.lam b) a) r' ∧ u = lapps r' l) ∨
    (∃ l', LListStep l l' ∧ u = lapps (.app (.lam b) a) l') := by
  induction l using list_snoc_ind generalizing u with
  | hnil => exact .inl ⟨u, hs, rfl⟩
  | hsnoc l c ih =>
    rw [lapps_append] at hs; simp only [lapps] at hs
    have hnotlam : ∀ d, lapps (.app (.lam b) a) l ≠ .lam d := by
      intro d heq
      induction l using list_snoc_ind with
      | hnil => cases heq
      | hsnoc l' z _ => rw [lapps_append] at heq; simp only [lapps] at heq; cases heq
    generalize hq : lapps (.app (.lam b) a) l = q at hs
    cases hs with
    | beta d _ => exact absurd hq (hnotlam d)
    | appL _ sf =>
      subst hq
      rcases ih sf with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
      · exact .inl ⟨r', sr', by rw [lapps_append]; rfl⟩
      · have hls : LListStep (l ++ [c]) (l' ++ [c]) := by
          clear hnotlam ih sf
          induction sl' with
          | head _ s => exact .head _ s
          | tail _ _ ihs => exact .tail _ ihs
        exact .inr ⟨l' ++ [c], hls, by rw [lapps_append]; rfl⟩
    | @appR _ _ c' sc =>
      subst hq
      have hls : LListStep (l ++ [c]) (l ++ [c']) := by
        clear hnotlam ih
        induction l with
        | nil => exact .head [] sc
        | cons x xs ihs => exact .tail x ihs
      exact .inr ⟨l ++ [c'], hls, by rw [lapps_append]; rfl⟩

/-- Backward `LSN` preservation for any head β-redex `lapps (.app (.lam b) a) l`. -/
theorem lsn_beta_lapps : ∀ {b}, LSN b → ∀ {a}, LSN a → ∀ {l}, LListSN l →
    LSN (lapps (sub (beta1 a) b) l) → LSN (lapps (.app (.lam b) a) l) := by
  intro b hb; induction hb with
  | intro b _ ihb =>
    intro a ha; induction ha with
    | intro a acca iha =>
      intro l hl; induction hl with
      | intro l accl ihl =>
        intro hu
        refine Acc.intro _ (fun v hs => ?_)
        rcases lstep_lapps_beta hs with ⟨r', sr', rfl⟩ | ⟨l', sl', rfl⟩
        · cases sr' with
          | beta _ _ => exact hu
          | appL _ s1 =>
            cases s1 with
            | lam sb =>
              exact ihb _ sb (Acc.intro a acca) (Acc.intro l accl)
                (hu.step (lstep_lapps_left l (lstep_sub_body sb (beta1 a))))
          | appR _ sa =>
            have hsteps : LSteps (lapps (sub (beta1 a) b) l) (lapps (sub (beta1 _) b) l) :=
              lsteps_lapps_left l (LPar.sub (LPar.refl b) (beta1_par sa.par)).steps
            exact iha _ sa (Acc.intro l accl) (hu.steps hsteps)
        · exact ihl _ sl' (hu.step (lstep_lapps_list (sub (beta1 a) b) sl'))

/-- Backward `LSN` preservation along any `LHStep` for an `IsLamI` term. -/
theorem lsn_lhstep_back_lamI {t u : Lam} (hi : IsLamI t) (h : LHStep t u) (hu : LSN u) :
    LSN t := by
  have haux : ∀ {t u}, LHStep t u → ∀ (l : List Lam), IsLamI t →
      LSN (lapps u l) → LSN (lapps t l) := by
    intro t u hs
    induction hs with
    | beta b a =>
      intro l hli hu
      simp only [IsLamI, isLamIB, Bool.and_eq_true] at hli
      have hsub_sn : LSN (sub (beta1 a) b) := lsn_lapps_head hu
      obtain ⟨ha_sn, hb_sn⟩ := lsn_of_sub_hasFree hli.1.1 hsub_sn
      exact lsn_beta_lapps hb_sn ha_sn (lsn_lapps_listSN hu) hu
    | appL a _ ih =>
      intro l hli hu
      simp only [IsLamI, isLamIB, Bool.and_eq_true] at hli
      exact ih (a :: l) hli.1 hu
  exact haux h [] hi hu

theorem lsn_lhsteps_back_lamI {t u : Lam} (hi : IsLamI t) (h : LHSteps t u) (hu : LSN u) :
    LSN t := by
  induction h with
  | refl _ => exact hu
  | step s _ ih =>
    have hi' := isLamI_step hi (lhstep_lstep s)
    exact lsn_lhstep_back_lamI hi s (ih hi' hu)

theorem lsize_pos : ∀ t : Lam, 1 ≤ lsize t
  | .var _ => Nat.le_refl 1
  | .lam b => Nat.le_trans (lsize_pos b) (Nat.le_add_left _ 1)
  | .app f _ => by simp only [lsize]; have := lsize_pos f; omega

/-- Decomposition of `LIntSteps w n` to a normal form `n`: either `w = .lam b` and `n = .lam nb`,
or `w = lapps (.var k) l` and `n = lapps (.var k) nl` (since `n` is normal, `.app (.lam _) _` is
impossible). -/
theorem lintSteps_normal_cases {w n : Lam} (hi : LIntSteps w n) (hn : LNormal n) :
    (∃ b nb, w = .lam b ∧ n = .lam nb ∧ LSteps b nb ∧ LNormal nb ∧ lsize nb < lsize n) ∨
    (∃ k l nl, w = lapps (.var k) l ∧ n = lapps (.var k) nl ∧
      (∀ a ∈ l, ∃ na, LSteps a na ∧ LNormal na ∧ lsize na < lsize n)) := by
  induction hi with
  | var k => exact .inr ⟨k, [], [], rfl, rfl, fun _ ha => by cases ha⟩
  | lam hb =>
    exact .inl ⟨_, _, rfl, rfl, hb, fun u hu => hn _ (.lam hu), by simp only [lsize]; omega⟩
  | @app f f' a a' hf ha ihf =>
    have hnf' : LNormal f' := fun u s => hn _ (.appL a' s)
    have hna' : LNormal a' := fun u s => hn _ (.appR f' s)
    rcases ihf hnf' with ⟨b, nb, _, rfl, _, _, _⟩ | ⟨k, l, nl, rfl, rfl, hargs⟩
    · exact absurd (.beta nb a') (hn _)
    · refine .inr ⟨k, l ++ [a], nl ++ [a'], by rw [lapps_append]; rfl, by rw [lapps_append]; rfl, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxl | rfl
      · obtain ⟨nx, hxn, hnx, hsz⟩ := hargs x hxl
        have hpa := lsize_pos a'
        exact ⟨nx, hxn, hnx, by simp only [lsize]; omega⟩
      · have hpf := lsize_pos (lapps (.var k) nl)
        exact ⟨a', ha, hna', by simp only [lsize]; omega⟩

theorem isLamI_lapps_args {f : Lam} {l : List Lam} (h : IsLamI (lapps f l)) :
    ∀ a ∈ l, IsLamI a := by
  induction l generalizing f with
  | nil => intro _ ha; cases ha
  | cons x l ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · have hfx : IsLamI (.app f a) := by
        clear ih
        have hhead : ∀ (g : Lam) (ys : List Lam), IsLamI (lapps g ys) → IsLamI g := by
          intro g ys
          induction ys generalizing g with
          | nil => intro hg; exact hg
          | cons y ys' ih' =>
            intro hg
            have := ih' (.app g y) hg
            simp only [IsLamI, isLamIB, Bool.and_eq_true] at this
            exact this.1
        exact hhead (.app f a) l h
      simp only [IsLamI, isLamIB, Bool.and_eq_true] at hfx
      exact hfx.2
    · exact ih h a hmem

/-- **Church's Conservation Theorem for $\lambda I$**: every weakly normalizing `IsLamI` term
is strongly normalizing (`HasLnf t → LSN t`). -/
theorem lamI_wn_to_sn {t : Lam} (hi : IsLamI t) (h : HasLnf t) : LSN t := by
  have haux : ∀ (N : Nat) (t n : Lam), lsize n ≤ N → IsLamI t → LSteps t n → LNormal n → LSN t := by
    intro N
    induction N with
    | zero =>
      intro _ n hsz _ _ _
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (lsize_pos n) hsz))
    | succ N ih =>
      intro t n hsz hli hsteps hnorm
      obtain ⟨w, hw, hint⟩ := lsteps_standard hsteps
      have hsteps_tw : LSteps t w := by
        clear hint hnorm hsteps hli
        induction hw with
        | refl _ => exact .refl _
        | step s _ ihs => exact .step (lhstep_lstep s) ihs
      have hli_w : IsLamI w := isLamI_steps hli hsteps_tw
      rcases lintSteps_normal_cases hint hnorm with
        ⟨b, nb, rfl, _, hbnb, hnb_norm, hlt⟩ | ⟨k, l, nl, rfl, _, hargs⟩
      · simp only [IsLamI, isLamIB, Bool.and_eq_true] at hli_w
        exact lsn_lhsteps_back_lamI hli hw
          (lsn_lam (ih b nb (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hsz)) hli_w.2 hbnb hnb_norm))
      · have hl_li := isLamI_lapps_args hli_w
        have hl_sn : LListSN l := lListSN_of_forall (fun a ha => by
          obtain ⟨na, hana, hna_norm, hlt⟩ := hargs a ha
          exact ih a na (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hsz)) (hl_li a ha) hana hna_norm)
        exact lsn_lhsteps_back_lamI hli hw (lsn_lapps_var k hl_sn)
  obtain ⟨n, hn, hnorm⟩ := h
  exact haux (lsize n) t n (Nat.le_refl _) hi hn hnorm

/-- **Church's Conservation Theorem in $\lambda I$ (`HasLnf t ↔ LSN t`)**. -/
theorem lamI_wn_iff_sn {t : Lam} (hi : IsLamI t) : HasLnf t ↔ LSN t :=
  ⟨lamI_wn_to_sn hi, lsn_to_hasLnf⟩

/-- Backward `LSN` preservation under ANY single β-step `LStep` in $\lambda I$. -/
theorem lsn_lstep_back_lamI {t u : Lam} (hi : IsLamI t) (h : LStep t u) (hu : LSN u) : LSN t := by
  obtain ⟨n, hn, hnorm⟩ := lsn_to_hasLnf hu
  exact lamI_wn_to_sn hi ⟨n, .step h hn, hnorm⟩

/-- Every subterm of a weakly normalizing $\lambda I$ application is strongly normalizing. -/
theorem lamI_subterm_wn {f a : Lam} (hi : IsLamI (.app f a)) (h : HasLnf (.app f a)) :
    LSN f ∧ LSN a :=
  have hsn := lamI_wn_to_sn hi h
  ⟨lsn_appL hsn, lsn_appR hsn⟩

/-! ### $\lambda I$-Solvability vs. $\lambda K$ Head Normal Form (`hOmega := λ x. x Ω`) -/

/-- $\lambda I$-solvability: there exist closed `IsLamI` arguments `args` such that
`lapps t args →* I`. -/
def LamISolvable (t : Lam) : Prop :=
  ∃ args : List Lam, (∀ a ∈ args, Closed a ∧ IsLamI a) ∧ LSteps (lapps t args) lamI

theorem isLamI_lapps {f : Lam} {args : List Lam} (hf : IsLamI f) (ha : ∀ a ∈ args, IsLamI a) :
    IsLamI (lapps f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a l ih =>
    apply ih (by simp only [IsLamI, isLamIB, Bool.and_eq_true]; exact ⟨hf, ha a (List.mem_cons_self ..)⟩)
    intro x hx
    exact ha x (List.mem_cons_of_mem a hx)

/-- **$\lambda I$-Solvability Collapse**: every $\lambda I$-solvable `IsLamI` term is
strongly normalizing (hence weakly normalizing). -/
theorem lamI_solvable_implies_sn {t : Lam} (hi : IsLamI t) (hs : LamISolvable t) : LSN t := by
  obtain ⟨args, hargs, hsteps⟩ := hs
  have hli_app : IsLamI (lapps t args) := isLamI_lapps hi (fun a ha => (hargs a ha).2)
  have hsn_app : LSN (lapps t args) := lamI_wn_to_sn hli_app ⟨lamI, hsteps, lamI_normal⟩
  exact lsn_lapps_head hsn_app

/-- Neutral spine with a variable at its leftmost head (`xᵢ M₁ … Mₖ`). -/
def IsHeadVar : Lam → Prop
  | .var _ => True
  | .app f _ => IsHeadVar f
  | .lam _ => False

/-- True head normal form (`λ x₁ … xₙ. xᵢ M₁ … Mₖ`, Barendregt Ch. 2/8). -/
def IsHNF : Lam → Prop
  | .lam b => IsHNF b
  | t => IsHeadVar t

/-- Sharp $\lambda I$ vs. $\lambda K$ witness: `hOmega := λ x. x Ω` (closed, `IsLamI`, genuinely in
head normal form `IsHNF hOmega`, $\lambda K$-solvable via `λ y. I`, yet NOT weakly normalizing
and NOT $\lambda I$-solvable!). -/
def hOmega : Lam := .lam (.app (.var 0) lamOmega)

theorem hOmega_closed_lamI : Closed hOmega ∧ IsLamI hOmega := by
  constructor <;> decide +kernel

/-- `hOmega` is genuinely in head normal form (`λ x. x Ω` has head variable `x`). -/
theorem hOmega_is_hnf : IsHNF hOmega := trivial

/-- `hOmega` is $\lambda K$-solvable via the erasing constant `λ y. I`. -/
theorem hOmega_lamK_solvable : LSteps (.app hOmega (.lam lamI)) lamI :=
  .step (.beta _ _) (.step (.beta _ _) (.refl _))

/-- `hOmega` is NOT weakly normalizing (since `Ω` is a subterm and `hOmega` is `IsLamI`). -/
theorem hOmega_not_wn : ¬ HasLnf hOmega := by
  intro hwn
  have hsn : LSN hOmega := lamI_wn_to_sn hOmega_closed_lamI.2 hwn
  have hom : LSN lamOmega := lsn_appR (lsn_lam_inv hsn)
  exact lamOmega_no_lnf (lsn_to_hasLnf hom)

/-- `hOmega` is NOT $\lambda I$-solvable (despite being in HNF and $\lambda K$-solvable!). -/
theorem hOmega_not_lamI_solvable : ¬ LamISolvable hOmega := fun hs =>
  hOmega_not_wn (lsn_to_hasLnf (lamI_solvable_implies_sn hOmega_closed_lamI.2 hs))

end Part2LamIConservation

/-! ## Summary Bundle -/

/-- Master summary bundling Church's Conservation Theorem for all non-erasing combinator bases
on the 3-axis cube, the `K` contrast (`K ⬝ I ⬝ Ω`), Church's Conservation Theorem for $\lambda I$,
$\lambda I$-solvability collapse, and the `hOmega = λ x. x Ω` separation witness. -/
theorem lamIConservation_summary :
    (∀ bs t, BWN bs t ↔ BSN bs t) ∧
    (TermWN (Term.K ⬝ Term.I ⬝ WeakBases.omega_term) ∧
      ¬ TermSN (Term.K ⬝ Term.I ⬝ WeakBases.omega_term)) ∧
    (∀ t, IsLamI t → (HasLnf t ↔ LSN t)) ∧
    (∀ t, IsLamI t → LamISolvable t → LSN t) ∧
    (Closed hOmega ∧ IsLamI hOmega ∧ IsHNF hOmega ∧
      LSteps (.app hOmega (.lam lamI)) lamI ∧ ¬ HasLnf hOmega ∧ ¬ LamISolvable hOmega) :=
  ⟨bwn_iff_bsn,
   wn_not_sn_with_K,
   fun _ hi => lamI_wn_iff_sn hi,
   fun _ hi hs => lamI_solvable_implies_sn hi hs,
   ⟨hOmega_closed_lamI.1, hOmega_closed_lamI.2, hOmega_is_hnf,
    hOmega_lamK_solvable, hOmega_not_wn, hOmega_not_lamI_solvable⟩⟩

end LamIConservation
