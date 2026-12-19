import Ski.ReLoop
import Ski.StallLaw
import Ski.MultiCounter
open Term HnfS

/-!
# Goal P, part 3b: the two calls of the end visitor's program, by genericity

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P; `ReLoop`, the E search).

`ReLoop` isolates the block: the program `w` of the visitor `cv w` is called first by `cl` on the pair
`P₁ = hl rd (hl w t)` (`ReLoop.end_cl`) and then, if the visit `t` runs, by the store's top letter on the
rest-holder `P₂ = re y (cv w) u = hl y X₂`, `X₂ = nn u ⬝ (cv w ⬝ nn u)` (`ReLoop.end_letter`).  A reload needs
`w` to reach `t` on the first call and to rebuild a holder on the second.  This file asks how far genericity
alone decides that.

**Proved here.**
* `first_contact` (any pure-`S` `w`, any argument `P`, any further arguments `r`): if the run of `w ⬝ P` on `r`
  reaches a term whose head is not `S`, then at some step `k` its run ON VARIABLES (`P := x 0`, `r := x 1 …`)
  has a variable at its head, and the real run passes through the instance of that open term.  So `w` cannot
  reach `t`, `u` or any non-`S` head without first putting an argument at its head, and up to that moment the
  run, and the arguments `A₁ … Aₖ` it hands over, are instances of the same open terms for both calls (this uses uniqueness of the stopping point (`StallLaw.stop_unique`, not invoked here) and, BY HAND, stacks of equal length in the two calls; given
  the same number of further arguments; which variable comes first, `P` or an entry of `r`, is also shared).
* `pair_rule`: both arguments are pairs `hl _ _` and act alike: `hl y X ⬝ A` gives control back to `A`
  (5 steps).  So the first contact does not tell the calls apart either; they first differ when the second
  side `X` (or the first side `y`) of the pair reaches the head.
* `x_one`, `x_two`: what the second sides do when called on `B`.  `hl w t` gives `B` the arguments
  `w B, t B, w B (B (w B)) (t B)`; `X₂` gives `B` the arguments `w B, nn u B, w B (B (w B)) (nn u B)` AND ONE
  MORE, `u ⬝ (cv w ⬝ nn u) ⬝ B` (7 steps): the same with `t ↦ nn u`, plus an extra fourth argument.
* `direct_split`: if `B` hands over its second argument (on any arguments, with at least two in front of it),
  the first call reaches `t`, and the second reaches a `u`-headed term, the stored rest (not the rebuild); what `u` does next is outside this file. In that sense the direct route
  to `t` is obstructed. The case analysis by position (1, 3, 4) is by hand; by `RowFour.first_contact_le_one` the first contact is always position 0 or 1 of w's arguments (the ShiftLaw shift channel is vacuous).

**Not proved here.**  The obstruction for all `w`.  The calls are NOT instances of one run after the second side
is called: in the second call every argument from the fourth on is shifted by one place (`x_two`).  A `B` that
first calls its fifth or later argument sees different terms in the two calls, and nothing here excludes a `w`
that uses this shift.  No such `w` is constructed.  So whether the end visitor can both pass and reload is
**open**; this file narrows it to that channel.  Nothing here is about universality.
-/

namespace TwoCalls
open StallLaw ParityStack
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader SteeredLoop RaceRound SelfStop SameCopy
open FirstReader (hl re)
open LastingPair (cv)
open SameCopy (nn)

/-! ## The concrete contacts -/

/-- **Both pairs act alike**: a pair called on `A` calls `A`. -/
theorem pair_rule (y X A : Term) : Hd 5 (hl y X ⬝ A) (A ⬝ (y ⬝ A) ⬝ (X ⬝ A) ⬝ (y ⬝ A ⬝ (A ⬝ (y ⬝ A)) ⬝ (X ⬝ A))) :=
  .of_runH rfl
/-- The second argument is a pair by definition. -/
theorem re_hl (y v u : Term) : re y v u = hl y (nn u ⬝ (v ⬝ nn u)) := rfl
/-- **First call**, the second side `hl w t` called on `B`. -/
theorem x_one (w t B : Term) :
    Hd 5 (hl w t ⬝ B) (B ⬝ (w ⬝ B) ⬝ (t ⬝ B) ⬝ (w ⬝ B ⬝ (B ⬝ (w ⬝ B)) ⬝ (t ⬝ B))) := pair_rule w t B
/-- **Second call**, the second side `nn u ⬝ (cv w ⬝ nn u)` called on `B`: `t ↦ nn u` and one more argument. -/
theorem x_two (w u B : Term) : Hd 7 (nn u ⬝ (cv w ⬝ nn u) ⬝ B)
    (B ⬝ (w ⬝ B) ⬝ (nn u ⬝ B) ⬝ (w ⬝ B ⬝ (B ⬝ (w ⬝ B)) ⬝ (nn u ⬝ B)) ⬝ (u ⬝ (cv w ⬝ nn u) ⬝ B)) :=
  .of_runH rfl

/-- `B` hands over its second argument, with at least two arguments in front of it. -/
def Hands (m : Nat) (B : Term) : Prop :=
  ∀ (a b c : Term) (r : List Term), ∃ f g r', Hd m (on (B ⬝ a ⬝ b ⬝ c) r) (on b (f :: g :: r'))

/-- **The direct route splits**: the first call reaches `t`, the second reaches the stored rest `u`. -/
theorem direct_split {m : Nat} {B : Term} (hB : Hands m B) (w t u : Term) (r : List Term) :
    (∃ r', Hd (5 + m) (on (hl w t ⬝ B) r) (on t (B :: r'))) ∧
    (∃ r', Hd (7 + m + 2 + m) (on (nn u ⬝ (cv w ⬝ nn u) ⬝ B) r) (on u (B :: r'))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, g, r', h⟩ := hB (w ⬝ B) (t ⬝ B) (w ⬝ B ⬝ (B ⬝ (w ⬝ B)) ⬝ (t ⬝ B)) r
    exact ⟨f :: g :: r', ((x_one w t B).apps r).trans h⟩
  · obtain ⟨f, g, r₁, h1⟩ := hB (w ⬝ B) (nn u ⬝ B) (w ⬝ B ⬝ (B ⬝ (w ⬝ B)) ⬝ (nn u ⬝ B))
      (u ⬝ (cv w ⬝ nn u) ⬝ B :: r)
    have h2 : Hd 2 (on (nn u ⬝ B) (f :: g :: r₁)) (on (B ⬝ f ⬝ (u ⬝ B ⬝ f) ⬝ g) r₁) :=
      (Hd.of_runH (n := 2) (a := nn u ⬝ B ⬝ f) rfl : Hd 2 _ (B ⬝ f ⬝ (u ⬝ B ⬝ f))).apps (g :: r₁)
    obtain ⟨f', g', r₂, h3⟩ := hB f (u ⬝ B ⬝ f) g r₁
    exact ⟨f :: f' :: g' :: r₂, ((((x_two w u B).apps r).trans h1).trans h2).trans h3⟩

/-! ## Genericity: no non-`S` head without an argument at the head -/

/-- Every leaf is `S` or a variable. -/
def sv : Tm → Bool
  | .S => true
  | .x _ => true
  | .app f a => sv f && sv a
  | _ => false

/-- The head leaf. -/
def hd : Tm → Tm
  | .app f _ => hd f
  | t => t

theorem sv_tstep : ∀ {t t' : Tm}, tstep t = some t' → sv t = true → sv t' = true
  | .app f a, t', h, hc => by
    simp only [sv, Bool.and_eq_true] at hc
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      simp only [sv, Bool.and_eq_true]
      exact ⟨sv_tstep hf hc.1, hc.2⟩
    | none =>
      rw [hf] at h
      match f, h, hc with
      | .app (.app .S y) z, h, hc =>
        simp only [Option.some.injEq] at h; subst h
        simp_all [sv]
      | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
      | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
      | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
      | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem sv_trun : ∀ {n : Nat} {t t' : Tm}, trun n t = some t' → sv t = true → sv t' = true
  | 0, t, t', h, hs => by simp only [trun, Option.some.injEq] at h; subst h; exact hs
  | n + 1, t, t', h, hs => by
    cases h0 : thdS t with
    | false => simp [trun, h0] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, h0, h1] at h
      | some t₁ =>
        simp only [trun, h0, h1, if_true, Option.bind_some] at h
        exact sv_trun h (sv_tstep h1 hs)

/-- With leaves `S` and variables, a head that is not `S` is a variable. -/
theorem var_head : ∀ {t : Tm}, sv t = true → thdS t = false → ∃ i, hd t = .x i
  | .S, _, h => by simp [thdS] at h
  | .x i, _, _ => ⟨i, rfl⟩
  | .app f _, hs, h => by
    simp only [sv, Bool.and_eq_true] at hs
    exact var_head (t := f) hs.1 h
  | .K, hs, _ | .I, hs, _ => by simp [sv] at hs

/-- A real head run either follows the open run all the way, or the open run meets a non-`S` head first. -/
theorem follow (e : Nat → Term) : ∀ (n : Nat) {g : Tm} {v : Term}, Hd n (inst e g) v →
    (∃ g', trun n g = some g' ∧ v = inst e g') ∨ ∃ k g', k ≤ n ∧ trun k g = some g' ∧ thdS g' = false
  | 0, g, v, h => by cases h; exact .inl ⟨g, rfl, rfl⟩
  | n + 1, g, v, h => by
    cases hs : thdS g with
    | false => exact .inr ⟨0, g, Nat.zero_le _, rfl, hs⟩
    | true =>
      cases h with
      | step h1 _ h' =>
        rw [step_inst e hs] at h1
        cases h2 : tstep g with
        | none => rw [h2] at h1; cases h1
        | some g₁ =>
          rw [h2] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
          have e1 : ∀ m, trun (m + 1) g = trun m g₁ := fun m => by simp [trun, hs, h2]
          rcases follow e n h' with ⟨g', h3, h4⟩ | ⟨k, g', hk, h3, h4⟩
          · exact .inl ⟨g', by rw [e1]; exact h3, h4⟩
          · exact .inr ⟨k + 1, g', Nat.succ_le_succ hk, by rw [e1]; exact h3, h4⟩

/-- **First contact** (any pure-`S` program `w`, any argument `P`, any further arguments `r`).  If the run of `w`
on `P :: r` reaches a term whose head is not `S`, then the open run of `w` on `x 0, …, x |r|` reaches, at some
step `k ≤ n`, a term `g'` headed by a variable `x i`, and the real run reaches the instance of `g'` in `k` steps:
`P` or an entry of `r`, applied to instances of the same open arguments for every `P` and `r`. -/
theorem first_contact {w : Term} (hw : PureS w) (P : Term) (r : List Term) {n : Nat} {v : Term}
    (h : Hd n (on w (P :: r)) v) (hv : hdS v = false) :
    ∃ k g' i, k ≤ n ∧ trun k (ton (cl w) (xs 0 (r.length + 1))) = some g' ∧ hd g' = .x i ∧
      Hd k (on w (P :: r)) (inst (fun j => (P :: r).getD j .S) g') := by
  have hcl : ∀ {t : Term}, PureS t → sv (cl t) = true := by
    intro t ht; induction ht with
    | S => rfl
    | app _ _ ihf iha => simp only [cl, sv, ihf, iha, Bool.and_self]
  have hx : ∀ k n, (xs n k).all sv = true := by
    intro k; induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; simp only [xs, List.all_cons, sv, Bool.true_and]; exact ih (n + 1)
  have hton : ∀ (l : List Tm) (t : Tm), sv t = true → l.all sv = true → sv (ton t l) = true := by
    intro l; induction l with
    | nil => intro t ht _; exact ht
    | cons a l ih =>
      intro t ht hl; simp only [List.all_cons, Bool.and_eq_true] at hl
      exact ih (.app t a) (by simp only [sv, ht, hl.1, Bool.and_self]) hl.2
  have hi : inst (fun j => (P :: r).getD j .S) (ton (cl w) (xs 0 (r.length + 1))) = on w (P :: r) := by
    rw [inst_ton, inst_cl, map_xs (r.length + 1) 0 (P :: r) _ (fun j => by rw [Nat.zero_add]) (Nat.le_refl _)]
    rw [show List.take (r.length + 1) (P :: r) = P :: r from List.take_of_length_le (Nat.le_refl _)]
  rw [← hi] at h
  rcases follow _ n h with ⟨g', h1, h2⟩ | ⟨k, g', hk, h1, h2⟩
  · subst h2
    have h3 : thdS g' = false := by
      cases h4 : thdS g' with
      | false => rfl
      | true => rw [hdS_inst _ h4] at hv; cases hv
    obtain ⟨i, hi'⟩ := var_head (sv_trun h1 (hton _ _ (hcl hw) (hx _ _))) h3
    exact ⟨n, g', i, Nat.le_refl _, h1, hi', hi ▸ lift _ h1⟩
  · obtain ⟨i, hi'⟩ := var_head (sv_trun h1 (hton _ _ (hcl hw) (hx _ _))) h2
    exact ⟨k, g', i, hk, h1, hi', hi ▸ lift _ h1⟩

end TwoCalls
