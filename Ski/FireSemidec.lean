import Ski.Univwild
import Ski.Univ
import Ski.Converse

open Term

/-!
# Firing is semi-decidable: the upper bound for `Univwild`

`Univwild` proves that a witnessing package makes `Fire_ω` many-one hard for the halting problem `Halts`.  This
module proves the matching upper bound in the same model of computation (SKI terms acting on `quoteT` codes):

* `fire_semidec`: for every tree automaton `A` over an alphabet with decidable equality and every letter `a`,
  `Fire A.obs a` is `SemiDec`.  No restriction to pure-S inputs is needed: the automaton reads `K` and `I` leaves
  too, and the head run `Hd` stops at a term whose head is not `S` or that is a weak head normal form.
* `halts_complete`: every `SemiDec` set many-one reduces to `Halts` (by re-encoding, `Requote.requote`).
* `fire_complete`: for a witnessing package, `Fire_ω` is `SemiDec` and every `SemiDec` set reduces to it
  (`Σ⁰₁`-completeness in this model, read through the Church–Turing convention of `Univwild`).
* `eternal_complete`: for a witnessing package, the eternal terms are the complement of a `SemiDec` set
  (`CoSemiDec`), every `CoSemiDec` set reduces to them, and they are not `SemiDec` (`Π⁰₁`-completeness in this
  model).

## The semi-decider

`orb n t` iterates `nxt`, the head step taken only while the head is `S` and the identity elsewhere;
`Fire ω a t ↔ ∃ n, ω (orb n t) = a` (`fire_iff`).  On codes:

* `Univ.stepC` is one head step (`Univ.stepC_spec`); `hdC` decides `hdS`; `nxtC ⟨t⟩ ↠ ⟨nxt t⟩`.
* A state `s : Fin N` is the selector `sel N s = λ x₀ … x_{N-1}. x_s`.  The transition table is the term
  `appTC` (`appTC ⌜i⌝ ⌜j⌝ ↠ ⌜app i j⌝`), `evA ⟨t⟩ ↠ ⌜eval t⌝` by recursion on the code, and
  `obsC ⟨t⟩ ↠ boolT (obs t = a)` applies the state's selector to the row of output tests.
* `srT ⟨t⟩ ↠ obsC ⟨t⟩ K (I (srT (nxtC ⟨t⟩)))`: it halts at `K` if `t` is observed as `a`, and otherwise reaches
  `I (srT ⟨nxt t⟩)`.  The `I` costs one head step, so by `StepsN.wtail` / `StepsN.wtail_lt` (weak reduction does
  not lengthen a normalizing run) a run of `srT ⟨t⟩` to a whnf in `m` head steps gives one of `srT ⟨nxt t⟩` in fewer.
  Induction on `m` then finds the firing index (`sr_sound`): the converse direction is constructive, with no
  appeal to Markov's principle.
-/

namespace FireSemidec

open Univwild Univ Requote
open NoLift (boolT)
open ParityStack (Hd)

/-! ## The run as an iterate -/

/-- The head step, taken only while the head is `S`; the identity elsewhere. -/
def nxt (t : Term) : Term := if ParityReader.hdS t then (step? t).getD t else t

/-- `n` iterations of `nxt`. -/
def orb : Nat → Term → Term
  | 0, t => t
  | n + 1, t => orb n (nxt t)

theorem orb_of_hd {n : Nat} {t v : Term} (h : Hd n t v) : orb n t = v := by
  induction h with
  | refl => rfl
  | @step n t t₁ t' h1 h2 _ ih =>
    have e : nxt t = t₁ := by simp [nxt, h1, h2]
    simp only [orb, e]
    exact ih

theorem hd_of_orb : ∀ (n : Nat) (t : Term), ∃ m, Hd m t (orb n t)
  | 0, t => ⟨0, .refl t⟩
  | n + 1, t => by
    simp only [orb]
    cases hs : ParityReader.hdS t with
    | false =>
      have e : nxt t = t := by simp [nxt, hs]
      rw [e]; exact hd_of_orb n t
    | true =>
      cases h1 : step? t with
      | none =>
        have e : nxt t = t := by simp [nxt, hs, h1]
        rw [e]; exact hd_of_orb n t
      | some u =>
        have e : nxt t = u := by simp [nxt, hs, h1]
        obtain ⟨m, hm⟩ := hd_of_orb n u
        rw [e]; exact ⟨m + 1, .step h1 hs hm⟩

/-- Firing is reaching the letter along the iterate of `nxt`. -/
theorem fire_iff {α : Type} (ω : Term → α) (a : α) (t : Term) : Fire ω a t ↔ ∃ n, ω (orb n t) = a := by
  constructor
  · rintro ⟨n, v, hv, ho⟩
    exact ⟨n, (orb_of_hd hv) ▸ ho⟩
  · rintro ⟨n, ho⟩
    obtain ⟨m, hm⟩ := hd_of_orb n t
    exact ⟨m, _, hm, ho⟩

/-! ## Combinators over lists of arguments -/

/-- `K` applied `j` times: skips `j` arguments. -/
def kpow : Nat → Term → Term
  | 0, F => F
  | j + 1, F => K ⬝ kpow j F

theorem kpow_spec (F : Term) : ∀ (xs rest : List Term),
    WSteps (appT (kpow xs.length F) (xs ++ rest)) (appT F rest)
  | [], _ => .refl _
  | _ :: xs, rest => (WSteps.appT (.single (.K _ _)) _).trans (kpow_spec F xs rest)

/-- `λ x y₁ … y_m. x`. -/
def kn : Nat → Term
  | 0 => I
  | m + 1 => S ⬝ (K ⬝ K) ⬝ kn m

theorem kn_spec : ∀ (x : Term) (ys : List Term), WSteps (appT (kn ys.length) (x :: ys)) x
  | _, [] => .single (.I _)
  | x, y :: ys => by
    have h : WSteps (S ⬝ (K ⬝ K) ⬝ kn ys.length ⬝ x ⬝ y) (kn ys.length ⬝ x) :=
      .step (.left _ (.S _ _ _)) (.step (.left _ (.left _ (.K _ _))) (.single (.K _ _)))
    exact (WSteps.appT h ys).trans (kn_spec x ys)

/-- The selector `λ x₀ … x_{N-1}. x_j`. -/
def sel (N j : Nat) : Term := kpow j (kn (N - 1 - j))

theorem sel_split (pre : List Term) (x : Term) (post : List Term) :
    WSteps (appT (sel (pre.length + 1 + post.length) pre.length) (pre ++ x :: post)) x := by
  have e : pre.length + 1 + post.length - 1 - pre.length = post.length := by omega
  unfold sel; rw [e]
  exact (kpow_spec _ pre (x :: post)).trans (kn_spec x post)

theorem sel_spec (xs : List Term) (j : Nat) (hj : j < xs.length) :
    WSteps (appT (sel xs.length j) xs) xs[j] := by
  have h := sel_split (xs.take j) xs[j] (xs.drop (j + 1))
  have e1 : xs.take j ++ xs[j] :: xs.drop (j + 1) = xs := by
    rw [← List.drop_eq_getElem_cons hj]; exact List.take_append_drop j xs
  have e2 : (xs.take j).length = j := by simp; omega
  have e3 : (xs.take j).length + 1 + (xs.drop (j + 1)).length = xs.length := by simp; omega
  rw [e3, e2, e1] at h
  exact h

theorem sel_ofFn {N : Nat} (f : Fin N → Term) (s : Fin N) : WSteps (appT (sel N s) (List.ofFn f)) (f s) := by
  have h := sel_spec (List.ofFn f) s (by simp)
  simp only [List.length_ofFn, List.getElem_ofFn] at h
  exact h

/-- `lamR xs r ↠ r` applied to `xs` reversed. -/
def lamR : List Term → Term
  | [] => I
  | x :: xs => S ⬝ lamR xs ⬝ (K ⬝ x)

theorem lamR_spec (r : Term) : ∀ xs, WSteps (lamR xs ⬝ r) (appT r xs.reverse)
  | [] => .single (.I _)
  | x :: xs => by
    have h : WSteps (S ⬝ lamR xs ⬝ (K ⬝ x) ⬝ r) (lamR xs ⬝ r ⬝ x) :=
      .step (.S _ _ _) (.single (.right _ (.K _ _)))
    refine h.trans ((WSteps.left _ (lamR_spec r xs)).trans ?_)
    rw [List.reverse_cons, appT_append]
    exact .refl _

/-- `λ r. r x₀ … x_{n-1}`. -/
def lamT (xs : List Term) : Term := lamR xs.reverse

theorem lamT_spec (r : Term) (xs : List Term) : WSteps (lamT xs ⬝ r) (appT r xs) := by
  have h := lamR_spec r xs.reverse
  rw [List.reverse_reverse] at h
  exact h

/-- `fanR Rs p r ↠ p (R r) …`, over `Rs` reversed. -/
def fanR : List Term → Term
  | [] => K
  | R :: Rs => S ⬝ (S ⬝ (K ⬝ S) ⬝ fanR Rs) ⬝ (K ⬝ R)

theorem fanR_spec (p r : Term) : ∀ Rs, WSteps (fanR Rs ⬝ p ⬝ r) (appT p (Rs.reverse.map (· ⬝ r)))
  | [] => .single (.K _ _)
  | R :: Rs => by
    have h : WSteps (S ⬝ (S ⬝ (K ⬝ S) ⬝ fanR Rs) ⬝ (K ⬝ R) ⬝ p ⬝ r) (fanR Rs ⬝ p ⬝ r ⬝ (R ⬝ r)) :=
      .step (.left _ (.S _ _ _)) (.step (.left _ (.left _ (.S _ _ _)))
        (.step (.left _ (.left _ (.left _ (.K _ _)))) (.step (.S _ _ _) (.single (.right _ (.left _ (.K _ _)))))))
    refine h.trans ((WSteps.left _ (fanR_spec p r Rs)).trans ?_)
    rw [List.reverse_cons, List.map_append, appT_append]
    exact .refl _

/-- `λ p r. p (R₀ r) … (R_{n-1} r)`. -/
def fanT (Rs : List Term) : Term := fanR Rs.reverse

theorem fanT_spec (p r : Term) (Rs : List Term) : WSteps (fanT Rs ⬝ p ⬝ r) (appT p (Rs.map (· ⬝ r))) := by
  have h := fanR_spec p r Rs.reverse
  rw [List.reverse_reverse] at h
  exact h

/-! ## The automaton on codes -/

section Aut
variable {α : Type} (A : TreeAut α)

/-- A state, as its selector. -/
def code (s : Fin A.N) : Term := sel A.N s

/-- Row `i` of the transition table: `λ r. r ⌜app i 0⌝ … ⌜app i (N-1)⌝`. -/
def rowT (i : Fin A.N) : Term := lamT (List.ofFn fun j => code A (A.app i j))

/-- The transition on codes. -/
def appTC : Term := fanT (List.ofFn fun i => rowT A i)

theorem appTC_spec (i j : Fin A.N) : WSteps (appTC A ⬝ code A i ⬝ code A j) (code A (A.app i j)) := by
  have h1 := fanT_spec (code A i) (code A j) (List.ofFn fun i => rowT A i)
  rw [List.map_ofFn] at h1
  refine h1.trans ((sel_ofFn _ i).trans ?_)
  exact (lamT_spec _ _).trans (sel_ofFn (fun j => code A (A.app i j)) j)

/-- `ev r q = q ⌜qS⌝ ⌜qK⌝ ⌜qI⌝ (λ f x. app (r f) (r x))`, over `r` (0), `q` (1), `f` (2), `x` (3). -/
def evBodyA : OTerm :=
  .var 1 ⬝ₒ (code A A.qS).toO ⬝ₒ (code A A.qK).toO ⬝ₒ (code A A.qI).toO ⬝ₒ
    absN [2, 3] ((appTC A).toO ⬝ₒ (.var 0 ⬝ₒ .var 2) ⬝ₒ (.var 0 ⬝ₒ .var 3))

def evStepA : Term := toTerm (absN [0, 1] (evBodyA A))

/-- The automaton's run on codes. -/
def evA : Term := fixSelf (evStepA A) (fixB (evStepA A))

theorem evA_unroll : WSteps (evA A) (evStepA A ⬝ evA A) := by
  have h := (fixSelf_unroll (F := evStepA A) (Steps.refl (fixB (evStepA A)))).weak
  have hI : WSteps (fixSelf (evStepA A) (I ⬝ fixB (evStepA A))) (evA A) := WSteps.right _ (.single (.I _))
  exact h.trans (WSteps.right _ hI)

theorem evA_case (q : Term) : ∃ Y,
    WSteps (evA A ⬝ q) (q ⬝ code A A.qS ⬝ code A A.qK ⬝ code A A.qI ⬝ Y) ∧
    ∀ f x, WSteps (Y ⬝ f ⬝ x) (appTC A ⬝ (evA A ⬝ f) ⬝ (evA A ⬝ x)) := by
  have h := absN_beta_close [0, 1] (evBodyA A) (fun _ => K) [evA A, q] rfl
  simp only [evBodyA, OTerm.close, close_toO, appT] at h
  refine ⟨_, (WSteps.left _ (evA_unroll A)).trans h, fun f x => ?_⟩
  have h2 := absN_beta_close [2, 3] ((appTC A).toO ⬝ₒ (.var 0 ⬝ₒ .var 2) ⬝ₒ (.var 0 ⬝ₒ .var 3))
    (overrideC (fun _ => K) [0, 1] [evA A, q]) [f, x] rfl
  simp only [OTerm.close, close_toO, appT] at h2
  exact h2

/-- **The automaton on codes**: `evA ⟨t⟩ ↠ ⌜eval t⌝`. -/
theorem evA_spec : ∀ t : Term, WSteps (evA A ⬝ quoteT t) (code A (A.eval t))
  | .S => by obtain ⟨Y, hY, _⟩ := evA_case A (quoteT .S); exact hY.trans (quoteS_elim _ _ _ _)
  | .K => by obtain ⟨Y, hY, _⟩ := evA_case A (quoteT .K); exact hY.trans (quoteK_elim _ _ _ _)
  | .I => by obtain ⟨Y, hY, _⟩ := evA_case A (quoteT .I); exact hY.trans (quoteI_elim _ _ _ _)
  | .app f x => by
    obtain ⟨Y, hY, hYs⟩ := evA_case A (quoteT (f ⬝ x))
    refine hY.trans ((quoteApp_elim f x _ _ _ _).trans ((hYs _ _).trans ?_))
    exact (WSteps.app (WSteps.right _ (evA_spec f)) (evA_spec x)).trans (appTC_spec A _ _)

variable (a : α) [DecidableEq α]

/-- The output tests, one per state. -/
def outs : List Term := List.ofFn fun s : Fin A.N => boolT (decide (A.out s = a))

/-- The observer test on codes. -/
def obsC : Term := S ⬝ (K ⬝ lamT (outs A a)) ⬝ evA A

theorem obsC_spec (t : Term) : WSteps (obsC A a ⬝ quoteT t) (boolT (decide (A.obs t = a))) :=
  (compose_wsteps _ _ _).trans ((WSteps.right _ (evA_spec A t)).trans
    ((lamT_spec _ _).trans (sel_ofFn _ _)))

end Aut

/-! ## The head step on codes -/

/-- `hd r q = q true false false (λ f x. r f)`, over `r` (0), `q` (1), `f` (2), `x` (3). -/
def hdBody : OTerm :=
  .var 1 ⬝ₒ (boolT true).toO ⬝ₒ (boolT false).toO ⬝ₒ (boolT false).toO ⬝ₒ absN [2, 3] (.var 0 ⬝ₒ .var 2)

def hdStep : Term := toTerm (absN [0, 1] hdBody)

/-- `hdS` on codes. -/
def hdC : Term := fixSelf hdStep (fixB hdStep)

theorem hdC_unroll : WSteps hdC (hdStep ⬝ hdC) := by
  have h := (fixSelf_unroll (F := hdStep) (Steps.refl (fixB hdStep))).weak
  have hI : WSteps (fixSelf hdStep (I ⬝ fixB hdStep)) hdC := WSteps.right _ (.single (.I _))
  exact h.trans (WSteps.right _ hI)

theorem hdC_case (q : Term) : ∃ Y,
    WSteps (hdC ⬝ q) (q ⬝ boolT true ⬝ boolT false ⬝ boolT false ⬝ Y) ∧
    ∀ f x, WSteps (Y ⬝ f ⬝ x) (hdC ⬝ f) := by
  have h := absN_beta_close [0, 1] hdBody (fun _ => K) [hdC, q] rfl
  simp only [hdBody, OTerm.close, close_toO, appT] at h
  refine ⟨_, (WSteps.left _ hdC_unroll).trans h, fun f x => ?_⟩
  have h2 := absN_beta_close [2, 3] (.var 0 ⬝ₒ .var 2) (overrideC (fun _ => K) [0, 1] [hdC, q]) [f, x] rfl
  simp only [OTerm.close, appT] at h2
  exact h2

theorem hdC_spec : ∀ t : Term, WSteps (hdC ⬝ quoteT t) (boolT (ParityReader.hdS t))
  | .S => by obtain ⟨Y, hY, _⟩ := hdC_case (quoteT .S); exact hY.trans (quoteS_elim _ _ _ _)
  | .K => by obtain ⟨Y, hY, _⟩ := hdC_case (quoteT .K); exact hY.trans (quoteK_elim _ _ _ _)
  | .I => by obtain ⟨Y, hY, _⟩ := hdC_case (quoteT .I); exact hY.trans (quoteI_elim _ _ _ _)
  | .app f x => by
    obtain ⟨Y, hY, hYs⟩ := hdC_case (quoteT (f ⬝ x))
    exact hY.trans ((quoteApp_elim f x _ _ _ _).trans ((hYs _ _).trans (hdC_spec f)))

/-- `nxt` on codes: `λ q. hd q (stepC q q I) q`. -/
def nxtBody : OTerm := hdC.toO ⬝ₒ .var 0 ⬝ₒ (stepC.toO ⬝ₒ .var 0 ⬝ₒ .var 0 ⬝ₒ I.toO) ⬝ₒ .var 0

def nxtC : Term := toTerm (absN [0] nxtBody)

theorem nxtC_spec (t : Term) : WSteps (nxtC ⬝ quoteT t) (quoteT (nxt t)) := by
  have h := absN_beta_close [0] nxtBody (fun _ => K) [quoteT t] rfl
  simp only [nxtBody, OTerm.close, close_toO, appT] at h
  refine h.trans ((WSteps.left _ (WSteps.left _ (hdC_spec t))).trans ?_)
  cases hs : ParityReader.hdS t with
  | false =>
    have e : nxt t = t := by simp [nxt, hs]
    rw [e]
    exact .step (.left _ (.K _ _)) (.single (.I _))
  | true =>
    refine (WSteps.single (.K _ _)).trans ((WSteps.left _ (WSteps.left _ (stepC_spec t))).trans ?_)
    cases h1 : step? t with
    | none =>
      have e : nxt t = t := by simp [nxt, hs, h1]
      rw [e]
      exact nothing_sel _ _
    | some u =>
      have e : nxt t = u := by simp [nxt, hs, h1]
      rw [e]
      exact (just_sel _ _ _).trans (.single (.I _))

/-! ## The search -/

section Search
variable {α : Type} (A : TreeAut α) (a : α) [DecidableEq α]

/-- `sr r q = obs q K (I (r (nxt q)))`, over `r` (0), `q` (1). -/
def srBody : OTerm :=
  (obsC A a).toO ⬝ₒ .var 1 ⬝ₒ K.toO ⬝ₒ (I.toO ⬝ₒ (.var 0 ⬝ₒ (nxtC.toO ⬝ₒ .var 1)))

def srStep : Term := toTerm (absN [0, 1] (srBody A a))

/-- **The semi-decider** for `Fire A.obs a`. -/
def srT : Term := fixSelf (srStep A a) (fixB (srStep A a))

theorem srT_unroll : WSteps (srT A a) (srStep A a ⬝ srT A a) := by
  have h := (fixSelf_unroll (F := srStep A a) (Steps.refl (fixB (srStep A a)))).weak
  have hI : WSteps (fixSelf (srStep A a) (I ⬝ fixB (srStep A a))) (srT A a) := WSteps.right _ (.single (.I _))
  exact h.trans (WSteps.right _ hI)

theorem srT_case (q : Term) :
    WSteps (srT A a ⬝ q) (obsC A a ⬝ q ⬝ K ⬝ (I ⬝ (srT A a ⬝ (nxtC ⬝ q)))) := by
  have h := absN_beta_close [0, 1] (srBody A a) (fun _ => K) [srT A a, q] rfl
  simp only [srBody, OTerm.close, close_toO, appT] at h
  exact (WSteps.left _ (srT_unroll A a)).trans h

theorem srT_fire {t : Term} (h : A.obs t = a) : WSteps (srT A a ⬝ quoteT t) K := by
  refine (srT_case A a _).trans ((WSteps.left _ (WSteps.left _ (obsC_spec A a t))).trans ?_)
  rw [decide_eq_true h]
  exact .single (.K _ _)

theorem srT_pass {t : Term} (h : A.obs t ≠ a) :
    WSteps (srT A a ⬝ quoteT t) (I ⬝ (srT A a ⬝ quoteT (nxt t))) := by
  refine (srT_case A a _).trans ((WSteps.left _ (WSteps.left _ (obsC_spec A a t))).trans ?_)
  rw [decide_eq_false h]
  exact .step (.left _ (.K _ _)) (.step (.I _) (WSteps.right _ (WSteps.right _ (nxtC_spec t))))

/-- A firing index makes the search halt at `K`. -/
theorem srT_complete : ∀ (n : Nat) (t : Term), A.obs (orb n t) = a → WSteps (srT A a ⬝ quoteT t) K
  | 0, _, h => srT_fire A a h
  | n + 1, t, h => by
    by_cases h0 : A.obs t = a
    · exact srT_fire A a h0
    · exact (srT_pass A a h0).trans (.step (.I _) (srT_complete n (nxt t) h))

/-- A run of the search to a whnf in at most `k` head steps finds a firing index (constructively). -/
theorem sr_sound : ∀ (k m : Nat), m ≤ k → ∀ (t w : Term), StepsN m (srT A a ⬝ quoteT t) w → Whnf w →
    ∃ n, A.obs (orb n t) = a := by
  intro k
  induction k with
  | zero =>
    intro m hm t w hw ww
    by_cases h0 : A.obs t = a
    · exact ⟨0, h0⟩
    · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (srT_pass A a h0) hw ww
      obtain ⟨m2, _, hm2, _, _⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
      exact absurd (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm t w hw ww
    by_cases h0 : A.obs t = a
    · exact ⟨0, h0⟩
    · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (srT_pass A a h0) hw ww
      obtain ⟨m2, w2, hm2, h2, ww2⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
      obtain ⟨n, hn⟩ := ih m2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm))) (nxt t) w2 h2 ww2
      exact ⟨n + 1, hn⟩

end Search

/-! ## Membership and completeness -/

/-- **`Fire` is semi-decidable**, for every rational observer and letter, on all terms. -/
theorem fire_semidec {α : Type} [DecidableEq α] (A : TreeAut α) (a : α) : SemiDec (Fire A.obs a) := by
  refine ⟨srT A a, fun t => ⟨fun hf => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · obtain ⟨n, hn⟩ := (fire_iff _ _ t).1 hf
    exact (halts_iff (srT_complete A a n t hn)).2 ⟨K, .refl _, .K⟩
  · obtain ⟨m, hm⟩ := hv.1.counted
    exact (fire_iff _ _ t).2 (sr_sound A a m m (Nat.le_refl m) t v hm hv.2)

/-- Many-one reductions compose. -/
theorem manyOne_trans {A B C : Term → Prop} (h1 : ManyOne A B) (h2 : ManyOne B C) : ManyOne A C := by
  obtain ⟨f, ⟨E, hE⟩, hf⟩ := h1
  obtain ⟨g, ⟨E', hE'⟩, hg⟩ := h2
  exact ⟨fun t => g (f t), ⟨S ⬝ (K ⬝ E') ⬝ E, fun t =>
    (compose_wsteps _ _ _).trans ((WSteps.right _ (hE t)).trans (hE' _))⟩, fun t => (hf t).trans (hg _)⟩

/-- **`Halts` is complete for `SemiDec`**: `t ↦ P ⟨t⟩` is computable, by re-encoding. -/
theorem halts_complete {B : Term → Prop} (hB : SemiDec B) : ManyOne B Halts := by
  obtain ⟨P, hP⟩ := hB
  refine ⟨fun t => P ⬝ quoteT t, ⟨S ⬝ (K ⬝ (appC ⬝ quoteT P)) ⬝ Requote.R, fun t => ?_⟩, hP⟩
  exact (compose_wsteps _ _ _).trans (WSteps.right _ (requote t))

/-- The complement of a semi-decidable set (`Π⁰₁` in this model). -/
def CoSemiDec (A : Term → Prop) : Prop := ∃ B, SemiDec B ∧ ∀ t, A t ↔ ¬ B t

/-- **`Σ⁰₁`-completeness of firing**: for a witnessing package, `Fire_ω` is semi-decidable and every semi-decidable
    set many-one reduces to it. -/
theorem fire_complete {α : Type} [DecidableEq α] {p : Package α} (hw : p.Witnesses) :
    SemiDec (Fire p.ω p.a) ∧ ∀ B, SemiDec B → ManyOne B (Fire p.ω p.a) :=
  ⟨fire_semidec p.aut p.a, fun _ hB => manyOne_trans (halts_complete hB) (fire_hard hw)⟩

/-- Eternity is co-semi-decidable, for every rational observer and letter. -/
theorem eternal_co_semidec {α : Type} [DecidableEq α] (A : TreeAut α) (a : α) : CoSemiDec (Eternal A.obs a) :=
  ⟨Fire A.obs a, fire_semidec A a, fun _ => Iff.rfl⟩

/-- **`Π⁰₁`-completeness of eternity**: for a witnessing package, the eternal terms are co-semi-decidable, every
    co-semi-decidable set many-one reduces to them, and they are not semi-decidable. -/
theorem eternal_complete {α : Type} [DecidableEq α] {p : Package α} (hw : p.Witnesses) :
    CoSemiDec (Eternal p.ω p.a) ∧ (∀ B, CoSemiDec B → ManyOne B (Eternal p.ω p.a)) ∧
      ¬ SemiDec (Eternal p.ω p.a) := by
  refine ⟨eternal_co_semidec p.aut p.a, fun B ⟨B', hB', hBB⟩ => ?_, eternal_not_semidec hw⟩
  obtain ⟨f, hf, hff⟩ := (fire_complete hw).2 B' hB'
  exact ⟨f, hf, fun t => (hBB t).trans (not_congr (hff t))⟩

end FireSemidec
