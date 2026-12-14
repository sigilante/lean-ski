import Ski.SealClosed
open Term
open SteeredLoop (on)

/-!
# TwoStones: two stones in front of a fresh entry keep it from the head until a stone is called

Head reduction only (`ParityStack.Hd`).  Every run below was derived by hand from `S a b c r → a c (b c) r` and is
pinned by `.of_runH rfl` with symbolic parameters, or is a composition of such pins, or is a law over all head runs.

Notation: `ρ` a bottom, the applied unary count `p U = pdg ρ 0 ⬝ U = S ρ (S (S ρ)) U`, its handle `H U = S (S ρ) U`.

THE SETTING.  Head reduction through `S`-headed terms only; `K` and `I` are inert marks (`K` for an opaque count,
which is never fired; `I` for the fresh partner), and the run stops at a `K`- or `I`-headed term.  On the entry list a
head step is `[e₁, e₂, e₃] ++ R ↦ args e₁ ++ [e₃, e₂ e₃] ++ R`.  A STONE is a `K`-headed entry standing in front of
the first entry that carries `I` (`stones`; if no entry carries `I`, every `K`-headed entry counts, and the law holds
trivially).

THE LAW.  With at least two stones the number of stones never falls while the head is `S` (`stones_mono`), and `I` is
not called before a stone is called (`two_stones`).  Precise reading: the run stops when a stone is called, so
"no term of the head run has `I` at the head" means "the fresh entry is not called before a stone is called"; the law
says nothing about what happens after that.  A stone leaves the front without being called only by absorption into
the `I`-carrying entry directly behind it, which needs it to be the only stone.  Sharp: one stone is not enough
(`one_not_enough`, from `one_stone_sharp`).  Instance: `no_skip`, from `ρ U H s I r` with `ρ` free of `I` and
`S`-headed, `H` free of `I`, `U` and `s` free of `I` and `K`-headed.

CONSEQUENCE AND ITS SCOPE.  `no_skip_bottom`: no pure bottom `ρ` of a unary place reaches the fresh partner `f`
uniformly for ALL terms `U`, `s`, `f` (the instance `U = s = K`, `f = I`).  This does NOT exclude a bottom built for
the actual counts, which are `S`-headed and fire (`hdK (p W) = false`): in a real start the stale partner is not a
stone.  The transfer of the law to real counts needs a simulation of the real run by the marked run up to the first
call of a term headed by `U` or `s`.  That simulation is proved in `TwoMark` (`lockstep2`, `fresh_after_call`,
`count_fresh_after_call`): from such a start, for any `U`, `s`, `f` and tail, no fresh or tail position reaches the
head before a position filled by `U` or `s` does; nothing is proved about the run after that call.

THE PINS.  Two unary counts firing on each other with the bottom `S S`: one firing takes 7 steps (`fire7`); two take
14 (`two_firings`, `two_firings'`), three 21 (`three_firings`), and at the third firing the stale original partner is
fired again, with the fresh one a place behind it (`third_bottom`).  The second count only reflects (`orbit`): every
firing of the first count lands on the same original partner, a for-loop over the first count, not a comparison.

RELATION TO `SealClosed`.  The stone count is a prefix-restricted sibling of `SealClosed`'s count of `K`-headed
entries (same step decomposition; counted only in front of the first `I`-carrier; target: `I` at the head, not the
node `K ⬝ I`).  Neither result implies the other: `two_stones_still_seal` (`S S K K I ⇒² K I (K K I)`) has two stones
and forms the node; `SealClosed`'s start `F K σ I` has one stone.

No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand re-derivation).  Every result elaborates with no `sorry`, no
`native_decide`, no axiom declaration and no `set_option`; `#print axioms` on every declaration gives `propext` and
`Quot.sound` only (several use fewer).  The two wrong pins (6 steps; swapped entries) are rejected.  The runs `fire7`
(7), `two_firings` (14), `three_firings` (21), `third_bottom` (1) and `orbit` (14 per unit) were recounted by hand.
A STONE is a `K`-headed entry in front of the first entry containing `I` (if no entry contains `I`, every `K`-headed
entry counts, and the law holds trivially).  `stn_step` was re-derived on the step
`[e₁, e₂, e₃] ++ R ↦ args e₁ ++ [e₃, e₂ e₃] ++ R`: with two or more stones the first entry is free of `I`; if it is not
`S`-headed it is a stone and is called (the run stops); otherwise `e₂`, `e₃` are free of `I` and the count does not
fall (`stones_mono`): a stone leaves the front without being called only by absorption into the `I`-carrier directly
behind it, which needs it to be the only stone.  The threshold 2 is sharp (`one_not_enough`, from `one_stone_sharp`).
MODEL: head runs through `S`-headed terms; `K` stands for an OPAQUE count, which is never fired.  So "`I` never comes
to the head" means "the fresh entry is not called before a stone is called".  SCOPE: the law says nothing about the
real counts, which are `S`-headed and fire (`p W` is not a stone).  `no_skip_bottom` refutes a bottom that works for
ALL terms `U`, `s`, `f` (instance `K`, `K`, `I`); it does not exclude a bottom that works only for the actual counts.
What it excludes for real counts is read through a simulation of the real run by the marked run.  That simulation
is proved in `TwoMark` (`lockstep2`, `fresh_after_call`, `count_fresh_after_call`): from `ρ U H s f r` with `ρ`
`S`-headed and `ρ`, `H` free of `I`, for any `U`, `s`, `f` and tail, no fresh or tail position reaches the head
before a position filled by `U` or `s` does; nothing is proved about the run after that call.  A bottom that skips
the stale partner but first calls the rest is not excluded by the law.  Relation to `SealClosed`: same step
decomposition, different counter (prefix in front of the first `I`-carrier, not the whole list) and different
target (`I` at the head, not the node `K ⬝ I`); neither implies the other (`two_stones_still_seal`:
`S S K K I ⇒² K I (K K I)` has two stones and forms the node; the copies start `F K σ I` has one stone).
The hand account of why no alternating round is built (order law, two stones, three ways out) is a heuristic and is
not proved.  No claim about universality.  The results `stones_mono`, `one_not_enough` and `two_stones_still_seal`
were contributed by the review itself: they are kernel-checked and gated, but have had no second reading.
-/

namespace TwoStones
open ParityStack (Hd runH)
open BorrowCounter (pdg)

/-! ## 1. Two unary counts firing on each other, bottom `ρ = S S` -/

/-- the bottom `S S` -/
def ρ : Term := S ⬝ S
/-- the applied unary place over `ρ` (level 0 of the borrow counter's places) -/
def p (U : Term) : Term := pdg ρ 0 ⬝ U
/-- the handle the firing makes -/
def H (U : Term) : Term := S ⬝ (S ⬝ ρ) ⬝ U
/-- the junk entry of one firing -/
def J (U a : Term) : Term := U ⬝ a ⬝ (a ⬝ (U ⬝ a)) ⬝ (U ⬝ H U ⬝ a)

theorem p_eq (U : Term) : p U = S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ U := rfl

/-- **One firing (7 steps).**  `[S; ρ, S(Sρ), U, a] → [SS; U, H, a] → [S; H, UH, a] → [H; a, UHa]
→ [S; ρ, a, Ua, UHa] → [SS; Ua, a(Ua), UHa] → [S; a(Ua), Ua(a(Ua)), UHa] → [a; Ua, UHa, J]`.
The count fires on its FIRST argument `a` and calls it on `U a` (its rest, baked with `a`). -/
theorem fire7 (U a : Term) :
    Hd 7 (p U ⬝ a) (a ⬝ (U ⬝ a) ⬝ (U ⬝ H U ⬝ a) ⬝ J U a) := .of_runH rfl

/-- **Two firings (14 steps)**, symbolic `W`, `V`, `z`: `p W ⬝ p V ⬝ z`: `p W` fires on `p V` (7), then `p V` fires on
`W (p V)` (7): the rest `W` is at the head on the ORIGINAL partner `p V` (stale), and the decremented partner
`V (W (p V))` stands one place behind it. -/
theorem two_firings (W V z : Term) :
    Hd 14 (p W ⬝ p V ⬝ z)
      (on W [p V, V ⬝ (W ⬝ p V), V ⬝ H V ⬝ (W ⬝ p V), J V (W ⬝ p V), W ⬝ H W ⬝ p V, J W (p V), z]) :=
  .of_runH rfl

/-- the same as a composition of `fire7` -/
theorem two_firings' (W V z : Term) :
    Hd 14 (p W ⬝ p V ⬝ z)
      (on W [p V, V ⬝ (W ⬝ p V), V ⬝ H V ⬝ (W ⬝ p V), J V (W ⬝ p V), W ⬝ H W ⬝ p V, J W (p V), z]) :=
  ((fire7 W (p V)).apps [z]).trans ((fire7 V (W ⬝ p V)).apps [W ⬝ H W ⬝ p V, J W (p V), z])

/-- **Three firings (21 steps)**, `W := p W'`: the third firing is the STALE partner `p V` again: `p W'` fires on its
first argument, which is the original `p V`; the fresh `V (W (p V))` is the FOURTH entry behind `p V`'s call
(in the bottom's list `ρ W' (H W') (p V) (V (W (p V)))` it is the fourth argument, behind the stale third). -/
theorem three_firings (W' V z : Term) :
    Hd 21 (p (p W') ⬝ p V ⬝ z)
      (on (p V) [W' ⬝ p V, W' ⬝ H W' ⬝ p V, J W' (p V),
        V ⬝ (p W' ⬝ p V), V ⬝ H V ⬝ (p W' ⬝ p V), J V (p W' ⬝ p V), p W' ⬝ H (p W') ⬝ p V, J (p W') (p V), z]) :=
  ((two_firings (p W') V z).trans
    ((fire7 W' (p V)).apps [V ⬝ (p W' ⬝ p V), V ⬝ H V ⬝ (p W' ⬝ p V), J V (p W' ⬝ p V),
      p W' ⬝ H (p W') ⬝ p V, J (p W') (p V), z]))

/-- the bottom's list at the third firing: one step after `p W'` meets the stale `p V` and the fresh one -/
theorem third_bottom (W' V X r : Term) :
    Hd 1 (p W' ⬝ p V ⬝ X ⬝ r) (ρ ⬝ W' ⬝ H W' ⬝ p V ⬝ X ⬝ r) := .of_runH rfl

/-- the `n`-fold applied count `p^n W` -/
def pw : Nat → Term → Term
  | 0, W => W
  | n + 1, W => p (pw n W)

/-- **The orbit with `ρ = S S` (all `n`).**  `p^n W ⬝ p V ⬝ z`: every firing of the first count lands on the SAME
partner `p V`: after `14` steps per unit of the first count the base `W` is at the head on `p V` (the second count is
fired once per round FROM ITS ORIGINAL VALUE and never further: a for-loop over the first count with the second as
its body, not a comparison). -/
theorem orbit (W V : Term) : ∀ (n : Nat) (r : List Term), ∃ l : List Term,
    Hd (14 * n) (on (pw n W) (p V :: r)) (on W (p V :: l))
  | 0, r => ⟨r, Hd.refl _⟩
  | n + 1, r => by
    have h2 : Hd 14 (on (pw (n + 1) W) (p V :: r))
        (on (pw n W) (p V :: (V ⬝ (pw n W ⬝ p V)) :: (V ⬝ H V ⬝ (pw n W ⬝ p V)) :: J V (pw n W ⬝ p V) ::
          (pw n W ⬝ H (pw n W) ⬝ p V) :: J (pw n W) (p V) :: r)) := by
      have a1 := (fire7 (pw n W) (p V)).apps r
      have a2 := (fire7 V (pw n W ⬝ p V)).apps (pw n W ⬝ H (pw n W) ⬝ p V :: J (pw n W) (p V) :: r)
      exact a1.trans a2
    obtain ⟨l, hl⟩ := orbit W V n _
    exact ⟨l, (h2.trans hl).cast (by omega)⟩

/-! ## 2. The two-stone law

Two inert marks: `K` for an opaque count (the rest `U`, the stale partner `s`), `I` for the fresh partner.  A STONE is
a `K`-headed entry standing in front of the first entry that contains `I`.  A stone leaves the front only by being
absorbed into the `I`-carrying entry directly behind it (then nothing else may stand in front of it), or by being
called (then the head is `K`, and the run stops).  So with two stones `I` does not come to the head before a stone
is called. -/

open ParityReader (hdS hdK)
open Routes (hasI)
open SealClosed (bn)

/-- the stones: `K`-headed entries in front of the first entry that contains `I` -/
def stones : List Term → Nat
  | [] => 0
  | x :: l => if hasI x = true then 0 else bn (hdK x) + stones l

example : stones [K, K ⬝ S, S, S ⬝ K] = 2 := rfl
example : stones [I, K, K] = 0 := rfl
example : stones [K, S ⬝ (K ⬝ I), K, K] = 1 := rfl
example : stones [K ⬝ I, K, K] = 0 := rfl

theorem stones_append_free : ∀ (l m : List Term), (∀ x ∈ l, hasI x = false) →
    stones (l ++ m) = stones l + stones m
  | [], m, _ => by simp [stones]
  | x :: l, m, h => by
    have hx : hasI x = false := h x (by simp)
    have ih := stones_append_free l m (fun y hy => h y (by simp [hy]))
    simp only [List.cons_append, stones, hx, Bool.false_eq_true, if_false, ih]
    omega

theorem hasI_app (a b : Term) : hasI (a ⬝ b) = (hasI a || hasI b) := rfl

theorem args_noI : ∀ {a : Term}, hasI a = false → ∀ x ∈ GrowthWall.args a, hasI x = false
  | S, _ => by simp [GrowthWall.args]
  | K, _ => by simp [GrowthWall.args]
  | I, h => by cases h
  | f ⬝ y, h => by
    intro x hx
    rw [hasI_app, Bool.or_eq_false_iff] at h
    rw [GrowthWall.args_app] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact args_noI h.1 x hx
    · simp at hx; subst hx; exact h.2

/-- an `I`-free term that is not `S`-headed is `K`-headed -/
theorem hdK_of_free : ∀ {a : Term}, hasI a = false → hdS a = false → hdK a = true
  | S, _, h => by cases h
  | K, _, _ => rfl
  | I, h, _ => by cases h
  | f ⬝ y, h, hs => by
    rw [hasI_app, Bool.or_eq_false_iff] at h
    exact hdK_of_free (a := f) h.1 hs

/-- the invariant: `S`-headed with two stones, or `K`-headed (the run has stopped) -/
def Stn (t : Term) : Prop := (hdS t = true ∧ 2 ≤ stones (GrowthWall.args t)) ∨ hdK t = true

/-- **One step keeps two stones.** -/
theorem stn_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : 2 ≤ stones (GrowthWall.args t)) :
    Stn u := by
  obtain ⟨a, b, c, r, ht, hu, -, hargs⟩ := Adjacency.step_entries hs h
  rw [ht, Adjacency.args_onS] at g
  have ha : hasI a = false := by
    cases e : hasI a with
    | false => rfl
    | true => simp [stones, e] at g
  cases hsa : hdS a with
  | false => exact .inr (by rw [hu, ForLoop.hdK_on]; exact hdK_of_free ha hsa)
  | true =>
    have hka : hdK a = false := ParityReader.hdK_of_hdS hsa
    have hb : hasI b = false := by
      cases e : hasI b with
      | false => rfl
      | true => simp [stones, ha, hka, e, bn] at g
    have hc : hasI c = false := by
      cases e : hasI c with
      | false => rfl
      | true =>
        simp only [stones, ha, hb, e, hka, Bool.false_eq_true, if_false, if_true, bn] at g
        split at g <;> omega
    refine .inl ⟨by rw [hu, SealClosed.hdS_on]; exact hsa, ?_⟩
    rw [hargs, stones_append_free _ _ (args_noI ha)]
    have hbc : hasI (b ⬝ c) = false := by rw [hasI_app, hb, hc]; rfl
    have hkbc : hdK (b ⬝ c) = hdK b := rfl
    simp only [stones, ha, hb, hc, hbc, hka, hkbc, Bool.false_eq_true, if_false, bn] at g ⊢
    omega

/-- **The count does not fall.**  While the head is `S` and there are at least two stones, one step either stops the
run at a `K` head (a stone is called) or does not lower the number of stones. -/
theorem stones_mono {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : 2 ≤ stones (GrowthWall.args t)) :
    hdK u = true ∨ stones (GrowthWall.args t) ≤ stones (GrowthWall.args u) := by
  obtain ⟨a, b, c, r, ht, hu, -, hargs⟩ := Adjacency.step_entries hs h
  rw [ht, Adjacency.args_onS] at g ⊢
  have ha : hasI a = false := by
    cases e : hasI a with
    | false => rfl
    | true => simp [stones, e] at g
  cases hsa : hdS a with
  | false => exact .inl (by rw [hu, ForLoop.hdK_on]; exact hdK_of_free ha hsa)
  | true =>
    have hka : hdK a = false := ParityReader.hdK_of_hdS hsa
    have hb : hasI b = false := by
      cases e : hasI b with
      | false => rfl
      | true => simp [stones, ha, hka, e, bn] at g
    have hc : hasI c = false := by
      cases e : hasI c with
      | false => rfl
      | true =>
        simp only [stones, ha, hb, e, hka, Bool.false_eq_true, if_false, if_true, SealClosed.bn] at g
        split at g <;> omega
    refine .inr ?_
    rw [hargs, stones_append_free _ _ (args_noI ha)]
    have hbc : hasI (b ⬝ c) = false := by rw [hasI_app, hb, hc]; rfl
    have hkbc : hdK (b ⬝ c) = hdK b := rfl
    simp only [stones, ha, hb, hc, hbc, hka, hkbc, Bool.false_eq_true, if_false, SealClosed.bn]
    omega

/-- **Along a run.** -/
theorem stn_hd {n : Nat} {t v : Term} (h : Hd n t v) : Stn t → Stn v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih =>
    intro g
    apply ih
    rcases g with ⟨-, g⟩ | g
    · exact stn_step h2 h1 g
    · exact absurd h2 (by rw [SealClosed.hdS_false_of_hdK g]; decide)

/-- under the invariant the fresh mark is not at the head -/
theorem stn_not_I {v : Term} (g : Stn v) (l : List Term) : v ≠ on I l := by
  intro e
  subst e
  rcases g with ⟨g, -⟩ | g
  · rw [SealClosed.hdS_on] at g; cases g
  · rw [ForLoop.hdK_on] at g; cases g

/-- **THE TWO-STONE LAW.**  If an `S`-headed term has two `K`-headed entries in front of its first `I`-carrying entry,
no term of its head run (the final one included) has `I` at the head.  The head run steps only from `S`-headed terms,
so it stops when a stone is called: the fresh entry is not called before a stone is called. -/
theorem two_stones {n : Nat} {t v : Term} (hs : hdS t = true) (g : 2 ≤ stones (GrowthWall.args t))
    (h : Hd n t v) (l : List Term) : v ≠ on I l :=
  stn_not_I (stn_hd h (.inl ⟨hs, g⟩)) l

/-- **No bottom skips the stale mark.**  For every bottom `ρ'` that is free of `I` and `S`-headed (every pure S-term
is), every `I`-free `H`, every `I`-free `K`-headed rest `U` and stale partner `s`, and every tail `r`: no term of the
head run from `ρ' U H s I r` has `I` at the head (the run stops when `U` or `s` is called). -/
theorem no_skip {ρ' H U s : Term} (hρ : hasI ρ' = false) (hρs : hdS ρ' = true) (hH : hasI H = false)
    (hU : hasI U = false) (hUK : hdK U = true) (hs : hasI s = false) (hsK : hdK s = true)
    (r : List Term) {n : Nat} {v : Term} (h : Hd n (on (ρ' ⬝ U ⬝ H ⬝ s ⬝ I) r) v) (l : List Term) :
    v ≠ on I l := by
  refine two_stones ?_ ?_ h l
  · rw [SealClosed.hdS_on]; exact hρs
  · have e : GrowthWall.args (on (ρ' ⬝ U ⬝ H ⬝ s ⬝ I) r) = GrowthWall.args ρ' ++ (U :: H :: s :: I :: r) := by
      rw [GrowthWall.args_on]; simp [GrowthWall.args]
    rw [e, stones_append_free _ _ (args_noI hρ)]
    have hIt : hasI I = true := rfl
    simp only [stones, hU, hH, hs, hUK, hsK, hIt, Bool.false_eq_true, if_false, if_true, bn]
    omega

/-- **No pure bottom reaches the fresh partner uniformly in all terms.**  No pure bottom `ρ'` makes the applied count
`p_ρ' U`, fired on a stale partner `s` and a fresh one `f`, call `f` for ALL terms `U`, `s`, `f` (the instance
`U = s = K`, `f = I`; `H` is the count's own handle `S (S ρ') U`).  Scope: the quantifier ranges over all terms, so
this does not exclude a bottom that works only for the actual counts, which are `S`-headed and fire. -/
theorem no_skip_bottom {ρ' : Term} (hρ : HnfS.PureS ρ') :
    ¬ (∀ U s f : Term, ∃ n l, Hd n (pdg ρ' 0 ⬝ U ⬝ s ⬝ f) (on f l)) := by
  intro hall
  obtain ⟨n, l, h⟩ := hall K K I
  have hp := (SealClosed.pure_iff ρ').2 hρ
  have hρI : hasI ρ' = false := by
    cases e : hasI ρ' with
    | false => rfl
    | true => exact absurd e hp.2
  have hρs : hdS ρ' = true := SealClosed.pure_hdS hp.1 hp.2
  have hkρ : hdK ρ' = false := ParityReader.hdK_of_hdS hρs
  have hSS : hasI (S ⬝ (S ⬝ ρ')) = false := by
    show (hasI S || (hasI S || hasI ρ')) = false; rw [hρI]; rfl
  have hst : 2 ≤ stones (GrowthWall.args (on S [ρ', S ⬝ (S ⬝ ρ'), K, K, I])) := by
    rw [Adjacency.args_onS]
    have hIt : hasI I = true := rfl
    have hKf : hasI K = false := rfl
    have hKk : hdK K = true := rfl
    have hkSS : hdK (S ⬝ (S ⬝ ρ')) = false := rfl
    simp only [stones, hρI, hSS, hKf, hIt, hkρ, hkSS, hKk, Bool.false_eq_true, if_false, if_true, bn]
    omega
  exact two_stones (t := on S [ρ', S ⬝ (S ⬝ ρ'), K, K, I]) rfl hst h l rfl

/-- a real count is not a stone: the law does not apply to the actual counts -/
example (W : Term) : hdK (p W) = false := rfl

/-- **One stone is not enough.**  With the rest `K` as the only stone in front of `I` (no stale mark), the bottom
`S S` calls the fresh entry: `fire7` at `U = K`, `a = I`. -/
theorem one_stone_sharp :
    Hd 7 (p K ⬝ I) (I ⬝ (K ⬝ I) ⬝ (K ⬝ H K ⬝ I) ⬝ J K I) := fire7 K I

/-- **The threshold 2 of `two_stones` is sharp**: its statement with `1 ≤ stones` is false. -/
theorem one_not_enough :
    ¬ (∀ (t v : Term) (n : Nat) (l : List Term), hdS t = true → 1 ≤ stones (GrowthWall.args t) →
        Hd n t v → v ≠ on I l) := by
  intro h
  exact h (p K ⬝ I) _ 7 [K ⬝ I, K ⬝ H K ⬝ I, J K I] rfl (by decide) one_stone_sharp rfl

/-! ## 3. Relation to the sealing count -/

/-- **Two stones do not prevent the seal** (the node `K ⬝ I`, `SealClosed`'s target): `S S K K I ⇒² K I (K K I)`.
Hand: `S S K K → S K (K K)`; `S K (K K) I → K I (K K I)`. -/
theorem two_stones_still_seal : Hd 2 (S ⬝ S ⬝ K ⬝ K ⬝ I) (K ⬝ I ⬝ (K ⬝ K ⬝ I)) := .of_runH rfl

example : stones (GrowthWall.args (S ⬝ S ⬝ K ⬝ K ⬝ I)) = 2 := rfl

end TwoStones
