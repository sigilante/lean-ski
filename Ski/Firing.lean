import Ski.ValueLaw
import Ski.TwoMark
open Term
open SteeredLoop (on)
set_option autoImplicit false

/-!
# Firing: one law behind several no-go results

A run is the image of the marked run until the datum is first called, then the datum's own run on the residue.

SETTING.  Head reduction only (`ParityStack.Hd`: every term before the last is `S`-headed).  `K` is an inert mark
for a datum `t`; `σ_t = er t I` puts `t` at every mark and keeps `S` and `I`.

SCOPE.  `Hd` fires only `S`-redexes and stops at any `K`- or `I`-headed term (including real redexes `I x` and
`K x y`), so neither the marked run nor the real run is full head reduction.  In the substitution form every `K` of
the marked term is the datum, so the real context (the image minus the datum positions) is built from `S` and `I`
only; a real program with `K`s of its own is of the form `σ_t m` only when `t = K`, and then `σ_K` is the identity
(`er_K_id`) and the law says nothing.  The `I` of the marked term is fixed.  Two different data need the positional
form `firing_img`.

THE FIRING LAW (`firing`, no hypothesis on `t` or `m`; an equivalence).  A head run of `c` steps from `σ_t m` to `p`
is one of (both only when `d = 0`: `branches_overlap`; exclusive for `d ≥ 1`: `excl_pos`):
(A) the image of the marked run at time `c` (phase 1: `t` not yet called, or called just at time `c`); or
(B) the marked run calls the mark at time `j` on a residue `ms` (`on K ms` at the head), and the remaining
`d = c - j` steps are the run of `t` itself on `σ_t ms` (phase 2).
The second branch is the FIRST call, and its time and residue are functions of `m` alone (`call_unique`).
`before_call` / `after_call` state the two phases as equivalences; `same_call` and `stop_law` read phase 2.
Positional form with two marks filled position by position: `firing_img` (one direction; `TwoMark.Img`); it is not
an equivalence, because `Img` forgets sharing (`img_converse_fails`).  A datum `I` stops the run at the call
(`I_datum_stops`).

NO RETURN.  `no_return` / `blind`: for any outcome class `O` that the datum never reaches from any residue, an
`O`-outcome is the image of the marked run at the same time, the same marked term for every datum.  No return is
not a second fact but a hypothesis on the datum that removes phase 2.

COROLLARIES (the same statements as the library; each one is checked against the library statement by a type
ascription at the end of this file, at default and at reducible transparency).  `sealed`, `core`,
`no_parity_branch` (`CcHalve`), `conserve` (`ValueLaw`), `first_call_law` (`FirstCall`; with the marked class
invariant `FirstCall.arrival_class`), `fresh_after_call` (`TwoMark`; with the marked stone invariant
`TwoStones.stn_hd`).  They are derived from `firing` and `firing_img`, which reuse the library's simulations (`FirstCall.lockstep`,
`TwoMark.lockstep2`) and helper lemmas but not the theorems they reprove; they stand beside them, and the library
proofs are unchanged.

WHAT ANY CONSTRUCTION MUST BREAK (readings of the law; each item says what is proved).
1. The datum is seen only when called: up to the first time a mark reaches the head, the real run is the
   `σ_t`-image of the marked run, the same for every `t` (`before_call`, `blind`).  "Called" means at the head with
   any number of arguments.
2. After the call the run is the datum's own run on the residue; the context survives only as the call time and
   the residue, the datum's arguments (`after_call`, `same_call`).  "The datum must give control back" is a reading,
   not a theorem.
3. Time is additive for runs that stop: stopping time = call time + the datum's stopping time on the residue
   (`stop_law`).  The second term depends on the residue, not on `t` alone.
4. Comparing two data: NOT proved here.  The reading "the first datum called must call the other" would need
   `firing_img` applied a second time inside the first datum, and it concerns head observables only: a final term
   can carry the second datum among its arguments without calling it.
5. Uniform designs: a scope note on the library's refutations (they quantify over every datum or base and
   instantiate at `K`, `T0` or `I`), not a theorem and not tied to `firing`.
6. The first call's time and residue depend on the marked term alone (`call_unique`, `before_call`); marked
   invariants such as `TwoStones.stn_hd` and `FirstCall.arrival_class` are the tools that compute it.

NOVELTY.  A consolidation: `FirstCall.lockstep` and `FirstCall.lockstep_excl` plus the composition step that the
library repeats inline (`hd_split`, `SelfStop.er_hd`, `ForLoop.er_on`), packaged as an equivalence.  New: the
equivalence itself, the after-call phase as the datum's own run on the residue, and `no_return` over any outcome
class.  The mathematics is elementary: `S`-steps commute with the substitution, and the head run is deterministic.

No claim about universality.  Axioms: `propext`, `Quot.sound` at most.

AFTER REVIEW (statement fidelity, mechanical check, hand check of every proof).  Every declaration elaborates with no
`sorry` and no `native_decide`; axioms are `propext` and `Quot.sound` at most (`sg_call` uses none).  The law holds
with no hypotheses, in both directions; the second branch is the first call.  The branches are not exclusive: they
overlap exactly when `d = 0` (`branches_overlap`: `t = S`, `m = K`, `c = 0`), and exclude each other for `d ≥ 1`
(`excl_pos`).  The six corollaries have the library types, checked at reducible transparency; `first_call_law` also
needs `FirstCall.arrival_class`, and `fresh_after_call` also needs `TwoStones.stn_hd`.  `firing_img` is one
direction only (`img_converse_fails`, `m = S S S K`).  Item 4 of the list above is not proved; item 5 is a scope
note.  The other no-go results (`SealClosed.copies_no`, `SealLayouts`, `TwoStones.two_stones`,
`TwoStones.no_skip_bottom`, `OneStone`) are not derived from `firing` here.  `excl_pos`, `branches_overlap`, `img_converse_fails`,
`er_K_id`, `I_datum_stops` and the reducible-transparency fidelity checks were contributed by the review and have had
no second reading.
-/

namespace Firing
open ParityStack (Hd)
open ParityReader (hdS hdK)
open SelfStop (er)
open FirstCall (lockstep hd_det hd_mid)
open CcHalve (hd hd_on hdK_on hd_split hd_cmp NoReturn)

/-! ## Calls of the mark -/

/-- the image of a call of the mark is a call of the datum on the image of the residue -/
theorem sg_call (t : Term) (ms : List Term) : er t I (on K ms) = on t (ms.map (er t I)) :=
  ForLoop.er_on t I ms K

theorem hdS_onK (ms : List Term) : hdS (on K ms) = false := by
  rw [CcHalve.hdS_on]; rfl

/-- **The call is unique.**  The marked run calls the mark at most once: the time and the residue are functions of
the marked term alone. -/
theorem call_unique {m : Term} {j₁ j₂ : Nat} {ms₁ ms₂ : List Term} (h₁ : Hd j₁ m (on K ms₁))
    (h₂ : Hd j₂ m (on K ms₂)) : j₁ = j₂ ∧ ms₁ = ms₂ := by
  obtain ⟨e1, e2⟩ := hd_cmp h₁ h₂ (hdS_onK ms₁) (hdS_onK ms₂)
  refine ⟨e1, ?_⟩
  have := congrArg GrowthWall.args e2
  rwa [TwoMark.args_onK, TwoMark.args_onK] at this

/-- a marked run that calls the mark at time `j` lasts no longer than `j` -/
theorem not_past_call {m m' : Term} {j c : Nat} {ms : List Term} (hj : Hd j m (on K ms)) (hc : Hd c m m')
    (hlt : j < c) : False := by
  obtain ⟨v, hv, hs⟩ := hd_mid hc hlt
  rw [hd_det hv hj, hdS_onK] at hs; cases hs

/-! ## THE FIRING LAW -/

/-- **THE FIRING LAW (substitution form, exact).**  `K` marks the copies of a datum `t` in ANY term `m` (`m` may
contain `I` and any term; `σ_t = er t I` puts `t` at every `K`).  A head run of `c` steps from `σ_t m` to `p` is
one of (both only when `d = 0`: `branches_overlap`; exclusive for `d ≥ 1`: `excl_pos`):
(A) the image of the marked run of `c` steps (`t` has not been called, or is called just at time `c`); or
(B) the marked run calls the mark at time `j` on the residue `ms`, and the remaining `d = c - j` steps are the run of
`t` itself on the image of that residue.
`t` is ANY term.  The converse direction says these decompositions are all real runs. -/
theorem firing (t m : Term) {c : Nat} {p : Term} :
    Hd c (er t I m) p ↔
      (∃ m', Hd c m m' ∧ er t I m' = p) ∨
      (∃ j d ms, j + d = c ∧ Hd j m (on K ms) ∧ Hd d (on t (ms.map (er t I))) p) := by
  constructor
  · intro h
    rcases lockstep t c m p h with h' | ⟨j, m', hj, hr, hK⟩
    · exact .inl h'
    · obtain ⟨ms, rfl⟩ := hdK_on hK
      obtain ⟨u, hu, hu'⟩ := hd_split j h (Nat.le_of_lt hj)
      have hi : Hd j (er t I m) (on t (ms.map (er t I))) := by
        have := SelfStop.er_hd (C := t) I hr
        rwa [sg_call] at this
      rw [hd_det hu hi] at hu'
      exact .inr ⟨j, c - j, ms, by omega, hr, hu'⟩
  · rintro (⟨m', hm, rfl⟩ | ⟨j, d, ms, rfl, hj, hd⟩)
    · exact SelfStop.er_hd (C := t) I hm
    · have := SelfStop.er_hd (C := t) I hj
      rw [sg_call] at this
      exact this.trans hd

/-! ### The two phases, as equivalences -/

/-- **Phase 2: after the call the run is the datum's own run on the residue.**  If the marked run calls the
mark at time `j` on `ms`, then for every `c ≥ j` the run of `σ_t m` for `c` steps is exactly the run of `t` on
`σ_t ms` for `c - j` steps.  The context survives only as the time `j` and the residue `ms` (the datum's
arguments), both fixed by `m` alone (`call_unique`). -/
theorem after_call (t : Term) {m : Term} {j c : Nat} {ms : List Term} (hj : Hd j m (on K ms)) (hc : j ≤ c)
    {p : Term} : Hd c (er t I m) p ↔ Hd (c - j) (on t (ms.map (er t I))) p := by
  rw [firing]
  constructor
  · rintro (⟨m', hm, rfl⟩ | ⟨j', d, ms', rfl, hj', hd⟩)
    · rcases Nat.lt_or_ge j c with hlt | hge
      · exact (not_past_call hj hm hlt).elim
      · have e : c = j := Nat.le_antisymm hge hc
        subst e
        rw [hd_det hm hj, sg_call, Nat.sub_self]; exact .refl _
    · obtain ⟨rfl, rfl⟩ := call_unique hj hj'
      rwa [Nat.add_sub_cancel_left]
  · intro h
    exact .inr ⟨j, c - j, ms, by omega, hj, h⟩

/-- **Phase 1: before the call (or with no call) the run is the image of the marked run.**  If the marked run
does not call the mark before time `c`, the run of `σ_t m` for `c` steps is exactly the image of the marked run:
the same marked term for every datum, up to the substitution. -/
theorem before_call (t : Term) {m : Term} {c : Nat} (hn : ∀ j ms, j < c → ¬ Hd j m (on K ms)) {p : Term} :
    Hd c (er t I m) p ↔ ∃ m', Hd c m m' ∧ er t I m' = p := by
  rw [firing]
  constructor
  · rintro (h | ⟨j, d, ms, rfl, hj, hd⟩)
    · exact h
    · cases d with
      | zero => cases hd; exact ⟨on K ms, hj, sg_call t ms⟩
      | succ d => exact absurd hj (hn j ms (by omega))
  · exact .inl

/-! ## THE NO-RETURN LAW (a corollary) -/

/-- **No return.**  Let `O` be any class of outcomes that the datum `t`, once at the head on ANY residue, never
reaches.  Then every `O`-outcome of `σ_t m` is the image of the marked run at the same time: it was reached before
`t` was called, hence the same marked term at the same time for every datum. -/
theorem no_return (t : Term) (O : Term → Prop) (ht : ∀ r d p, Hd d (on t r) p → ¬ O p) {m p : Term} {c : Nat}
    (h : Hd c (er t I m) p) (hp : O p) : ∃ m', Hd c m m' ∧ er t I m' = p := by
  rcases (firing t m).1 h with h' | ⟨j, d, ms, -, -, hd⟩
  · exact h'
  · exact absurd hp (ht _ _ _ hd)

/-- **Blind** (any datum `t₂` in place of `t₁`): under `no_return`'s hypothesis on `t₁`, the run with `t₂` is at the
image of the same marked term at the same time. -/
theorem blind (t₁ t₂ : Term) (O : Term → Prop) (ht : ∀ r d p, Hd d (on t₁ r) p → ¬ O p) {m p : Term} {c : Nat}
    (h : Hd c (er t₁ I m) p) (hp : O p) :
    ∃ m', Hd c m m' ∧ er t₁ I m' = p ∧ Hd c (er t₂ I m) (er t₂ I m') := by
  obtain ⟨m', hm, e⟩ := no_return t₁ O ht h hp
  exact ⟨m', hm, e, SelfStop.er_hd (C := t₂) I hm⟩

/-! ## COROLLARIES (each reproves a library headline from the firing law) -/

section corollaries
open BorrowCounter CompactCounter
open FreeRound (hasK)

/-- **Reproves `CcHalve.sealed`**: `no_return` with `O := (hd · = I)`. -/
theorem sealed {t : Term} (ht : NoReturn t) {m p : Term} {c : Nat} (h : Hd c (er t I m) p) (hp : hd p = I) :
    ∃ m', Hd c m m' ∧ er t I m' = p :=
  no_return t (fun p => hd p = I) (fun r d p hr => ht r d p hr) h hp

/-- **Reproves `CcHalve.core`** (the proof of the library, with `sealed` now a corollary of the firing law). -/
theorem core {t₁ t₂ : Term} (f₁ : NoReturn t₁) (f₂ : NoReturn t₂) (s₁ : hdS t₁ = true) (s₂ : hdS t₂ = true)
    (C : CcHalve.Ctx) {c₁ c₂ : Nat} {l₁ l₂ : List Term}
    (h₁ : Hd c₁ (CcHalve.fill t₁ CcHalve.F0 CcHalve.F1 C) (on CcHalve.F1 l₁))
    (h₂ : Hd c₂ (CcHalve.fill t₂ CcHalve.F0 CcHalve.F1 C) (on CcHalve.F0 l₂)) : False := by
  let m := CcHalve.fill K CcHalve.F0 CcHalve.F1 C
  have e₁ : er t₁ I m = CcHalve.fill t₁ CcHalve.F0 CcHalve.F1 C := CcHalve.er_fill t₁ _ _ rfl rfl C
  have e₂ : er t₂ I m = CcHalve.fill t₂ CcHalve.F0 CcHalve.F1 C := CcHalve.er_fill t₂ _ _ rfl rfl C
  rw [← e₁] at h₁; rw [← e₂] at h₂
  obtain ⟨m₁, hm₁, q₁⟩ := sealed f₁ h₁ (by rw [hd_on]; rfl)
  obtain ⟨m₂, hm₂, q₂⟩ := sealed f₂ h₂ (by rw [hd_on]; rfl)
  have z₁ : (hdS m₁ || hdK m₁) = false := by rw [← CcHalve.hdS_er s₁, q₁, CcHalve.hdS_on]; rfl
  have z₂ : (hdS m₂ || hdK m₂) = false := by rw [← CcHalve.hdS_er s₂, q₂, CcHalve.hdS_on]; rfl
  obtain ⟨a₁, b₁⟩ := FirstCall.or_false_split z₁
  obtain ⟨a₂, -⟩ := FirstCall.or_false_split z₂
  obtain ⟨-, rfl⟩ := hd_cmp hm₁ hm₂ a₁ a₂
  have g₁ : CcHalve.fa (er t₁ I m₁) = some (S ⬝ S) := by rw [q₁]; exact CcHalve.fa_on l₁ rfl
  have g₂ : CcHalve.fa (er t₂ I m₁) = some S := by rw [q₂]; exact CcHalve.fa_on (S :: l₂) rfl
  rw [CcHalve.fa_er t₁ b₁] at g₁; rw [CcHalve.fa_er t₂ b₁] at g₂
  cases hf : CcHalve.fa m₁ with
  | none => rw [hf] at g₁; cases g₁
  | some a =>
    rw [hf] at g₁ g₂
    have u₁ : er t₁ I a = S ⬝ S := Option.some.inj g₁
    have u₂ : er t₂ I a = S := Option.some.inj g₂
    cases a with
    | S => cases u₁
    | K => exact CcHalve.noReturn_ne_S f₂ u₂
    | I => cases u₂
    | app _ _ => cases u₂

/-- **Reproves `CcHalve.no_parity_branch`.** -/
theorem no_parity_branch : ¬ ∃ C : CcHalve.Ctx, ∀ (ds : List Nat) (W E0 E1 : Term), 1 ≤ val ds →
    ∃ c l, Hd c (CcHalve.fill (Cc ds W) E0 E1 C) (on (if val ds % 2 = 0 then E0 else E1) l) := by
  rintro ⟨C, hC⟩
  obtain ⟨c₁, l₁, h₁⟩ := hC [0] T0 CcHalve.F0 CcHalve.F1 (by decide)
  obtain ⟨c₂, l₂, h₂⟩ := hC [1] T0 CcHalve.F0 CcHalve.F1 (by decide)
  exact core (CcHalve.noReturn_T0 0 []) (CcHalve.noReturn_T0 1 []) (CcHalve.Cc_hdS 0 [] T0)
    (CcHalve.Cc_hdS 1 [] T0) C h₁ h₂

/-- **Reproves `ValueLaw.conserve`**: phase 2 of the firing law with the exact running times of the count. -/
theorem conserve (m : Term) (k : Nat) (ds ds' : List Nat) {c : Nat} {l : List Term}
    (h : Hd c (er (Cc (k :: ds) K) I m) (on (Y ⬝ (Q ⬝ Cc ds' K)) l)) :
    ∃ j m', Hd j m m' ∧ hdK m' = true ∧ c + ValueLaw.work ds' + 11 = j + ValueLaw.work (k :: ds) := by
  let t := Cc (k :: ds) K
  obtain ⟨l1, h1⟩ := ValueLaw.state_to_base ds' K l
  have hr : Hd (c + (ValueLaw.work ds' + 11)) (er t I m) (on K l1) := h.trans h1
  rcases (firing t m).1 hr with ⟨m', -, e⟩ | ⟨j, d, ms, e, hj, hd⟩
  · -- an image is never `K`-headed: the count is `S`-headed
    have h' : hd (er t I m') = K := by rw [e, hd_on]; rfl
    have hs : hdS t = true := CcHalve.Cc_hdS k ds K
    rw [ValueLaw.hdS_of_hdK (ValueLaw.hd_er t h')] at hs; cases hs
  · obtain ⟨l2, h2⟩ := ValueLaw.fired_to_base_exact k ds K (ms.map (er t I))
    have := (hd_cmp hd h2 (hdS_onK l1) (hdS_onK l2)).1
    exact ⟨j, on K ms, hj, by rw [ForLoop.hdK_on]; rfl, by omega⟩

/-- **Reproves `FirstCall.first_call_law`**: the transfer is the converse half of the firing law at `d = 0`; the
class of the first argument is the MARKED class invariant (`FirstCall.arrival_class`, from `CopyRegress.class_law`),
a second ingredient that the firing law does not supply. -/
theorem first_call_law (t : Term) {u e e' : Term} {l : List Term} {n : Nat} (hu : hasK u = false)
    (he : hasK e = false) (h : Hd n (u ⬝ K ⬝ e) (on (K ⬝ e') l)) :
    Hd n (u ⬝ t ⬝ e) (on (t ⬝ er t I e') (l.map (er t I))) ∧
      (WriteCompare.Occ t (er t I e') ∨ PassiveNoGo.Pre e (er t I e')) := by
  refine ⟨?_, ?_⟩
  · rw [← FirstCall.sg_start t hu he]
    exact (firing t _).2 (.inr ⟨n, 0, e' :: l, rfl, h, .refl _⟩)
  · rcases FirstCall.arrival_class (FirstCall.start_inv hu he) (.hd h (.refl _)) with h2 | h2
    · exact .inl (FirstCall.occ_sg t h2)
    · have := FirstCall.pre_sg t h2
      rw [FirstCall.sg_clean t he] at this
      exact .inr this

end corollaries

/-! ## THE FIRING LAW, POSITIONAL FORM (two marks, each position filled independently) -/

section positional
open TwoMark (Img ImgL)
variable {P Q : Term → Prop}

/-- a term not headed by `S` is the mark `K` or the mark `I` applied to arguments -/
theorem spine_mark : ∀ {m : Term}, hdS m = false → (∃ lm, m = on K lm) ∨ (∃ lm, m = on I lm)
  | .S, h => by cases h
  | .K, _ => .inl ⟨[], rfl⟩
  | .I, _ => .inr ⟨[], rfl⟩
  | .app f x, h => by
    rcases spine_mark (m := f) h with ⟨lm, rfl⟩ | ⟨lm, rfl⟩
    · exact .inl ⟨lm ++ [x], (TwoMark.on_snoc K x lm).symm⟩
    · exact .inr ⟨lm ++ [x], (TwoMark.on_snoc I x lm).symm⟩

/-- **THE FIRING LAW, positional form.**  `p` is the marked term `m` with each `K` position filled by some `P`-term
and each `I` position by some `Q`-term (independently; `TwoMark.Img`).  A head run of `c` steps from `p` to `q` either
(A) ends at an image of the marked run's term at time `c`; or
(B) the marked run first has a mark at the head at a time `j < c`, as `on h lm` with `h = K` or `h = I`; the real run
is then at `on a l` where `a` FILLS that head position (`P a` for `K`, `Q a` for `I`) and the arguments correspond one
by one (`ImgL`); and the remaining `d = c - j` steps are the run of `a` on `l`. -/
theorem firing_img {m p q : Term} {c : Nat} (hi : Img P Q m p) (h : Hd c p q) :
    (∃ m', Hd c m m' ∧ Img P Q m' q) ∨
    (∃ j d h₀ a lm l, j + d = c ∧ j < c ∧ ((h₀ = K ∧ P a) ∨ (h₀ = I ∧ Q a)) ∧ Hd j m (on h₀ lm) ∧
      Hd j p (on a l) ∧ ImgL P Q lm l ∧ Hd d (on a l) q) := by
  rcases TwoMark.lockstep2 c m p q hi h with h' | ⟨j, m', q', hj, hr, hk, hq, he⟩
  · exact .inl h'
  · obtain ⟨u, hu, hu'⟩ := hd_split j h (Nat.le_of_lt hj)
    rw [hd_det hu hq] at hu'
    rcases spine_mark hk with ⟨lm, rfl⟩ | ⟨lm, rfl⟩
    · obtain ⟨a, l, rfl, ha, hl⟩ := TwoMark.img_spine lm he
      exact .inr ⟨j, c - j, K, a, lm, l, by omega, hj, .inl ⟨rfl, ha⟩, hr, hq, hl, hu'⟩
    · obtain ⟨a, l, rfl, ha, hl⟩ := TwoMark.img_spine lm he
      exact .inr ⟨j, c - j, I, a, lm, l, by omega, hj, .inr ⟨rfl, ha⟩, hr, hq, hl, hu'⟩

/-- **Reproves `TwoMark.fresh_after_call`** (same statement): the positional firing law plus the MARKED stone
invariant `TwoStones.stn_hd` (a second, combinatorial ingredient: the marked run never puts the `I` mark at the head
while two stones stand in front of it). -/
theorem fresh_after_call {ρm Hm ρ H U s f : Term} (hρ : Routes.hasI ρm = false) (hρs : hdS ρm = true)
    (hH : Routes.hasI Hm = false) (r : List Term) (iρ : Img (TwoMark.PU U s) (TwoMark.QF f r) ρm ρ)
    (iH : Img (TwoMark.PU U s) (TwoMark.QF f r) Hm H) {n : Nat} {q : Term}
    (h : Hd n (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) q) :
    (∃ m', Hd n (TwoMark.mstart ρm Hm r) m' ∧ Img (TwoMark.PU U s) (TwoMark.QF f r) m' q ∧
      (hdS m' = true ∨ hdK m' = true) ∧ ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = U ∨ c = s) ∧ Hd j (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) (on c l) ∧
      Hd j (TwoMark.mstart ρm Hm r) (on K lm) ∧ ImgL (TwoMark.PU U s) (TwoMark.QF f r) lm l) := by
  have hs : hdS (TwoMark.mstart ρm Hm r) = true := by
    unfold TwoMark.mstart; rw [SealClosed.hdS_on]; exact hρs
  have g0 : TwoStones.Stn (TwoMark.mstart ρm Hm r) := .inl ⟨hs, TwoMark.mstart_stones hρ hH r⟩
  rcases firing_img (TwoMark.img_start r iρ iH) h with ⟨m', hr, he⟩ | ⟨j, d, h₀, a, lm, l, -, hj, ha, hr, hq, hl, -⟩
  · have st := TwoStones.stn_hd hr g0
    exact .inl ⟨m', hr, he, TwoMark.stn_cases st, TwoStones.stn_not_I st⟩
  · rcases ha with ⟨rfl, ha⟩ | ⟨rfl, -⟩
    · exact .inr ⟨j, a, l, lm, hj, ha, hq, hr, hl⟩
    · exact absurd rfl (TwoStones.stn_not_I (TwoStones.stn_hd hr g0) lm)

end positional

/-! ## Two more readings of phase 2 -/

/-- **Contexts with the same call are the same context after it.**  Two marked terms that call the mark at the same
time on the same residue have, for every datum `t`, the same real run from that time on. -/
theorem same_call (t : Term) {m₁ m₂ : Term} {j c : Nat} {ms : List Term} (h₁ : Hd j m₁ (on K ms))
    (h₂ : Hd j m₂ (on K ms)) (hc : j ≤ c) {p : Term} : Hd c (er t I m₁) p ↔ Hd c (er t I m₂) p := by
  rw [after_call t h₁ hc, after_call t h₂ hc]

/-- **Time law.**  A real run that stops (head not `S`) after the call stops at time `j + d`, where `j` is the call
time of the marked run and `d` the stopping time of the datum on the image of the residue; the end term is the
datum's end term. -/
theorem stop_law (t : Term) {m p p' : Term} {j c d : Nat} {ms : List Term} (hj : Hd j m (on K ms))
    (h : Hd c (er t I m) p) (hp : hdS p = false) (hd : Hd d (on t (ms.map (er t I))) p') (hp' : hdS p' = false) :
    c = j + d ∧ p = p' := by
  have h' : Hd (j + d) (er t I m) p' := (after_call t hj (Nat.le_add_right j d)).2 (by rwa [Nat.add_sub_cancel_left])
  exact hd_cmp h h' hp hp'

/-- Phase 1 needs its hypothesis (the library's `CcHalve.sealed_needs_noReturn`): with `t = S I` and `m = K S S`
(called at time 0), the real run takes a step that the marked run does not. -/
theorem before_call_needs_hyp :
    Hd 1 (er (S ⬝ I) I (K ⬝ S ⬝ S)) (I ⬝ S ⬝ (S ⬝ S)) ∧ ¬ ∃ m', Hd 1 (K ⬝ S ⬝ S) m' :=
  CcHalve.sealed_needs_noReturn


/-! ## Edges of the law (from the review) -/

/-- **The branches overlap at `d = 0`.**  With `t = S`, `m = K`, `c = 0`, `p = S`, both branches of `firing` hold. -/
theorem branches_overlap :
    Hd 0 (er S I K) S ∧
    (∃ m', Hd 0 K m' ∧ er S I m' = S) ∧
    (∃ j d ms, j + d = 0 ∧ Hd j K (on K ms) ∧ Hd d (on S (ms.map (er S I))) S) :=
  ⟨.refl _, ⟨K, .refl _, rfl⟩, ⟨0, 0, [], rfl, .refl _, .refl _⟩⟩

/-- **The branches exclude each other for `d ≥ 1`.**  A marked run of `c` steps and a call at time `j` with
`j + d = c`, `0 < d` do not coexist. -/
theorem excl_pos {m m' : Term} {c j d : Nat} {ms : List Term}
    (hA : Hd c m m') (hj : Hd j m (on K ms)) (hc : j + d = c) (hd : 0 < d) : False := by
  obtain ⟨v, hv, hs⟩ := FirstCall.hd_mid hA (show j < c by omega)
  rw [FirstCall.hd_det hv hj, CcHalve.hdS_on] at hs; cases hs

/-- with the datum `K`, the substitution is the identity, and the law says nothing -/
theorem er_K_id : ∀ m : Term, er K I m = m
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f x => by show er K I f ⬝ er K I x = _; rw [er_K_id f, er_K_id x]

/-- **`firing_img` is one direction only: `Img` forgets sharing.**  `m = p = S S S K` (the hole filled by `K`); the
marked run reaches `S K (S K)`; `S K (S S)` is an `Img` of that term (second copy filled by `S`), but `p` does not
reach it. -/
theorem img_converse_fails :
    TwoMark.Img (fun _ => True) (fun _ => True) (S ⬝ S ⬝ S ⬝ K) (S ⬝ S ⬝ S ⬝ K) ∧
    Hd 1 (S ⬝ S ⬝ S ⬝ K) (S ⬝ K ⬝ (S ⬝ K)) ∧
    TwoMark.Img (fun _ => True) (fun _ => True) (S ⬝ K ⬝ (S ⬝ K)) (S ⬝ K ⬝ (S ⬝ S)) ∧
    ¬ Hd 1 (S ⬝ S ⬝ S ⬝ K) (S ⬝ K ⬝ (S ⬝ S)) := by
  refine ⟨by simp [TwoMark.Img], .step rfl rfl (.refl _),
    ⟨_, _, rfl, ⟨_, _, rfl, rfl, trivial⟩, ⟨_, _, rfl, rfl, trivial⟩⟩, ?_⟩
  intro h
  have h2 : Hd 1 (S ⬝ S ⬝ S ⬝ K) (S ⬝ K ⬝ (S ⬝ K)) := .step rfl rfl (.refl _)
  have := FirstCall.hd_det h h2
  cases this

/-- with the datum `I`, the run stops at the call (branch (B) only with `d = 0`) -/
theorem I_datum_stops {r : List Term} {d : Nat} {p : Term} (h : Hd d (on I r) p) : d = 0 := by
  cases h with
  | refl => rfl
  | step _ hs _ => rw [CcHalve.hdS_on] at hs; cases hs

end Firing

/-! ## Fidelity: the corollaries have the library statements -/

example : type_of% @CcHalve.sealed := @Firing.sealed
example : type_of% @CcHalve.core := @Firing.core
example : type_of% @CcHalve.no_parity_branch := @Firing.no_parity_branch
example : type_of% @ValueLaw.conserve := @Firing.conserve
example : type_of% @FirstCall.first_call_law := @Firing.first_call_law
example : type_of% @TwoMark.fresh_after_call := @Firing.fresh_after_call

example : type_of% @CcHalve.sealed := by with_reducible exact @Firing.sealed
example : type_of% @CcHalve.core := by with_reducible exact @Firing.core
example : type_of% @CcHalve.no_parity_branch := by with_reducible exact @Firing.no_parity_branch
example : type_of% @ValueLaw.conserve := by with_reducible exact @Firing.conserve
example : type_of% @FirstCall.first_call_law := by with_reducible exact @Firing.first_call_law
example : type_of% @TwoMark.fresh_after_call := by with_reducible exact @Firing.fresh_after_call
