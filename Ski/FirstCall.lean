import Ski.ForLoop
import Ski.SpineQueue
open Term HnfS

/-!
# FirstCall: what a token receives when it first comes to the head

THE SETTING.  Head runs are `Hd` runs: every term before the last is `S`-headed, so a run stops when anything other
than `S` is at the head.  The token's occurrences are marked by the inert atom `K` (the MARKED run); the substitution
`σ_t := SelfStop.er t I` (the atom `K` ↦ `t`; `S`, `I` fixed) gives the REAL run of the token `t`.  The FIRST CALL is
defined by the marked run: the first time a marked occurrence is at the head.  (For a pure `t` the real term has no
"t at the head" of its own: every term has head `S`.)

WHAT IS PROVED, in plain words.  A token placed after a token-free prefix `u` and before ONE token-free entry `e` is,
at its first head call, handed an argument whose pre-image contains the mark or begins with `e`.  The marked half is
`ForLoop.passenger_law`, extended to any K-free unit (`arrival_class` repeats its proof for any `Inv` start and any
`FR` run).  New here: `lockstep` (any head run from `σ_t m` is the image of the marked run until the marked run has
`K` at the head; the forward half is `SelfStop.er_step` / `SelfStop.er_hd`) and the transfer of the law to the real
run for ANY token `t` (`first_call_inv`, `first_call_law`, `first_call_clean`, `no_bare_first_call`,
`first_call_total`, `first_call_total_u`).  With nothing behind the token, the argument contains the token
(`first_call_last`, `first_call_last_real`).  The same law holds at every arrival of a copy not yet fired
(`MR`, `mr_fr`, `mr_image`, `mr_complete`, `every_call_inv`, `every_call_law`; `t` free of the mark).
`lockstep_excl`: the two outcomes of `lockstep` exclude each other, so its second outcome is the first call, strictly
before `n`.

THE SHARP FORM is the pre-image one: `hasK e′ ∨ Pre e e′`.  The real-side form `Occ t r′ ∨ Pre e r′` is weaker,
because the substitution is not injective: `r′` may contain `t` by coincidence, and for `t = S` every `S`-headed term
contains `t` (`occ_S`).

WHEN THE LAW SAYS NOTHING.  `Pre e g` is a spine prefix (`g = e x₁ … xₘ`, the `xᵢ` not constrained): for `e = S`
every `S`-headed term is `e`-headed (`pre_S`), so the law then excludes nothing pure.  A bare rest `r` IS handed over
when `r` is `e`-headed: `S S r t r ⇒² t r (r t r)` (`bare_when_e_headed`, with the count `r` equal to the entry `e`).
So "the first argument is never the bare count `r`" holds only when `r` is not `e`-headed and, on the real side, does
not contain `t`.  Whether a K-free first argument at the first call can have `m ≥ 1` is open.

HYPOTHESES A DESIGN CAN BREAK.
 * The token inside the unit: `unit_holds_token`, `refuted_tainted_unit`.
 * A second token-free entry behind, not `e`-headed: refuted for the unit the atom `S` (`behind_two_S`,
   `refuted_entry_behind_S`); open for compound units: the four worked candidates (`compound_1` … `compound_4`) all
   stay inside the law, and nothing is proved for them.
 * Acting through the fired token's parts or a rebuilt copy: `part_call`, `part_call_marked` (the parts get
   token-free first arguments; a copy of `t` that the run rebuilds is unmarked text and is not tracked).
 * An entry behind that is a spine prefix of the wanted argument (e.g. the count headed by `e`): `bare_when_e_headed`.
 * A count that contains the reader's text (the real-side form then holds by coincidence).

WHAT THIS IS NOT.  Not a statement that anything is consumed: an argument "containing the token" may be `r t` with
`r` intact.  Nothing about comparison or about what a reader computes.  Nothing about entries standing behind the
token beyond the first (`branch_second`: the entry right behind can be handed over bare, which the law allows).  No
claim about universality.

Method: no search and no enumeration; the pins are runs of 1 to 4 steps (`.of_runH rfl`, with symbolic parameters).

AFTER REVIEW (statement fidelity; mechanical check; 2026-12-13).  Every result elaborates with axioms `propext` and
`Quot.sound` only (many with fewer); no `sorry`.  Altered pins with wrong targets were checked
to fail.  Every statement matches its doc.  `lockstep`'s outcomes are exclusive (`lockstep_excl`), so its second
outcome is the first call, strictly before `n`.  The marked half of `first_call_law` is `ForLoop.passenger_law`
extended to atomic units; the new content is the transfer to the real run for any `t`.  CORRECTION to an earlier
reading: "a reader behind a count `r` is never handed `r` bare" is false as stated (`bare_when_e_headed`).  Correct
form: at its first call a reader `t` behind a count `r` (start `u r t e`, `u r` and `e` K-free, nothing K-free and not
`e`-headed behind `e`) gets `σ_t e′` where `e′` contains the marked token or is `e`-headed; so `r` bare is excluded
only when `r` is not `e`-headed, and on the real side only when `r` does not contain `t`.  Weak when `e` is a short
spine prefix (`e = S`: every pure term is `e`-headed) and, on the real side, when `t` is small (`t = S`).  A second
K-free entry behind is refuted for the unit `S` only; for compound units no witness was found (four families tried)
and nothing is proved.  `every_call_law` covers every call of a copy that is still the atom `K` (including copies
duplicated before or after other firings); it does not cover calls of the fired text, its parts, or a copy the fired
text rebuilds.  `mr_complete` needs `t` K-free and `S`-headed.
-/

namespace FirstCall
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open PassiveNoGo (Inv Cl Pre FR tK tK_app not_tK)
open FreeRound (hasK hasK_app)
open WriteCompare (Occ)
open SelfStop (er er_step er_hd)
open GrowthWall (args args_on)

/-! ## Substitution facts -/

theorem or_false_split {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- `σ_t` fixes every K-free term. -/
theorem sg_clean (t : Term) : ∀ {x : Term}, hasK x = false → er t I x = x
  | .S, _ => rfl
  | .K, h => by cases h
  | .I, _ => rfl
  | .app f x, h => by
    have h' := or_false_split (show (hasK f || hasK x) = false from h)
    show er t I f ⬝ er t I x = _
    rw [sg_clean t h'.1, sg_clean t h'.2]

/-- The image of a K-containing term contains `t` (syntactically, at the image of a marked position). -/
theorem occ_sg (t : Term) : ∀ {a : Term}, hasK a = true → Occ t (er t I a)
  | .K, _ => .refl
  | .S, h => by cases h
  | .I, h => by cases h
  | .app f x, h => by
    rcases (hasK_app f x).1 h with h | h
    · exact .left _ (occ_sg t h)
    · exact .right _ (occ_sg t h)

theorem pre_sg (t : Term) {e a : Term} (h : Pre e a) : Pre (er t I e) (er t I a) := by
  induction h with
  | refl => exact .refl
  | app x _ ih => exact .app _ ih

theorem hdK_clean : ∀ {u : Term}, hasK u = false → hdK u = false
  | .S, _ => rfl
  | .K, h => by cases h
  | .I, _ => rfl
  | .app f x, h => hdK_clean (u := f) (or_false_split (show (hasK f || hasK x) = false from h)).1

/-- Where the marked term is not `K`-headed, the image has head `S` exactly when the marked term has. -/
theorem hdS_sg (t : Term) : ∀ {m : Term}, hdK m = false → hdS (er t I m) = hdS m
  | .S, _ => rfl
  | .K, h => by cases h
  | .I, _ => rfl
  | .app f _, h => hdS_sg t (m := f) h

theorem hd_det {n : Nat} {a b b' : Term} (h1 : Hd n a b) (h2 : Hd n a b') : b = b' :=
  Option.some.inj (h1.iter.1.symm.trans h2.iter.1)

/-! ## THE TRANSFER PRINCIPLE: lockstep until the marked atom is at the head -/

/-- **LOCKSTEP.**  Any head run of `n` steps from the image `σ_t m` either is the image of the marked run of `n`
steps, or the marked run has `K` at the head at an earlier time `j < n`.  `t` is ANY term. -/
theorem lockstep (t : Term) : ∀ (n : Nat) (m p : Term), Hd n (er t I m) p →
    (∃ m', Hd n m m' ∧ er t I m' = p) ∨ (∃ j m', j < n ∧ Hd j m m' ∧ hdK m' = true) := by
  intro n
  induction n with
  | zero => intro m p h; cases h; exact .inl ⟨m, .refl _, rfl⟩
  | succ n ih =>
    intro m p h
    cases hK : hdK m with
    | true => exact .inr ⟨0, m, Nat.succ_pos n, .refl _, hK⟩
    | false =>
      cases h with
      | step h1 hs h' =>
        rw [hdS_sg t hK] at hs
        cases hm : step? m with
        | none => rw [ForLoop.er_step_none t I hm hs] at h1; cases h1
        | some m1 =>
          rw [er_step I hm hs] at h1; cases h1
          rcases ih m1 p h' with ⟨m', hr, he⟩ | ⟨j, m', hj, hr, hk⟩
          · exact .inl ⟨m', .step hm hs hr, he⟩
          · exact .inr ⟨j + 1, m', Nat.succ_lt_succ hj, .step hm hs hr, hk⟩

/-- A head run of `n` steps has an `S`-headed term at every time `j < n`. -/
theorem hd_mid : ∀ {n j : Nat} {a b : Term}, Hd n a b → j < n → ∃ c, Hd j a c ∧ hdS c = true
  | _ + 1, 0, a, _, .step _ hs _, _ => ⟨a, .refl _, hs⟩
  | _ + 1, j + 1, _, _, .step h1 hs h', hj => by
    obtain ⟨c, hc, hc'⟩ := hd_mid h' (Nat.lt_of_succ_lt_succ hj)
    exact ⟨c, .step h1 hs hc, hc'⟩

/-- The two outcomes of `lockstep` exclude each other: a marked run that lasts `n` steps has no `K`-headed term at a
time `j < n`.  So the second outcome names the first call, strictly before `n`. -/
theorem lockstep_excl {n j : Nat} {m a c : Term} (h1 : Hd n m a) (h2 : Hd j m c) (hj : j < n)
    (hk : hdK c = true) : False := by
  obtain ⟨c', hc', hs⟩ := hd_mid h1 hj
  have : c = c' := hd_det h2 hc'
  subst this
  rw [ParityReader.hdK_of_hdS hs] at hk; cases hk

theorem on_cons_app : ∀ (l : List Term) (h x : Term), ∃ f y, on h (x :: l) = f ⬝ y
  | [], h, x => ⟨h, x, rfl⟩
  | y :: l, h, x => on_cons_app l (h ⬝ x) y

theorem hd_app_of_pos : ∀ {n : Nat} {t v : Term}, Hd (n + 1) t v → ∃ f x, v = f ⬝ x
  | 0, _, _, .step h1 hs h' => by
    cases h'
    obtain ⟨a, b, c, r, -, -, -, e⟩ := SpineQueue.step_inv h1 hs
    rw [e]; exact on_cons_app _ _ _
  | _ + 1, _, _, .step _ _ h' => hd_app_of_pos h'

/-- A marked run from a term that is not `K`-headed, ending `K`-headed: `K` stands on at least one argument. -/
theorem arrive {n : Nat} {m v : Term} (h : Hd n m v) (hm : hdK m = false) (hv : hdK v = true) :
    ∃ e' l, v = on (K ⬝ e') l := by
  cases n with
  | zero => cases h; rw [hm] at hv; cases hv
  | succ n =>
    obtain ⟨f, x, e⟩ := hd_app_of_pos h
    obtain ⟨l, hl⟩ := ForLoop.spineK hv
    cases l with
    | nil => rw [hl] at e; cases e
    | cons e' l => exact ⟨e', l, hl⟩

theorem sg_arrive (t e' : Term) (l : List Term) :
    er t I (on (K ⬝ e') l) = on (t ⬝ er t I e') (l.map (er t I)) := ForLoop.er_on t I l (K ⬝ e')

/-! ## THE LAW at the first call, from any `Inv` start -/

/-- The class law at an arrival (this repeats the proof of `ForLoop.passenger_law`, for any `Inv` start and any `FR` run). -/
theorem arrival_class {e m e' : Term} {l : List Term} (it : Inv tK (Cl tK e) m) (h : FR tK m (on (K ⬝ e') l)) :
    hasK e' = true ∨ Pre e e' := by
  cases hk : hasK e' with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    rcases CopyRegress.pre_dec e e' with p | np
    · exact p
    · exact absurd (by simpa using CopyRegress.occ_entry K e' [] l)
        (CopyRegress.class_law h it (f := K) rfl hk np)

/-- **FIRST CALL, `Inv` form.**  If the marked run from an `Inv` start `m` has `K` at the head after `n` steps (every
earlier term is `S`-headed: this is the first arrival), then for ANY term `t` the real run from `σ_t m` has, after
exactly `n` steps, `t` at that place on the first argument `σ_t e'`, where `e'` contains `K` or is `e`-headed. -/
theorem first_call_inv (t : Term) {e m e' : Term} {l : List Term} {n : Nat} (it : Inv tK (Cl tK e) m)
    (h : Hd n m (on (K ⬝ e') l)) :
    Hd n (er t I m) (on (t ⬝ er t I e') (l.map (er t I))) ∧ (hasK e' = true ∨ Pre e e') :=
  ⟨sg_arrive t e' l ▸ er_hd I h, arrival_class it (.hd h (.refl _))⟩

/-- **THE REAL RUN, TOTAL FORM.**  Every head run of `n` steps from `σ_t m` (`m` an `Inv` start, not `K`-headed) is
either the image of the marked run (no marked occurrence has been at the head before time `n`), or passes, at a time
`j < n`, through the first call, whose first argument is `σ_t e'` with `e'` K-containing or `e`-headed. -/
theorem first_call_total (t : Term) {e m : Term} (it : Inv tK (Cl tK e) m) (h0 : hdK m = false) {n : Nat} {p : Term}
    (h : Hd n (er t I m) p) :
    (∃ m', Hd n m m' ∧ er t I m' = p) ∨
    (∃ j e' l, j < n ∧ Hd j m (on (K ⬝ e') l) ∧ Hd j (er t I m) (on (t ⬝ er t I e') (l.map (er t I))) ∧
      (hasK e' = true ∨ Pre e e')) := by
  rcases lockstep t n m p h with h' | ⟨j, m', hj, hr, hk⟩
  · exact .inl h'
  · obtain ⟨e', l, rfl⟩ := arrive hr h0 hk
    exact .inr ⟨j, e', l, hj, hr, (first_call_inv t it hr).1, (first_call_inv t it hr).2⟩

/-! ## The start `u t e`: unit-and-rest `u` (any K-free term), token, the entry `e` behind it -/

theorem start_inv {u e : Term} (hu : hasK u = false) (he : hasK e = false) : Inv tK (Cl tK e) (u ⬝ K ⬝ e) :=
  ForLoop.node (ForLoop.node (ForLoop.clean hu) trivial (.inl hu)) (ForLoop.clean he) (.inr (.inr .refl))

theorem sg_start (t : Term) {u e : Term} (hu : hasK u = false) (he : hasK e = false) :
    er t I (u ⬝ K ⬝ e) = u ⬝ t ⬝ e := by
  show er t I u ⬝ t ⬝ er t I e = _
  rw [sg_clean t hu, sg_clean t he]

/-- **THE FIRST-CALL LAW for any token `t`.**  `u`, `e` K-free.  If the marked run `u K e` first has `K` at the head
after `n` steps, on the first argument `e'`, then the real run `u t e` has, after exactly `n` steps, `t` there on the
first argument `σ_t e'`, and `σ_t e'` contains `t` (at a marked position) or is headed by `e`. -/
theorem first_call_law (t : Term) {u e e' : Term} {l : List Term} {n : Nat} (hu : hasK u = false)
    (he : hasK e = false) (h : Hd n (u ⬝ K ⬝ e) (on (K ⬝ e') l)) :
    Hd n (u ⬝ t ⬝ e) (on (t ⬝ er t I e') (l.map (er t I))) ∧ (Occ t (er t I e') ∨ Pre e (er t I e')) := by
  obtain ⟨h1, h2⟩ := first_call_inv t (start_inv hu he) h
  rw [sg_start t hu he] at h1
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · exact .inl (occ_sg t h2)
  · have := pre_sg t h2
    rw [sg_clean t he] at this
    exact .inr this

/-- The pre-image form: a K-free pre-image of the first argument is `e`-headed, and is its own image. -/
theorem first_call_clean (t : Term) {u e e' : Term} {l : List Term} {n : Nat} (hu : hasK u = false)
    (he : hasK e = false) (h : Hd n (u ⬝ K ⬝ e) (on (K ⬝ e') l)) (hc : hasK e' = false) :
    Pre e e' ∧ er t I e' = e' := by
  rcases (first_call_inv t (start_inv hu he) h).2 with h2 | h2
  · rw [hc] at h2; cases h2
  · exact ⟨h2, sg_clean t hc⟩

/-- **USABLE FORM (exclusion).**  At the time `n` of the first call (fixed by the marked run), however the real term
is written as `t r' l'`: `r'` contains `t` or is `e`-headed.  So a first argument that is `t`-free and not
`e`-headed is excluded. -/
theorem no_bare_first_call (t : Term) {u e e' r' : Term} {l l' : List Term} {n : Nat} (hu : hasK u = false)
    (he : hasK e = false) (h : Hd n (u ⬝ K ⬝ e) (on (K ⬝ e') l)) (h' : Hd n (u ⬝ t ⬝ e) (on (t ⬝ r') l')) :
    Occ t r' ∨ Pre e r' := by
  obtain ⟨h1, h2⟩ := first_call_law t hu he h
  have e1 := congrArg args (hd_det h' h1)
  rw [args_on, args_on] at e1
  have e2 : args t ++ ([r'] ++ l') = args t ++ ([er t I e'] ++ l.map (er t I)) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact e1
  have e3 := List.append_cancel_left e2
  injection e3 with e4 _
  rw [e4]; exact h2

/-- The real run, total form, for the start `u t e`. -/
theorem first_call_total_u (t : Term) {u e : Term} (hu : hasK u = false) (he : hasK e = false) {n : Nat} {p : Term}
    (h : Hd n (u ⬝ t ⬝ e) p) :
    (∃ m', Hd n (u ⬝ K ⬝ e) m' ∧ er t I m' = p) ∨
    (∃ j e' l, j < n ∧ Hd j (u ⬝ K ⬝ e) (on (K ⬝ e') l) ∧ Hd j (u ⬝ t ⬝ e) (on (t ⬝ er t I e') (l.map (er t I))) ∧
      (Occ t (er t I e') ∨ Pre e (er t I e'))) := by
  rw [← sg_start t hu he] at h
  rcases lockstep t n _ p h with h' | ⟨j, m', hj, hr, hk⟩
  · exact .inl h'
  · obtain ⟨e', l, rfl⟩ := arrive hr (show hdK u = false from hdK_clean hu) hk
    exact .inr ⟨j, e', l, hj, hr, (first_call_law t hu he hr).1, (first_call_law t hu he hr).2⟩


/-! ## No entry behind the token: the first argument contains the token -/

theorem pre_hasK {e g : Term} (h : Pre e g) (he : hasK e = true) : hasK g = true := by
  induction h with
  | refl => exact he
  | app x _ ih => exact (hasK_app _ x).2 (.inl ih)

/-- **Nothing behind the token** (`u K`, `u` K-free): at the first arrival of `K` its first argument contains `K`. -/
theorem first_call_last {u e' : Term} {l : List Term} {n : Nat} (hu : hasK u = false)
    (h : Hd n (u ⬝ K) (on (K ⬝ e') l)) : hasK e' = true := by
  have it : Inv tK (Cl tK K) (u ⬝ K) := ForLoop.node (ForLoop.clean hu) trivial (.inl hu)
  rcases arrival_class it (.hd h (.refl _)) with h2 | h2
  · exact h2
  · exact pre_hasK h2 rfl

/-- … so for any token `t`, with nothing behind it, the first argument at the first call contains `t`. -/
theorem first_call_last_real (t : Term) {u e' : Term} {l : List Term} {n : Nat} (hu : hasK u = false)
    (h : Hd n (u ⬝ K) (on (K ⬝ e') l)) :
    Hd n (u ⬝ t) (on (t ⬝ er t I e') (l.map (er t I))) ∧ Occ t (er t I e') := by
  have h1 := sg_arrive t e' l ▸ er_hd (C := t) I h
  have e0 : er t I (u ⬝ K) = u ⬝ t := by show er t I u ⬝ t = _; rw [sg_clean t hu]
  rw [e0] at h1
  exact ⟨h1, occ_sg t (first_call_last hu h)⟩

/-! ## EVERY call of a never-fired copy (K-free token): the marked run with head firings by `t` -/

/-- The marked run of the token `t`: head steps, and firing a HEAD `K` by the text `t`. -/
inductive MR (t : Term) : Term → Term → Prop
  | refl (m : Term) : MR t m m
  | hd {n : Nat} {m u v : Term} : Hd n m u → MR t u v → MR t m v
  | fire {v : Term} (l : List Term) : MR t (on t l) v → MR t (on K l) v

theorem mr_fr {t m v : Term} (ht : hasK t = false) (h : MR t m v) : FR tK m v := by
  induction h with
  | refl _ => exact .refl _
  | hd h _ ih => exact .hd h ih
  | fire l _ ih => exact .fire l (not_tK ht) ih

theorem sg_fire (t : Term) (ht : hasK t = false) (l : List Term) : er t I (on K l) = er t I (on t l) := by
  rw [ForLoop.er_on, ForLoop.er_on]
  show on t _ = on (er t I t) _
  rw [sg_clean t ht]

/-- The image of a marked run with firings is a real head run (a firing takes no step). -/
theorem mr_image {t m v : Term} (ht : hasK t = false) (h : MR t m v) : ∃ n, Hd n (er t I m) (er t I v) := by
  induction h with
  | refl _ => exact ⟨0, .refl _⟩
  | hd h _ ih => obtain ⟨k, ih⟩ := ih; exact ⟨_, (er_hd I h).trans ih⟩
  | fire l _ ih => obtain ⟨k, ih⟩ := ih; exact ⟨k, sg_fire t ht l ▸ ih⟩

/-- Completeness: every real head run from `σ_t m` is the image of a marked run with firings (`t` K-free with head
`S`; for pure `t` this is `ForLoop.pure_to_marked` with the exact run relation instead of the liberal `FR`). -/
theorem mr_complete {t : Term} (ht : hasK t = false) (hts : hdS t = true) : ∀ (n : Nat) (m p : Term),
    Hd n (er t I m) p → ∃ m', MR t m m' ∧ er t I m' = p := by
  intro n
  induction n with
  | zero => intro m p h; cases h; exact ⟨m, .refl _, rfl⟩
  | succ n ih =>
    have sstep : ∀ m p, hdS m = true → Hd (n + 1) (er t I m) p → ∃ m', MR t m m' ∧ er t I m' = p := by
      intro m p hs h
      cases h with
      | step h1 _ h' =>
        cases hm : step? m with
        | none => rw [ForLoop.er_step_none t I hm hs] at h1; cases h1
        | some m1 =>
          rw [er_step I hm hs] at h1; cases h1
          obtain ⟨m', hr, he⟩ := ih m1 p h'
          exact ⟨m', .hd (.step hm hs (.refl _)) hr, he⟩
    intro m p h
    rcases ForLoop.head_cases m with hs | hk | ⟨_, _, l, rfl⟩
    · exact sstep m p hs h
    · obtain ⟨l, rfl⟩ := ForLoop.spineK hk
      rw [sg_fire t ht l] at h
      obtain ⟨m', hr, he⟩ := sstep (on t l) p (by rw [ForLoop.hdS_on]; exact hts) h
      exact ⟨m', .fire l hr, he⟩
    · rw [ForLoop.er_on] at h
      cases h with
      | step _ hs _ => rw [ForLoop.hdS_on] at hs; cases hs

/-- **EVERY CALL of a never-fired copy.**  `t` K-free, `m` an `Inv` start.  Whenever the marked run with firings has
a stored copy `K` at the head, its first argument contains a stored copy or is `e`-headed; and the real run reaches
the image. -/
theorem every_call_inv {t e m e' : Term} {l : List Term} (ht : hasK t = false) (it : Inv tK (Cl tK e) m)
    (h : MR t m (on (K ⬝ e') l)) :
    (hasK e' = true ∨ Pre e e') ∧ ∃ n, Hd n (er t I m) (on (t ⬝ er t I e') (l.map (er t I))) :=
  ⟨arrival_class it (mr_fr ht h), by obtain ⟨n, hn⟩ := mr_image ht h; exact ⟨n, sg_arrive t e' l ▸ hn⟩⟩

theorem every_call_law {t u e e' : Term} {l : List Term} (ht : hasK t = false) (hu : hasK u = false)
    (he : hasK e = false) (h : MR t (u ⬝ K ⬝ e) (on (K ⬝ e') l)) :
    (hasK e' = true ∨ Pre e e') ∧ ∃ n, Hd n (u ⬝ t ⬝ e) (on (t ⬝ er t I e') (l.map (er t I))) := by
  have := every_call_inv ht (start_inv hu he) h
  rw [sg_start t hu he] at this
  exact this

/-! ## SCOPE: both branches occur; what is outside (pinned) -/

/-- Branch 1 (a stale copy: `CompactCounter.calls_first` with one entry behind): the first argument `b K` contains the token. -/
theorem branch_first (a b e : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ a) ⬝ b ⬝ K ⬝ e) (on (K ⬝ (b ⬝ K)) [a ⬝ K ⬝ (b ⬝ K), e]) := .of_runH rfl

/-- … and it is not `e`-headed unless `b` is. -/
theorem branch_first_only {b e : Term} (he : hasK e = false) (hb : ¬ Pre e b) : ¬ Pre e (b ⬝ K) := by
  intro p
  rcases PassiveNoGo.pre_inv p with h | ⟨g', x, h, p'⟩
  · rw [← h] at he
    have := (hasK_app b K).2 (.inr rfl)
    rw [he] at this; cases this
  · injection h with h1 _
    exact hb (h1 ▸ p')

/-- Branch 2 (`CompactCounter.calls_second`): the first argument is the bare entry behind the token. -/
theorem branch_second (β z : Term) : Hd 2 (S ⬝ S ⬝ β ⬝ K ⬝ z) (on (K ⬝ z) [β ⬝ K ⬝ z]) := .of_runH rfl

/-- The same two, real, for any token `t`. -/
theorem real_first (a b t e : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ a) ⬝ b ⬝ t ⬝ e) (on (t ⬝ (b ⬝ t)) [a ⬝ t ⬝ (b ⬝ t), e]) := .of_runH rfl
theorem real_second (β t z : Term) : Hd 2 (S ⬝ S ⬝ β ⬝ t ⬝ z) (on (t ⬝ z) [β ⬝ t ⬝ z]) := .of_runH rfl

/-! ## When the law says nothing -/

/-- For `e = S` every `S`-headed term is `e`-headed: the branch `Pre e e′` then excludes nothing pure. -/
theorem pre_S : ∀ {g : Term}, hdS g = true → Pre S g
  | .S, _ => .refl
  | .app f x, h => .app x (pre_S (g := f) h)

/-- For the token `t = S`, the real-side branch `Occ t r′` holds for every `S`-headed `r′`. -/
theorem occ_S : ∀ {g : Term}, hdS g = true → Occ S g
  | .S, _ => .refl
  | .app f x, h => .left x (occ_S (g := f) h)

/-- A bare count `r` is handed to the token when `r` is `e`-headed: the unit `S S r`, the count `r`, the entry
`e = r`; marked run. -/
theorem bare_when_e_headed_marked (r : Term) : Hd 2 (S ⬝ S ⬝ r ⬝ K ⬝ r) (on (K ⬝ r) [r ⬝ K ⬝ r]) := .of_runH rfl

/-- … and the real run for any token `t`: `S S r t r ⇒² t r (r t r)`. -/
theorem bare_when_e_headed (r t : Term) : Hd 2 (S ⬝ S ⬝ r ⬝ t ⬝ r) (on (t ⬝ r) [r ⬝ t ⬝ r]) := .of_runH rfl

/-- OUTSIDE 1, the token is part of the unit (`u` not K-free): the unit's copy is called on the bare rest `r`. -/
theorem unit_holds_token (b r e : Term) :
    Hd 1 (S ⬝ K ⬝ b ⬝ r ⬝ K ⬝ e) (on (K ⬝ r) [b ⬝ r, K, e]) := .of_runH rfl

/-- REFUTED: the law without `hasK u = false`. -/
theorem refuted_tainted_unit :
    ¬ ∀ (u e e' : Term) (n : Nat) (l : List Term), hasK e = false → Hd n (u ⬝ K ⬝ e) (on (K ⬝ e') l) →
      (hasK e' = true ∨ Pre e e') := by
  intro h
  rcases h (S ⬝ K ⬝ S ⬝ S) (S ⬝ S) S 1 [S ⬝ S, K, S ⬝ S] rfl (unit_holds_token S S (S ⬝ S)) with h | h
  · cases h
  · cases h

/-- OUTSIDE 2, a K-free entry behind `e` (not `e`-headed): with the unit the bare atom `S`, the token is called on
the SECOND entry behind it. -/
theorem behind_two_S (e r : Term) : Hd 1 (S ⬝ K ⬝ e ⬝ r) (on (K ⬝ r) [e ⬝ r]) := .of_runH rfl

/-- REFUTED, for the unit the atom `S`: the law with one more K-free entry behind `e`. -/
theorem refuted_entry_behind_S :
    ¬ ∀ (u e r e' : Term) (n : Nat) (l : List Term), hasK u = false → hasK e = false → hasK r = false →
      Hd n (u ⬝ K ⬝ e ⬝ r) (on (K ⬝ e') l) → (hasK e' = true ∨ Pre e e') := by
  intro h
  rcases h S (S ⬝ S) S S 1 [S ⬝ S ⬝ S] rfl rfl rfl (behind_two_S (S ⬝ S) S) with h | h
  · cases h
  · cases h

/-- OUTSIDE 3, after the first call the PARTS of the token's text are unmarked: the token `S (S D) B`, called first
on the bare entry `z` behind it (branch 2), hands its part `D` the first argument `B z`: token-free and not
`z`-headed whenever `B` is. -/
theorem part_call (β D B z : Term) :
    Hd 4 (S ⬝ S ⬝ β ⬝ (S ⬝ (S ⬝ D) ⬝ B) ⬝ z)
      (on (D ⬝ (B ⬝ z)) [z ⬝ (B ⬝ z), β ⬝ (S ⬝ (S ⬝ D) ⬝ B) ⬝ z]) := .of_runH rfl

/-- The same in the marked run with a firing. -/
theorem part_call_marked (β D B z : Term) :
    MR (S ⬝ (S ⬝ D) ⬝ B) (S ⬝ S ⬝ β ⬝ K ⬝ z) (on (D ⬝ (B ⬝ z)) [z ⬝ (B ⬝ z), β ⬝ K ⬝ z]) :=
  .hd (branch_second β z) (.fire [z, β ⬝ K ⬝ z] (.hd (n := 2)
    (.of_runH (a := S ⬝ (S ⬝ D) ⬝ B ⬝ z ⬝ (β ⬝ K ⬝ z)) rfl) (.refl _)))

/-! ## One entry behind: what is known

For a compound unit `u` and a second K-free entry `r` behind `e`, no start is known whose first call hands the token
a K-free argument that is not `e`-headed.  Four worked units, with `e` and `r` arbitrary; in each the first argument
contains the mark or is `e` itself.  These are pins, not a theorem about compound units. -/

/-- Unit `S (S S) S`: the first argument `K (S K) e` contains the mark. -/
theorem compound_1 (e r : Term) : Hd 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ e ⬝ r)
    (on (K ⬝ (K ⬝ (S ⬝ K) ⬝ e)) [e ⬝ (K ⬝ (S ⬝ K) ⬝ e), r]) := .of_runH rfl

/-- Unit `S (S S)`: the first argument is `e`. -/
theorem compound_2 (e r : Term) : Hd 3 (S ⬝ (S ⬝ S) ⬝ K ⬝ e ⬝ r)
    (on (K ⬝ e) [r, e ⬝ (K ⬝ e) ⬝ r]) := .of_runH rfl

/-- Unit `S (S S a) b`: the first argument `b K` contains the mark. -/
theorem compound_3 (a b e r : Term) : Hd 3 (S ⬝ (S ⬝ S ⬝ a) ⬝ b ⬝ K ⬝ e ⬝ r)
    (on (K ⬝ (b ⬝ K)) [a ⬝ K ⬝ (b ⬝ K), e, r]) := .of_runH rfl

/-- Unit `S S S`: the first argument is `e`. -/
theorem compound_4 (e r : Term) : Hd 2 (S ⬝ S ⬝ S ⬝ K ⬝ e ⬝ r)
    (on (K ⬝ e) [S ⬝ K ⬝ e, r]) := .of_runH rfl

end FirstCall
