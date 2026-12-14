import Ski.PassiveNoGo
import Ski.NoQuine
open Term HnfS

/-!
# CopyRegress: stored copies of the program as arguments, across firings

Notes: `notes/UNIV-P4-FEEDBACK.md` §326 (the stalled design D1, slot `S S P y`), §327 (the hand analysis R1–R4).  No
script, no search, no enumeration.  Everything is proved for all terms; four runs of 1 or 2 steps are kernel-checked
(`.of_runH rfl`, every piece symbolic).

THE MODEL.  Stored copies of the program are the inert atom `K`; "clean" = `K`-free (`hasK t = false`).  A head run
`Hd` fires `S` only and stops when `K` is at the head.  `PassiveNoGo.FR tK t v` (the run relation of R1–R3) is the
closure of: (hd) a head run `Hd n t u`; (fire) `on h l ↦ on H l` for ANY head part `h`, ANY entry list `l` (the empty
one included: then the whole term is replaced) and any clean `H`.  So a firing in `FR` is NOT restricted to a `K` at
the head: it may replace any head part, tainted or not, by any clean term.  R1–R3 hold for this larger relation; the
firings of the model (a head `K` replaced by the program's text) are the case `h = K`.  The right-order descent
(R4 b) uses the narrower `FW w` below.

PROVED.
* R1, ARGUMENT BIRTH FOR ATOMS (`arg_birth`, `no_K_arg`, `no_slot`, `slot_regress`).  If `K` is an argument nowhere in
  `t` (`¬ AOcc K t`), it is an argument nowhere in any `v` with `FR tK t v`: no subterm `f ⬝ K`, no slot thunk
  `c ⬝ K ⬝ y`, no `S S K y`.  (A step makes one new argument, `b ⬝ c`, never an atom; a firing replaces a head part,
  which is no argument, by a `K`-free term.)  No hypothesis on the start other than `¬ AOcc K`.
  Instance (the callback of D1): `callback`: `S S K y X w` reaches `y X (K y X) w` in 2 steps; `callback_no_arg`: in
  that term `K` is no argument when it is no argument inside `y`, `X`, `w` and none of the three is `K` itself;
  `after_callback`: so nothing reached from there has a subterm `c ⬝ K`.
* R2, `never_meets` ACROSS FIRINGS (`fr_nm`, `never_meets_fr`, `never_KK_fr`, `no_bare_entry`, `no_self_release`).
  From a `NoMeet` start, along `FR tK`: no subterm `f ⬝ K` with `K` in `f`; no `K ⬝ K`; no entry of a `K`-containing
  head part is a bare `K` (with head part `K`: at every firing no entry of the fired copy is `K` itself); the holder
  `S (S K Q K) R` of `PassiveNoGo.self_release` (with `B := K`) never occurs.  `left_nomeet`, `right_nomeet`: the
  starts `B K σ r`, `B σ K r` are `NoMeet`.
* R3, THE CLASS LAW (`class_law`, `class_left`, `entries_law`, `no_slot_shape`; right order `class_right`,
  `entries_right`).  Left order: from any start with `Inv tK (Cl tK σ)`, in particular (`left_start`) from `B K σ r`
  with `B`, `σ` clean and every entry of `r` either `K`-containing or headed by `σ` (and itself with `Inv`): along
  `FR tK` no node `f ⬝ g` with `K` in `f` and `g` clean and not headed by `σ`.  `σ ≠ S` is NOT a hypothesis of the
  class form (it is needed in `left_with_firing` only to know that `S (T3 σ)` is not headed by `σ`).
  (i) `entries_law`: every entry of a `K`-containing head part (a fired copy: head part `K`) contains `K` or is headed
  by `σ`.  (ii) `no_slot_shape`: `(S S K) ⬝ y` with `y` clean, not headed by `σ`, never occurs.  (iii) right order
  (`right_start`: `B σ K r`, entries of `r` `K`-containing and `Good`; or any `Good` start): every argument of a
  `K`-containing part contains `K`, no exception; every entry of a fired copy contains `K`.
* R4 (b), packages and clean births.  `package_law` (left order; start `NoMeet` AND `Inv tK (Cl tK σ)`): when a package `h y K` is at the
  head on further entries `l`, no entry of `l` is a bare `K` and each contains `K` or is headed by `σ` (nothing is
  assumed about `h`, `y`).  `clean_birth` (left order): at a step `S a b c r` of the run whose new argument `b c` is
  clean, either the whole redex `S a b c` is clean, or `b` and `c` are both headed by `σ`.
* R4 (b), right order: DESCENT AND NO REBIRTH OF THE TEXT ACROSS FIRINGS (`FW`, `descent`, `text_never_arg`,
  `program_never_arg`, `class_nonempty`).  Taint "contains `K` or `I`" (`Taint.tb`: clean = pure S), `w` pure S.
  `FW w`: head runs, and firings `on K l ↦ on H l` of a HEAD `K` by any SUBTERM `H` of `w` (`fw_fr`: these are `FR tK`
  runs).  Start `t0`: `Good`; every pure subterm of `t0` is a subterm of `w`; `w` is no argument of `t0`.  Then for
  every `v` with `FW w t0 v`: every pure subterm of `v` is a subterm of a weak reduct of a subterm of `w`
  (`NoQuine.Der`), and `w` is no argument of `v`.  If moreover `¬ AOcc K t0`: no subterm `f ⬝ K` and no subterm
  `f ⬝ w` in `v`: the program is an argument neither as a stored copy nor as its text.  `class_nonempty`: the start
  `w ⬝ (K ⬝ I)` satisfies all hypotheses.  This is `NoQuine.never_arg` carried across firings (the new point: a fired
  `K` stands, by `Good`, on a tainted first entry, so the fired-in text makes no new pure node).

WHAT IS FALSE (pinned).
* "The number of stored copies standing as arguments goes down / is not kept up" (the slogan `j ↦ j − 1` of §326):
  FALSE.  `dup`: `S a b K → a K (b K)`; `dup_count`: the number of argument positions holding a bare `K` goes UP by
  one (`a`, `b` not `K`).  A clean program multiplies stored copies while one stands bare at place 3.
* "A clean closed term that is no argument at the start and no subterm of a fired-in text is never an argument":
  FALSE.  `rebirth_false`: `S S` is no argument of `S S S S`; one step gives `S S (S S)`.  (What holds is descent, and
  no rebirth of the WHOLE text `w`, in the right order.)
* The `NoQuine.Der` descent in the LEFT order with a `σ`-headed entry behind: FALSE.  `left_descent_fails`:
  `S K σ σ → K σ (σ σ)`: the clean argument `σ σ` is made under a `K`-containing receiver; it is in no weak reduct of a
  clean subterm of the start (by hand, for weak-normal `σ`; take a PURE normal `σ`, e.g. `S S`, not `σ = I`: see AFTER
  REVIEW below).  This is the second alternative of `clean_birth`.

THE CLASS.  R1: any start with `¬ AOcc K`.  R2: any `NoMeet` start.  R3 left: any start with `Inv tK (Cl tK σ)`;
R3 right: any `Good tK` start.  Runs: `FR tK` (head runs and replacement of any head part by any clean term).
R4 descent: `Good` for `tb`, pure subterms of the start inside `w`, firings of a head `K` by subterms of `w`.
All conclusions are about terms (subterms of terms of the run), not about origins of leaf occurrences; "headed by `σ`"
is syntactic (`g = σ x₁ … x_m`), not "descends from the original counter".

ESCAPES (not excluded by anything here).
* Wrapped copies: `b ⬝ K` keeps `K` an argument, and the clean wrapper `b` releases it bare when it runs
  (`S u v K → u K (v K)`, `dup`).  R1 says nothing while some `K` is an argument.
* Packages `h y K` (a clean packer on the tower and a stored copy): allowed; `package_law` only restricts what stands
  behind them.
* A lazy counter headed by `σ` (left order): the exception of R3; and with `σ = S`, or `σ` a short prefix, "headed by
  `σ`" covers many clean terms (every pure term `S x₁ … x_m` when `σ = S`): R3 left then says little.
* The rebase direction (the counter as function part, a clean function on a `K`-containing argument): allowed in both
  orders.
* Non-uniform runs: the fired-in text assembled from released fragments.  `FR` allows any clean text (R1–R3 hold
  then); the descent `text_never_arg` holds only for firings by subterms of one fixed `w`, in the right order.
* Further clean entries behind (not headed by `σ`): outside `left_start` (`PassiveNoGo.clean_entry_behind`).
* Left order, descent from exactly `B K σ` (no further entries): neither proved nor refuted here.  [SUPERSEDED: see
  AFTER REVIEW below: the `NoQuine.Der` descent for all pure subterms is FALSE already there (`left_descent_bare`);
  open is only its restriction to clean arguments of `K`-containing parts.]

WHAT THIS IS NOT.  Not "the copy regress" as a general law: its general form is false (`dup`, `dup_count`).  Not a
statement about pure-S stored copies: `K` is an atom, and only the copies that have never reached the head are marked.
`package_law` and `clean_birth` do not say that a packer never obtains a constant it does not hold: they bound the
entries behind a package and the shape of clean births, nothing more; the "hand-off descent" of §327 (R4) is NOT
proved.  `program_never_arg` is about the right order (`Good`: in every spine the clean items form a prefix) and
uniform firings; it says nothing in the left order, and it does not cover real loop states (see AFTER REVIEW below).
Nothing about machines or universality.
AFTER REVIEW (§331; this block corrects the prose above where they differ).  `FR` is LIBERAL: a firing may replace any
head part (even the whole term, or a prefix carrying arguments) by any clean term; the intended runs are a
subrelation, so the no-go statements are only stronger; no positive statement follows from `FR`.  WRONG ABOVE: "left-
order descent from exactly `B K σ`: neither proved nor refuted": the `NoQuine.Der` descent for ALL pure subterms is
FALSE already there: `S S K σ → S σ (K σ)` (σ weak-normal, ≠ S; added below as `left_descent_bare`); what stays open is
only the restriction to clean ARGUMENTS OF K-CONTAINING PARTS from exactly `B K σ`.  `left_descent_fails`: Lean proves
the step only; "σ σ is in no weak reduct of a clean subterm of the start" is by hand, for weak-normal σ (use a PURE
normal σ, e.g. `S S`; σ = I is a bad example: `I I` is tainted).  `package_law` needs the start `NoMeet` AND
`Inv tK (Cl tK σ)`.  `program_never_arg` / `descent` DO NOT COVER REAL LOOP STATES: their hypotheses exclude the text
or a stored copy applied to any pure argument at the start (`w σ` with σ pure; `K ⬝ y` with y a pure tower): in
particular not the stalled design's state after its callback.  "Headed by σ" (`Pre σ g`) means: σ is a spine prefix of
`g` as trees; for σ = `S T` exactly the terms `S T x₁ … x_m`; a new unit `S T'` (T' ≠ T), a tower `T3 (S y)` and the
incremented `S (T3 σ)` are NOT σ-headed; `S T (anything)` is.  `rebirth_false` is a closed term (not symbolic).
No count of bare copies in argument positions is monotone (`dup_count`); what holds is that zero stays zero (R1).
-/

namespace CopyRegress
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)
open Adjacency (AOcc)
open FreeRound (hasK hasK_app NoMeet)
open Taint (Good tb tb_app)
open PassiveNoGo (Inv Cl Pre FR tK tK_app not_tK)

/-! ## Bridges: `Occ`, the two `Has`, `hasK`, arguments -/

theorem thas_refl : ∀ p : Term, Taint.Has p p
  | S => rfl
  | K => rfl
  | I => rfl
  | _ ⬝ _ => .inl rfl

theorem thas_of_occ {p t : Term} (h : Occ p t) : Taint.Has p t := by
  induction h with
  | refl => exact thas_refl p
  | left x _ ih => exact .inr (.inl ih)
  | right f _ ih => exact .inr (.inr ih)

theorem fhas_refl : ∀ p : Term, FreeRound.Has p p
  | S => rfl
  | K => rfl
  | I => rfl
  | _ ⬝ _ => .inl rfl

theorem fhas_of_occ {p t : Term} (h : Occ p t) : FreeRound.Has p t := by
  induction h with
  | refl => exact fhas_refl p
  | left x _ ih => exact .inr (.inl ih)
  | right f _ ih => exact .inr (.inr ih)

theorem hasK_occ {p t : Term} (h : Occ p t) (hp : hasK p = true) : hasK t = true := by
  induction h with
  | refl => exact hp
  | left x _ ih => exact (hasK_app _ _).2 (.inl ih)
  | right f _ ih => exact (hasK_app _ _).2 (.inr ih)

theorem hasK_on : ∀ (l : List Term) (h : Term), hasK h = true → hasK (on h l) = true
  | [], _, g => g
  | x :: l, h, g => hasK_on l (h ⬝ x) ((hasK_app h x).2 (.inl g))

theorem clean_of_not {t : Term} (h : ¬ tK t) : hasK t = false := FreeRound.not_true_false h

theorem hasK_of_tb : ∀ {t : Term}, tb t = false → hasK t = false
  | S, _ => rfl
  | K, h => by cases h
  | I, _ => rfl
  | a ⬝ b, h => by
    have h' := (NoQuine.tb_or a b).1 h
    show (hasK a || hasK b) = false
    rw [hasK_of_tb h'.1, hasK_of_tb h'.2]; rfl

/-- An argument of `a ⬝ b` is `b`, or an argument inside `a`, or inside `b`. -/
theorem aocc_app {w a b : Term} (h : AOcc w (a ⬝ b)) : w = b ∨ AOcc w a ∨ AOcc w b := by
  obtain ⟨f, hf⟩ := h
  rcases WriteCompare.Occ.app_inv hf with e | h | h
  · injection e with _ e2; exact .inl e2
  · exact .inr (.inl ⟨f, h⟩)
  · exact .inr (.inr ⟨f, h⟩)

theorem aocc_S {w : Term} : ¬ AOcc w S := fun ⟨_, hf⟩ => by cases hf
theorem aocc_K {w : Term} : ¬ AOcc w K := fun ⟨_, hf⟩ => by cases hf
theorem aocc_I {w : Term} : ¬ AOcc w I := fun ⟨_, hf⟩ => by cases hf

/-- An argument of `on Q l` is an argument inside `Q`, an entry, or an argument inside an entry. -/
theorem aocc_on {w : Term} (Q : Term) (l : List Term) (h : AOcc w (on Q l)) :
    AOcc w Q ∨ w ∈ l ∨ ∃ z ∈ l, AOcc w z := by
  obtain ⟨f, hf⟩ := h
  rcases Adjacency.occ_on Q l hf with h | ⟨z, hz, h⟩ | ⟨l₁, z, l₂, e, hp⟩
  · exact .inl ⟨f, h⟩
  · exact .inr (.inr ⟨z, hz, f, h⟩)
  · injection hp with _ e2
    subst e2
    exact .inr (.inl (by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..)))

/-- The spine node in front of an entry. -/
theorem occ_entry (Q z : Term) (l₁ l₂ : List Term) : Occ (on Q l₁ ⬝ z) (on Q (l₁ ++ z :: l₂)) := by
  have h := Adjacency.occ_prefix Q (l₁ ++ [z]) l₂
  rw [List.append_assoc, show on Q (l₁ ++ [z]) = on Q l₁ ⬝ z from List.foldl_append] at h
  exact h

/-- `Pre σ g` is decidable (no choice). -/
theorem pre_dec (σ : Term) : ∀ g : Term, Pre σ g ∨ ¬ Pre σ g
  | S => if h : S = σ then .inl (h ▸ .refl) else
      .inr (fun p => by rcases PassiveNoGo.pre_inv p with e | ⟨_, _, e, -⟩; exact h e; cases e)
  | K => if h : K = σ then .inl (h ▸ .refl) else
      .inr (fun p => by rcases PassiveNoGo.pre_inv p with e | ⟨_, _, e, -⟩; exact h e; cases e)
  | I => if h : I = σ then .inl (h ▸ .refl) else
      .inr (fun p => by rcases PassiveNoGo.pre_inv p with e | ⟨_, _, e, -⟩; exact h e; cases e)
  | a ⬝ b =>
    if h : a ⬝ b = σ then .inl (h ▸ .refl) else
      match pre_dec σ a with
      | .inl p => .inl (.app b p)
      | .inr np => .inr (fun p => by
          rcases PassiveNoGo.pre_inv p with e | ⟨g', x, e, p'⟩
          · exact h e
          · injection e with e1 _; subst e1; exact np p')

/-! ## R1.  Argument birth for atoms, across firings -/

/-- One head run: an atom that is no argument stays no argument (a new argument is `b ⬝ c`). -/
theorem hd_arg {n : Nat} {t u : Term} (h : Hd n t u) : ¬ AOcc K t → ¬ AOcc K u := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih =>
    refine fun g => ih (fun hA => ?_)
    obtain ⟨a, b, c, r, -, hc⟩ := Adjacency.aocc_step h2 h1 hA
    rcases hc with hc | hc
    · exact g hc
    · cases hc

/-- A firing (the head part `h` replaced by a `K`-free `H`) makes no argument `K`. -/
theorem fire_arg (l : List Term) (h H : Term) (hH : hasK H = false) (g : ¬ AOcc K (on h l)) :
    ¬ AOcc K (on H l) := by
  intro hA
  rcases aocc_on H l hA with ⟨f, hf⟩ | hm | ⟨z, hz, hz2⟩
  · have := hasK_occ hf ((hasK_app f K).2 (.inr rfl))
    rw [hH] at this; cases this
  · exact g (Adjacency.aocc_mem h hm)
  · exact g (Adjacency.aocc_of_occ hz2 (Adjacency.occ_mem h hz))

/-- **R1, ARGUMENT BIRTH FOR ATOMS, ACROSS FIRINGS.**  If `K` is an argument nowhere in `t`, it is an argument nowhere
in any term reached from `t` by head runs and firings. -/
theorem arg_birth {t v : Term} (h : FR tK t v) : ¬ AOcc K t → ¬ AOcc K v := by
  induction h with
  | refl _ => exact id
  | hd h _ ih => exact fun g => ih (hd_arg h g)
  | fire l hH _ ih => exact fun g => ih (fire_arg l _ _ (clean_of_not hH) g)

/-- R1, node form: no term of the run has a subterm `f ⬝ K`. -/
theorem no_K_arg {t v : Term} (h : FR tK t v) (h0 : ¬ AOcc K t) (f : Term) : ¬ Occ (f ⬝ K) v :=
  fun hh => arg_birth h h0 ⟨f, hh⟩

/-- R1 for the slot of the stalled design: no term of the run has a subterm `S S K y`. -/
theorem no_slot {t v : Term} (h : FR tK t v) (h0 : ¬ AOcc K t) (y : Term) : ¬ Occ (S ⬝ S ⬝ K ⬝ y) v :=
  fun hh => no_K_arg h h0 (S ⬝ S) ((WriteCompare.Occ.left y .refl).trans hh)

/-- THE CALLBACK OF THE STALLED DESIGN (§326, D1): the slot `S S K y` called on `X`, `w`: after 2 steps the stored copy
`K` is the head of the thunk `K y X`: it stands in function position. -/
theorem callback (y X w : Term) : Hd 2 (S ⬝ S ⬝ K ⬝ y ⬝ X ⬝ w) (y ⬝ X ⬝ (K ⬝ y ⬝ X) ⬝ w) := .of_runH rfl

/-- After the callback `K` is no argument (when it is no argument inside `y`, `X`, `w`, and none of them is `K`). -/
theorem callback_no_arg {y X w : Term} (hy : ¬ AOcc K y) (hX : ¬ AOcc K X) (hw : ¬ AOcc K w)
    (ey : y ≠ K) (eX : X ≠ K) (ew : w ≠ K) : ¬ AOcc K (y ⬝ X ⬝ (K ⬝ y ⬝ X) ⬝ w) := by
  intro h
  rcases aocc_app h with e | h | h
  · exact ew e.symm
  · rcases aocc_app h with e | h | h
    · cases e
    · rcases aocc_app h with e | h | h
      · exact eX e.symm
      · exact hy h
      · exact hX h
    · rcases aocc_app h with e | h | h
      · exact eX e.symm
      · rcases aocc_app h with e | h | h
        · exact ey e.symm
        · exact aocc_K h
        · exact hy h
      · exact hX h
  · exact hw h

/-- **R4(c), THE REGRESS FOR THE SLOT SHAPE OF THE STALLED DESIGN.**  Once the stored copies stand only in function
position (`¬ AOcc K`), no later term (firings included) has a subterm `c ⬝ K`, a slot thunk `c ⬝ K ⬝ y`, or a slot
`S S K y`. -/
theorem slot_regress {t v : Term} (h : FR tK t v) (h0 : ¬ AOcc K t) :
    (∀ c, ¬ Occ (c ⬝ K) v) ∧ (∀ c y, ¬ Occ (c ⬝ K ⬝ y) v) ∧ ∀ y, ¬ Occ (S ⬝ S ⬝ K ⬝ y) v :=
  ⟨no_K_arg h h0, fun c y hh => no_K_arg h h0 c ((WriteCompare.Occ.left y .refl).trans hh), no_slot h h0⟩

/-- The same from the state after the callback. -/
theorem after_callback {y X w v : Term} (hy : ¬ AOcc K y) (hX : ¬ AOcc K X) (hw : ¬ AOcc K w)
    (ey : y ≠ K) (eX : X ≠ K) (ew : w ≠ K) (h : FR tK (y ⬝ X ⬝ (K ⬝ y ⬝ X) ⬝ w) v) :
    (∀ c, ¬ Occ (c ⬝ K) v) ∧ (∀ c y', ¬ Occ (c ⬝ K ⬝ y') v) ∧ ∀ y', ¬ Occ (S ⬝ S ⬝ K ⬝ y') v :=
  slot_regress h (callback_no_arg hy hX hw ey eX ew)

/-! ## R2.  `never_meets` across firings -/

/-- A firing keeps `NoMeet`. -/
theorem fire_nm (l : List Term) (h H : Term) (g : NoMeet (on h l)) (hH : hasK H = false) : NoMeet (on H l) :=
  FreeRound.nm_swap l h H g (FreeRound.nm_clean hH) (fun t => by rw [hH] at t; cases t)

theorem fr_nm {t v : Term} (h : FR tK t v) : NoMeet t → NoMeet v := by
  induction h with
  | refl _ => exact id
  | hd h _ ih => exact fun g => ih (FreeRound.nm_hd h g)
  | fire l hH _ ih => exact fun g => ih (fire_nm l _ _ g (clean_of_not hH))

/-- **R2, `never_meets` ACROSS FIRINGS.**  From a `NoMeet` start, no term reached by head runs and firings has a
subterm `f ⬝ K` with `K` in `f`. -/
theorem never_meets_fr {t v f : Term} (h : FR tK t v) (gt : NoMeet t) (hf : hasK f = true) : ¬ Occ (f ⬝ K) v :=
  fun hh => by
    have := (FreeRound.nm_sub (fr_nm h gt) (fhas_of_occ hh)).2.2 rfl
    rw [hf] at this; cases this

/-- No `K ⬝ K`. -/
theorem never_KK_fr {t v : Term} (h : FR tK t v) (gt : NoMeet t) : ¬ Occ (K ⬝ K) v := never_meets_fr h gt rfl

/-- No entry of a `K`-containing head part is a bare `K`: in particular (`p = K`) AT EVERY FIRING NO ENTRY OF THE FIRED
COPY IS `K` ITSELF. -/
theorem no_bare_entry {t p : Term} {l : List Term} (h : FR tK t (on p l)) (gt : NoMeet t) (hp : hasK p = true) :
    K ∉ l := by
  intro hm
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  exact never_meets_fr h gt (hasK_on l₁ p hp) (occ_entry p K l₁ l₂)

/-- The holder of `PassiveNoGo.self_release` with `B := K` (`S (S K Q K) R`: two stored copies, one applied to by a
part holding the other) never occurs. -/
theorem no_self_release {t v : Term} (h : FR tK t v) (gt : NoMeet t) (Q R : Term) :
    ¬ Occ (S ⬝ (S ⬝ K ⬝ Q ⬝ K) ⬝ R) v :=
  fun hh => never_meets_fr h gt (f := S ⬝ K ⬝ Q) rfl ((WriteCompare.Occ.left R (.right S .refl)).trans hh)

/-- The left start `B K σ r` is `NoMeet` (`B` `K`-free; `σ` and the entries of `r` `NoMeet` and not `K`). -/
theorem left_nomeet {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : NoMeet σ ∧ σ ≠ K)
    (hr : ∀ x ∈ r, NoMeet x ∧ x ≠ K) : NoMeet (on B (K :: σ :: r)) := by
  refine FreeRound.nm_on (σ :: r) (B ⬝ K) ⟨FreeRound.nm_clean hB, trivial, fun _ => hB⟩ ?_
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact hσ
  · exact hr x hx

/-- The right start `B σ K r` is `NoMeet` (`B`, `σ` `K`-free; the entries of `r` `NoMeet` and not `K`). -/
theorem right_nomeet {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : hasK σ = false)
    (hr : ∀ x ∈ r, NoMeet x ∧ x ≠ K) : NoMeet (on B (σ :: K :: r)) := by
  have hBσ : hasK (B ⬝ σ) = false := by show (hasK B || hasK σ) = false; rw [hB, hσ]; rfl
  exact FreeRound.nm_on r (B ⬝ σ ⬝ K) ⟨FreeRound.nm_clean hBσ, trivial, fun _ => hBσ⟩ hr

/-! ## R3.  The class form of `left_with_firing` -/

/-- **R3, THE CLASS LAW (left order, any start with `Inv`).**  Along head runs and firings, no node `f ⬝ g` with `K` in
`f` and `g` `K`-free and not headed by `σ`. -/
theorem class_law {σ t v f g : Term} (h : FR tK t v) (it : Inv tK (Cl tK σ) t) (hf : hasK f = true)
    (hg : hasK g = false) (hp : ¬ Pre σ g) : ¬ Occ (f ⬝ g) v :=
  fun hh =>
    (PassiveNoGo.inv_sub (PassiveNoGo.fr_inv tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) h it)
      (thas_of_occ hh)).2.2 ⟨not_tK hg, hp⟩ hf

/-- The starts: a `K`-free head part on entries each of which contains `K` or is headed by `σ` (and has `Inv`). -/
theorem start_inv {B σ : Term} {l : List Term} (hB : hasK B = false)
    (hl : ∀ x ∈ l, Inv tK (Cl tK σ) x ∧ (hasK x = true ∨ Pre σ x)) : Inv tK (Cl tK σ) (on B l) := by
  refine PassiveNoGo.inv_on l B (PassiveNoGo.inv_clean tK_app (not_tK hB)) ?_
  intro x hx
  refine ⟨(hl x hx).1, fun c => ?_⟩
  rcases (hl x hx).2 with t | p
  · exact c.1 t
  · exact c.2 p

/-- The left start `B K σ r`: `B`, `σ` `K`-free; every entry of `r` contains `K` or is headed by `σ`, and has `Inv`.
(`σ ≠ S` is not needed here.) -/
theorem left_start {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : hasK σ = false)
    (hr : ∀ x ∈ r, Inv tK (Cl tK σ) x ∧ (hasK x = true ∨ Pre σ x)) : Inv tK (Cl tK σ) (on B (K :: σ :: r)) := by
  refine start_inv hB ?_
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact ⟨trivial, .inl rfl⟩
  · rcases List.mem_cons.1 hx with e | hx
    · subst e; exact ⟨PassiveNoGo.inv_clean tK_app (not_tK hσ), .inr .refl⟩
    · exact hr x hx

/-- **R3 from `B K σ r`.** -/
theorem class_left {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : hasK σ = false)
    (hr : ∀ x ∈ r, Inv tK (Cl tK σ) x ∧ (hasK x = true ∨ Pre σ x)) {v f g : Term}
    (h : FR tK (on B (K :: σ :: r)) v) (hf : hasK f = true) (hg : hasK g = false) (hp : ¬ Pre σ g) :
    ¬ Occ (f ⬝ g) v :=
  class_law h (left_start hB hσ hr) hf hg hp

/-- **R3 (i).**  Every entry of a `K`-containing head part contains `K` or is headed by `σ`: with `p = K`, AT EVERY
FIRING EVERY ENTRY OF THE FIRED COPY CONTAINS `K` OR IS HEADED BY `σ`. -/
theorem entries_law {σ t p : Term} {l : List Term} (h : FR tK t (on p l)) (it : Inv tK (Cl tK σ) t)
    (hp : hasK p = true) : ∀ x ∈ l, hasK x = true ∨ Pre σ x := by
  intro x hx
  cases hk : hasK x with
  | true => exact .inl rfl
  | false =>
    rcases pre_dec σ x with p' | np
    · exact .inr p'
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      exact absurd (occ_entry p x l₁ l₂) (class_law h it (hasK_on l₁ p hp) hk np)

/-- **R3 (ii).**  The slot shape `(S S K) ⬝ y` with `y` `K`-free and not headed by `σ` never occurs. -/
theorem no_slot_shape {σ t v y : Term} (h : FR tK t v) (it : Inv tK (Cl tK σ) t) (hy : hasK y = false)
    (hp : ¬ Pre σ y) : ¬ Occ (S ⬝ S ⬝ K ⬝ y) v :=
  class_law h it (f := S ⬝ S ⬝ K) rfl hy hp

/-- Firings keep `Good`. -/
theorem fr_good {t v : Term} (h : FR tK t v) : Good tK t → Good tK v := by
  induction h with
  | refl _ => exact id
  | hd h _ ih => exact fun g => ih (Taint.good_hd tK_app h g)
  | fire l hH _ ih =>
    exact fun g => ih (Taint.good_swap tK_app l _ _ g (PassiveNoGo.good_of_clean tK_app hH) (fun t => absurd t hH))

/-- **R3 (iii), THE RIGHT-ORDER TWIN (any `Good` start).**  Along head runs and firings, every argument of a
`K`-containing part contains `K`: no exception. -/
theorem class_right {t v f g : Term} (h : FR tK t v) (gt : Good tK t) (hh : Occ (f ⬝ g) v) (hf : hasK f = true) :
    hasK g = true :=
  (Taint.good_sub (fr_good h gt) (thas_of_occ hh)).2.2 hf

/-- The right start `B σ K r`: `B`, `σ` `K`-free; every entry of `r` contains `K` and is `Good`. -/
theorem right_start {B σ : Term} {r : List Term} (hB : hasK B = false) (hσ : hasK σ = false)
    (hr : ∀ x ∈ r, Good tK x ∧ hasK x = true) : Good tK (on B (σ :: K :: r)) := by
  refine Taint.good_on (K :: r) (B ⬝ σ)
    ⟨PassiveNoGo.good_of_clean tK_app (not_tK hB), PassiveNoGo.good_of_clean tK_app (not_tK hσ),
      fun t => absurd t (not_tK hB)⟩ ?_
  intro x hx
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact ⟨trivial, rfl⟩
  · exact hr x hx

/-- Right order: every entry of a `K`-containing head part (a fired copy: `p = K`) contains `K`. -/
theorem entries_right {t p : Term} {l : List Term} (h : FR tK t (on p l)) (gt : Good tK t) (hp : hasK p = true) :
    ∀ x ∈ l, hasK x = true := by
  intro x hx
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  exact class_right h gt (occ_entry p x l₁ l₂) (hasK_on l₁ p hp)

/-! ## R4 (a).  What is false: the number of stored copies standing as arguments can grow -/

/-- A step whose third entry is a bare `K` duplicates it: `K` is an argument of `a` and of `b`. -/
theorem dup (a b : Term) : Hd 1 (S ⬝ a ⬝ b ⬝ K) (a ⬝ K ⬝ (b ⬝ K)) := .of_runH rfl

def isK : Term → Nat
  | K => 1
  | _ => 0

/-- The number of argument positions holding a bare `K`. -/
def nArg : Term → Nat
  | f ⬝ x => nArg f + nArg x + isK x
  | _ => 0

/-- The count goes up by one at `dup` (`a`, `b` not `K` themselves). -/
theorem dup_count (a b : Term) (ha : isK a = 0) (hb : isK b = 0) :
    nArg (a ⬝ K ⬝ (b ⬝ K)) = nArg (S ⬝ a ⬝ b ⬝ K) + 1 := by
  show (nArg a + nArg K + isK K) + (nArg b + nArg K + isK K) + isK (b ⬝ K) = (((nArg S + nArg a + isK a) + nArg b + isK b) + nArg K + isK K) + 1
  rw [ha, hb]
  show nArg a + 0 + 1 + (nArg b + 0 + 1) + 0 = 0 + nArg a + 0 + nArg b + 0 + 0 + 1 + 1
  omega

/-! ## R4 (b).  Packages; clean births -/

/-- **THE PACKAGE LAW (left order).**  A package `h y K` at the head of a term of the run, on further entries `l`: no
entry of `l` is a bare `K`, and each contains `K` or is headed by `σ`.  (Nothing is assumed about `h`, `y`.) -/
theorem package_law {σ t h y : Term} {l : List Term} (hr : FR tK t (on h (y :: K :: l))) (gt : NoMeet t)
    (it : Inv tK (Cl tK σ) t) : K ∉ l ∧ ∀ z ∈ l, hasK z = true ∨ Pre σ z :=
  have hp : hasK (h ⬝ y ⬝ K) = true := (hasK_app _ _).2 (.inr rfl)
  ⟨no_bare_entry (p := h ⬝ y ⬝ K) hr gt hp, entries_law (p := h ⬝ y ⬝ K) hr it hp⟩

/-- **THE CLEAN-BIRTH LAW (left order).**  At a step `S a b c r` of the run whose new argument `b c` is `K`-free: the
whole redex `S a b c` is `K`-free, or `b` and `c` are both headed by `σ` (and then so is `b c`). -/
theorem clean_birth {σ t a b c : Term} {r : List Term} (h : FR tK t (on S (a :: b :: c :: r)))
    (it : Inv tK (Cl tK σ) t) (hbc : hasK (b ⬝ c) = false) :
    hasK (S ⬝ a ⬝ b ⬝ c) = false ∨ (Pre σ b ∧ Pre σ c) := by
  have hb : hasK b = false := FreeRound.not_true_false (fun t => by
    rw [(hasK_app b c).2 (.inl t)] at hbc; cases hbc)
  have hc : hasK c = false := FreeRound.not_true_false (fun t => by
    rw [(hasK_app b c).2 (.inr t)] at hbc; cases hbc)
  have iv := PassiveNoGo.fr_inv tK_app (PassiveNoGo.cl_left tK_app σ) (fun _ c => c.1) h it
  obtain ⟨⟨-, -, i2⟩, -, i3⟩ := PassiveNoGo.inv_head r (S ⬝ a ⬝ b ⬝ c) iv
  cases ha : hasK a with
  | false =>
    refine .inl ?_
    show (((hasK S || hasK a) || hasK b) || hasK c) = false
    rw [ha, hb, hc]; rfl
  | true =>
    have tSa : tK (S ⬝ a) := (hasK_app S a).2 (.inr ha)
    have tSab : tK (S ⬝ a ⬝ b) := (hasK_app _ b).2 (.inl tSa)
    refine .inr ⟨?_, ?_⟩
    · rcases pre_dec σ b with p | np
      · exact p
      · exact absurd tSa (i2 ⟨not_tK hb, np⟩)
    · rcases pre_dec σ c with p | np
      · exact p
      · exact absurd tSab (i3 ⟨not_tK hc, np⟩)

/-- The second alternative is real: from the start `S K σ σ` (`B = S`, one further entry `σ`) one step makes the
`K`-free argument `σ σ` under the `K`-containing receiver: it is NOT in a weak reduct of a `K`-free subterm of the
start.  So the descent statement of `NoQuine.Der` fails in the left order with a `σ`-headed entry behind. -/
theorem left_descent_fails (σ : Term) : Hd 1 (S ⬝ K ⬝ σ ⬝ σ) (K ⬝ σ ⬝ (σ ⬝ σ)) := .of_runH rfl

/-- NO-REBIRTH FOR ARBITRARY CLEAN CONSTANTS IS FALSE: `S S` is no argument of `S S S S`, nothing is fired, and one step
makes it an argument. -/
theorem rebirth_false :
    ¬ AOcc (S ⬝ S) (S ⬝ S ⬝ S ⬝ S) ∧ Hd 1 (S ⬝ S ⬝ S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) ∧ AOcc (S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) := by
  refine ⟨fun h => ?_, .of_runH rfl, ⟨S ⬝ S, .refl⟩⟩
  rcases aocc_app h with e | h | h
  · cases e
  · rcases aocc_app h with e | h | h
    · cases e
    · rcases aocc_app h with e | h | h
      · cases e
      · exact aocc_S h
      · exact aocc_S h
    · exact aocc_S h
  · exact aocc_S h

/-! ## R4 (b), right order: descent and no rebirth of the text, across firings -/

/-- Head runs, and firings of a head `K` by a subterm of the text `w`. -/
inductive FW (w : Term) : Term → Term → Prop
  | refl (t : Term) : FW w t t
  | hd {n : Nat} {t u v : Term} : Hd n t u → FW w u v → FW w t v
  | fire {v : Term} (l : List Term) (H : Term) : Occ H w → FW w (on H l) v → FW w (on K l) v

/-- `FW` runs are `FR tK` runs: R1, R2, R3 apply to them. -/
theorem fw_fr {w t v : Term} (hw : PureS w) (h : FW w t v) : FR tK t v := by
  induction h with
  | refl _ => exact .refl _
  | hd h _ ih => exact .hd h ih
  | fire l H hH _ ih =>
    exact .fire (h := K) l (not_tK (hasK_of_tb (NoQuine.tb_occ hH (NoQuine.tb_of_pure hw)))) ih

/-- `NoQuine.never_arg` with the start hypothesis in `Der` form. -/
theorem hd_never_arg {w t0 : Term} (hw : PureS w) (g0 : Good (fun t => tb t = true) t0)
    (D0 : ∀ T, Occ T t0 → tb T = false → NoQuine.Der w T) (hn : ¬ AOcc w t0)
    {n : Nat} {v : Term} (h : Hd n t0 v) : ¬ AOcc w v := by
  intro hv
  obtain ⟨j, a, b, c, r, -, hx, hwe, -⟩ := Adjacency.born h hv hn
  obtain ⟨g, D⟩ := NoQuine.run hx g0 D0
  have hbc : tb (b ⬝ c) = false := hwe ▸ NoQuine.tb_of_pure hw
  have hc : tb c = false := ((NoQuine.tb_or _ _).1 hbc).2
  have hQo : Occ (S ⬝ a ⬝ b ⬝ c) (on S (a :: b :: c :: r)) := Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  obtain ⟨s, v, h1, h2, h3⟩ := D _ hQo (NoQuine.redex_clean g hc)
  obtain ⟨v', h4, h5⟩ := NoQuine.lift (WStep.S a b c) h3
  obtain ⟨t', h6, h7⟩ := NoQuine.plus h2 h4
  have hsw : HeadRec.Sub s (b ⬝ c) := hwe ▸ NoQuine.occ_sub h1
  have hsv : HeadRec.Sub s v' := HeadRec.Sub.trans hsw (HeadRec.Sub.trans (.right _ .refl) h5)
  exact HeadRec.no_ground_loop (NoQuine.pure_of_tb (NoQuine.tb_occ h1 (NoQuine.tb_of_pure hw))) h6 h7 hsv

/-- The invariant of `FW` runs: `Good`; every pure subterm is `Der`; `w` is no argument. -/
theorem fw_inv {w t v : Term} (hw : PureS w) (h : FW w t v) :
    (Good (fun t => tb t = true) t ∧ (∀ T, Occ T t → tb T = false → NoQuine.Der w T) ∧ ¬ AOcc w t) →
    (Good (fun t => tb t = true) v ∧ (∀ T, Occ T v → tb T = false → NoQuine.Der w T) ∧ ¬ AOcc w v) := by
  induction h with
  | refl _ => exact id
  | hd h _ ih =>
    rintro ⟨g, D, hn⟩
    obtain ⟨g', D'⟩ := NoQuine.run h g D
    exact ih ⟨g', D', hd_never_arg hw g D hn h⟩
  | fire l H hH _ ih =>
    rintro ⟨g, D, hn⟩
    have cH : tb H = false := NoQuine.tb_occ hH (NoQuine.tb_of_pure hw)
    refine ih ⟨Taint.good_swap tb_app l K H g (Taint.good_clean cH) (fun t => by rw [cH] at t; cases t), ?_, ?_⟩
    · intro T hT hc
      rcases Adjacency.occ_on H l hT with h | ⟨z, hz, h⟩ | ⟨l₁, z, l₂, e, hp⟩
      · exact ⟨T, T, h.trans hH, .refl _, .refl⟩
      · exact D T (h.trans (Adjacency.occ_mem K hz)) hc
      · exfalso
        cases l with
        | nil => cases l₁ <;> cases e
        | cons x l' =>
          have tx : tb x = true := (Taint.good_head l' (K ⬝ x) g).2.2 rfl
          have hx : x ∈ l₁ ++ [z] := by
            cases l₁ with
            | nil => injection e with e1 _; subst e1; exact List.mem_cons_self ..
            | cons y l₁' => injection e with e1 _; subst e1; exact List.mem_cons_self ..
          have ho : Occ x T := by
            rw [hp, (show on H (l₁ ++ [z]) = on H l₁ ⬝ z from List.foldl_append).symm]
            exact Adjacency.occ_mem H hx
          rw [NoQuine.tb_occ ho hc] at tx; cases tx
    · intro hA
      rcases aocc_on H l hA with ⟨f, hf⟩ | hm | ⟨z, hz, hz2⟩
      · exact NoQuine.not_occ_app (hf.trans hH)
      · exact hn (Adjacency.aocc_mem K hm)
      · exact hn (Adjacency.aocc_of_occ hz2 (Adjacency.occ_mem K hz))

/-- **DESCENT ACROSS FIRINGS (right order: `Good` for the taint "contains `K` or `I`").**  If every pure subterm of the
start is a subterm of `w`, then every pure subterm of every term of the run (head runs; firings of a head `K` by
subterms of `w`) is a subterm of a weak reduct of a subterm of `w`. -/
theorem descent {w t0 v : Term} (hw : PureS w) (h : FW w t0 v) (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hn : ¬ AOcc w t0) :
    ∀ T, Occ T v → tb T = false → NoQuine.Der w T :=
  (fw_inv hw h ⟨g0, fun T hT hc => ⟨T, T, h0 T hT hc, .refl _, .refl⟩, hn⟩).2.1

/-- **NO REBIRTH OF THE TEXT ACROSS FIRINGS (right order).**  Under the same hypotheses the text `w` is an argument of
no term of the run. -/
theorem text_never_arg {w t0 v : Term} (hw : PureS w) (h : FW w t0 v) (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hn : ¬ AOcc w t0) : ¬ AOcc w v :=
  (fw_inv hw h ⟨g0, fun T hT hc => ⟨T, T, h0 T hT hc, .refl _, .refl⟩, hn⟩).2.2

/-- **THE REGRESS, right order, uniform firings.**  If moreover no stored copy is an argument at the start, then in no
term of the run is the program an argument, neither as a stored copy `K` nor as the text `w`. -/
theorem program_never_arg {w t0 v : Term} (hw : PureS w) (h : FW w t0 v) (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hn : ¬ AOcc w t0) (hK : ¬ AOcc K t0) (f : Term) :
    ¬ Occ (f ⬝ K) v ∧ ¬ Occ (f ⬝ w) v :=
  ⟨no_K_arg (fw_fr hw h) hK f, fun hh => text_never_arg hw h g0 h0 hn ⟨f, hh⟩⟩

/-- The class of `program_never_arg` is not empty: the start `w ⬝ (K ⬝ I)` (the text on a thunk headed by a stored
copy) satisfies every hypothesis, for every pure `w`. -/
theorem class_nonempty {w : Term} (hw : PureS w) :
    Good (fun t => tb t = true) (w ⬝ (K ⬝ I)) ∧ (∀ T, Occ T (w ⬝ (K ⬝ I)) → tb T = false → Occ T w) ∧
    ¬ AOcc w (w ⬝ (K ⬝ I)) ∧ ¬ AOcc K (w ⬝ (K ⬝ I)) := by
  have cw : tb w = false := NoQuine.tb_of_pure hw
  refine ⟨⟨Taint.good_clean cw, ⟨trivial, trivial, fun _ => rfl⟩, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro T hT hc
    rcases WriteCompare.Occ.app_inv hT with e | h | h
    · subst e; cases ((NoQuine.tb_or _ _).1 hc).2
    · exact h
    · rcases WriteCompare.Occ.app_inv h with e | h | h
      · subst e; cases hc
      · cases h; cases hc
      · cases h; cases hc
  · intro h
    rcases aocc_app h with e | h | h
    · subst e; cases cw
    · obtain ⟨f, hf⟩ := h; exact NoQuine.not_occ_app hf
    · rcases aocc_app h with e | h | h
      · subst e; cases cw
      · exact aocc_K h
      · exact aocc_I h
  · intro h
    rcases aocc_app h with e | h | h
    · cases e
    · obtain ⟨f, hf⟩ := h
      have := NoQuine.tb_occ hf cw
      cases ((NoQuine.tb_or _ _).1 this).2
    · rcases aocc_app h with e | h | h
      · cases e
      · exact aocc_K h
      · exact aocc_I h

/-- The `Der` descent fails in the left order from exactly `B K σ` (review §331): one step; `S σ` is new. -/
theorem left_descent_bare (σ : Term) : Hd 1 (S ⬝ S ⬝ K ⬝ σ) (S ⬝ σ ⬝ (K ⬝ σ)) := .of_runH rfl

end CopyRegress
