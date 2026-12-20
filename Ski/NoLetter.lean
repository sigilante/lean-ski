import Ski.PureSBasics

/-!
# A handler puts nothing of its own on the result, without the rest in it, before it runs the rest (UNIV-P4-FEEDBACK §76, §81)

Pure S with variables (`PureSBasics.Open.VTerm`), reduction at any position (`VSteps`).  One variable `d` stands for the
unknown rest of a number; the variables `ys` stand for the result and further stack entries.

* `Word ys x`: every leaf of `x` is one of the variables `ys`.
* `ok_steps`: let `t` be a term without `d`, applied to `d` and then to the variables `ys`.  In every reduct, each application
  `f x` with `d` in `f` has `d` in `x` or `Word ys x`.
* `no_letter`: so if `d a₁ ⋯ aₙ` is a reduct, each `aᵢ` contains `d` or is a word in `ys`: nothing of `t` is in it.
* `no_fixed_letter`: in particular no `aᵢ` is `g y` with an `S` in `g` and no `d` in `g` or `y`; for example not `S (h y)`.

**What this says about handlers.**  A handler with all its code in `t`, that is before the rest, and that uses neither what the
rest is nor what the result is, cannot run the rest on a result with a new letter that does not contain the rest.

**What it does not say.**  Letters that stand after the rest in the data, or that lie on the stack, are not excluded:
`S d g y → d y (g y)`, and `UnitNum.law` writes whole words in one pass in this way.  Nothing is said about handlers that use
what the rest or the result is, about the rest after it has begun to run as a known term, about letters `S (h x)` with `d`
inside `x`, or about terms that only behave like `S (h y)`.

**Two unknown entries, a count `p` and a steering number `s` (§81).**
* `count_holds_steering`: closed code, the count above `s`: every argument of `s` that holds `p` also holds `s`.
* `no_clean_state`: code without `s`, with `s` on top: no reduct is `T s p' ⋯` where `p'` has an `S` and no `s`.
* `ord_steps`, `ord_start`: closed code on three unknown entries `0, 1, 2`: in every application `f x` of every reduct, for each
  entry in `f` there is an entry in `x` that is as deep or deeper.  The argument need not hold the same entries: `ord_sharp`
  applies `1` to `2` alone, and `0 1` to `2`.
By hand, from these: a loop that keeps the two apart, with a clean count in each round, is impossible while both are unknown and the steering number is called at the head; no loop is formalised here.  Not excluded: a
count that holds the steering number, for example in a place that its run passes over, and designs that use what the entries are.
-/

namespace NoLetter
open PureSBasics.Open

local infixl:70 " ∙ " => VTerm.app

/-- The variable `d` occurs. -/
def Has (d : Nat) : VTerm → Prop
  | .S => False
  | .var n => n = d
  | .app f x => Has d f ∨ Has d x

/-- Every leaf is one of the variables `ys`. -/
def Word (ys : List Nat) : VTerm → Prop
  | .S => False
  | .var n => n ∈ ys
  | .app f x => Word ys f ∧ Word ys x

/-- The invariant. -/
def Ok (d : Nat) (ys : List Nat) : VTerm → Prop
  | .app f x => Ok d ys f ∧ Ok d ys x ∧ (Has d f → Has d x ∨ Word ys x)
  | _ => True

theorem word_no_step {ys : List Nat} {t u : VTerm} (h : VStep t u) : ¬ Word ys t := by
  induction h with
  | S f g x => exact fun hb => hb.1.1.1
  | left x _ ih => exact fun hb => ih hb.1
  | right f _ ih => exact fun hb => ih hb.2

/-- A step neither loses nor makes an occurrence of `d`. -/
theorem has_step {d : Nat} {t u : VTerm} (h : VStep t u) : Has d t ↔ Has d u := by
  induction h with
  | S f g x =>
    show (((False ∨ Has d f) ∨ Has d g) ∨ Has d x) ↔ ((Has d f ∨ Has d x) ∨ (Has d g ∨ Has d x))
    constructor
    · rintro (((h | h) | h) | h)
      · exact h.elim
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
    · rintro ((h | h) | (h | h))
      · exact .inl (.inl (.inr h))
      · exact .inr h
      · exact .inl (.inr h)
      · exact .inr h
  | left x _ ih => exact ⟨fun h => h.imp ih.1 id, fun h => h.imp ih.2 id⟩
  | right f _ ih => exact ⟨fun h => h.imp id ih.1, fun h => h.imp id ih.2⟩

theorem ok_step {d : Nat} {ys : List Nat} {t u : VTerm} (h : VStep t u) (ht : Ok d ys t) : Ok d ys u := by
  induction h with
  | S f g x =>
    obtain ⟨⟨⟨_, hf, _⟩, hg, hfg⟩, hx, hgx⟩ := ht
    refine ⟨⟨hf, hx, fun h => hgx (.inl (.inr h))⟩, ⟨hg, hx, fun h => hgx (.inr h)⟩, ?_⟩
    rintro (h | h)
    · rcases hgx (.inl (.inr h)) with h1 | h1
      · exact .inl (.inr h1)
      · rcases hfg (.inr h) with h2 | h2
        · exact .inl (.inl h2)
        · exact .inr ⟨h2, h1⟩
    · exact .inl (.inr h)
  | left x h ih => exact ⟨ih ht.1, ht.2.1, fun hd => ht.2.2 ((has_step h).2 hd)⟩
  | right f h ih =>
    refine ⟨ht.1, ih ht.2.1, fun hd => ?_⟩
    rcases ht.2.2 hd with h1 | h1
    · exact .inl ((has_step h).1 h1)
    · exact absurd h1 (word_no_step h)

theorem ok_of_not_has {d : Nat} {ys : List Nat} : ∀ {t : VTerm}, ¬ Has d t → Ok d ys t
  | .S, _ => trivial
  | .var _, _ => trivial
  | .app _ _, h => ⟨ok_of_not_has fun hf => h (.inl hf), ok_of_not_has fun hx => h (.inr hx), fun hf => absurd (.inl hf) h⟩

/-- `t` applied to the variables of a list. -/
def onVars (t : VTerm) (ys : List Nat) : VTerm := ys.foldl (fun u n => u ∙ .var n) t

theorem ok_onVars {d : Nat} {ys : List Nat} : ∀ (zs : List Nat) {t : VTerm}, Ok d ys t → (∀ n ∈ zs, n ∈ ys) →
    Ok d ys (onVars t zs)
  | [], _, h, _ => h
  | n :: zs, _, h, hz => ok_onVars zs ⟨h, trivial, fun _ => .inr (hz n (List.mem_cons_self ..))⟩
      fun k hk => hz k (List.mem_cons_of_mem _ hk)

/-- **The invariant holds in every reduct.** -/
theorem ok_steps {d : Nat} {t u : VTerm} (ht : ¬ Has d t) {ys : List Nat}
    (h : VSteps (onVars (t ∙ .var d) ys) u) : Ok d ys u := by
  have h0 : Ok d ys (onVars (t ∙ .var d) ys) := ok_onVars ys ⟨ok_of_not_has ht, trivial, fun h => absurd h ht⟩ fun _ h => h
  generalize onVars (t ∙ .var d) ys = s at h h0
  induction h with
  | refl _ => exact h0
  | step h1 _ ih => exact ih (ok_step h1 h0)

theorem args_ok {d : Nat} {ys : List Nat} : ∀ (as : List VTerm) {f : VTerm}, Has d f → Ok d ys (as.foldl VTerm.app f) →
    ∀ a ∈ as, Has d a ∨ Word ys a
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | b :: as, f, hf, h, a, ha => by
    have hb : ∀ (l : List VTerm) {g : VTerm}, Ok d ys (l.foldl VTerm.app g) → Ok d ys g := by
      intro l
      induction l with
      | nil => exact fun h => h
      | cons c l ih => exact fun h => (ih h).1
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (hb as h).2.2 hf
    · exact args_ok as (f := f ∙ b) (.inl hf) h a ha

/-- **Every argument the rest gets contains the rest or is a word in the stack variables.** -/
theorem no_letter {d : Nat} {t : VTerm} (ht : ¬ Has d t) {ys : List Nat} {as : List VTerm}
    (h : VSteps (onVars (t ∙ .var d) ys) (as.foldl VTerm.app (.var d))) : ∀ a ∈ as, Has d a ∨ Word ys a :=
  args_ok as (f := .var d) (show d = d from rfl) (ok_steps ht h)

/-- The number of leaves `S`. -/
def occS : VTerm → Nat
  | .S => 1
  | .var _ => 0
  | .app f x => occS f + occS x

theorem occS_word {ys : List Nat} : ∀ {g : VTerm}, Word ys g → occS g = 0
  | .S, h => h.elim
  | .var _, _ => rfl
  | .app f x, h => by show occS f + occS x = 0; rw [occS_word h.1, occS_word h.2]

/-- **No fixed letter**: the rest is never run on `g y` with an `S` in `g` and no `d` in `g` or `y`; for example not on `S (h y)`. -/
theorem no_fixed_letter {d : Nat} {t : VTerm} (ht : ¬ Has d t) {ys : List Nat} {as : List VTerm}
    (h : VSteps (onVars (t ∙ .var d) ys) (as.foldl VTerm.app (.var d))) {g y : VTerm} (hg : ¬ Has d g)
    (hS : occS g ≠ 0) (hy' : ¬ Has d y) : g ∙ y ∉ as := by
  intro hm
  rcases no_letter ht h _ hm with (h1 | h1) | h1
  · exact hg h1
  · exact hy' h1
  · exact hS (occS_word h1.1)

/-- The lemma is not empty: the handler `S S p` runs the rest `d` on `y` and `p d y`. -/
theorem handler (p : VTerm) (d y : Nat) :
    VSteps (onVars (.S ∙ .S ∙ p ∙ .var d) [y]) (.var d ∙ .var y ∙ (p ∙ .var d ∙ .var y)) :=
  .step (.left _ (.S _ _ _)) (.step (.S _ _ _) (.refl _))

/-! ## Two unknown entries -/

/-- **No clean steering.**  Closed code `t`, the count `p` above the steering number `s`, other entries `ys` below: every
argument that `s` gets and that holds the count holds `s` itself. -/
theorem count_holds_steering {t : VTerm} {p s : Nat} {ys : List Nat} {as : List VTerm} (ht : ∀ i, ¬ Has i t) (hne : p ≠ s)
    (hp : p ∉ ys)
    (h : VSteps (onVars (t ∙ .var p ∙ .var s) ys) (as.foldl VTerm.app (.var s))) : ∀ a ∈ as, Has p a → Has s a := by
  have hw : ∀ a, Word ys a → ¬ Has p a := by
    intro a
    induction a with
    | S => exact fun _ h => h
    | var n => exact fun h1 h2 => hp ((show n = p from h2) ▸ h1)
    | app f x ihf ihx => exact fun ⟨a, b⟩ h => h.elim (ihf a) (ihx b)
  intro a ha h1
  rcases no_letter (t := t ∙ .var p) (fun h => h.elim (ht _) hne) h a ha with h2 | h2
  · exact h2
  · exact absurd h1 (hw a h2)

/-- **No clean state.**  The steering number `s` on top: no reduct is `T s p' ⋯` with an `S` in `p'` and no `s`. -/
theorem no_clean_state {t T p' : VTerm} {s : Nat} {ys : List Nat} (ht : ¬ Has s t) (hS : occS p' ≠ 0) (hs : ¬ Has s p')
    {r : List VTerm}
    (h : VSteps (onVars (t ∙ .var s) ys) (r.foldl VTerm.app (T ∙ .var s ∙ p'))) : False := by
  have hb : ∀ (l : List VTerm) {g : VTerm}, Ok s ys (l.foldl VTerm.app g) → Ok s ys g := by
    intro l
    induction l with
    | nil => exact fun h => h
    | cons c l ih => exact fun h => (ih h).1
  rcases (hb r (ok_steps ht h)).2.2 (.inr rfl) with h1 | h1
  · exact hs h1
  · exact hS (occS_word h1)

/-! ## The order of the entries -/

/-- In every application the deepest variable of the function is not deeper than that of the argument. -/
def Asc : VTerm → Prop
  | .app f x => Asc f ∧ Asc x ∧ ∀ i, Has i f → ∃ j, i ≤ j ∧ Has j x
  | _ => True

theorem ord_step {t u : VTerm} (h : VStep t u) (ht : Asc t) : Asc u := by
  induction h with
  | S f g x =>
    obtain ⟨⟨⟨_, hf, _⟩, hg, _⟩, hx, hgx⟩ := ht
    refine ⟨⟨hf, hx, fun i h => hgx i (.inl (.inr h))⟩, ⟨hg, hx, fun i h => hgx i (.inr h)⟩, ?_⟩
    rintro i (h | h)
    · obtain ⟨j, h1, h2⟩ := hgx i (.inl (.inr h)); exact ⟨j, h1, .inr h2⟩
    · exact ⟨i, Nat.le_refl i, .inr h⟩
  | left x h ih => exact ⟨ih ht.1, ht.2.1, fun i hi => ht.2.2 i ((has_step h).2 hi)⟩
  | right f h ih => exact ⟨ht.1, ih ht.2.1, fun i hi => by
      obtain ⟨j, h1, h2⟩ := ht.2.2 i hi; exact ⟨j, h1, (has_step h).1 h2⟩⟩

/-- **The order of the entries is kept**, in every reduct. -/
theorem ord_steps {t u : VTerm} (h : VSteps t u) (ht : Asc t) : Asc u := by
  induction h with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (ord_step h1 ht)

theorem ord_closed : ∀ {t : VTerm}, (∀ i, ¬ Has i t) → Asc t
  | .S, _ => trivial
  | .var _, _ => trivial
  | .app _ _, h => ⟨ord_closed fun i hi => h i (.inl hi), ord_closed fun i hi => h i (.inr hi),
      fun i hi => absurd (.inl hi) (h i)⟩

/-- Closed code on three entries. -/
theorem ord_start {t : VTerm} (h : ∀ i, ¬ Has i t) : Asc (t ∙ .var 0 ∙ .var 1 ∙ .var 2) := by
  refine ⟨⟨⟨ord_closed h, trivial, fun i hi => absurd hi (h i)⟩, trivial, ?_⟩, trivial, ?_⟩
  · rintro i (hi | hi)
    · exact absurd hi (h i)
    · exact ⟨1, by have : 0 = i := hi; omega, rfl⟩
  · rintro i ((hi | hi) | hi)
    · exact absurd hi (h i)
    · exact ⟨2, by have : 0 = i := hi; omega, rfl⟩
    · exact ⟨2, by have : 1 = i := hi; omega, rfl⟩

/-- The argument need not hold the same entries: here `1` is applied to `2` alone, and `0 1` to `2`. -/
theorem ord_sharp : VSteps (.S ∙ .S ∙ .var 0 ∙ .var 1 ∙ .var 2) (.var 1 ∙ .var 2 ∙ (.var 0 ∙ .var 1 ∙ .var 2)) :=
  .step (.left _ (.S _ _ _)) (.step (.S _ _ _) (.refl _))

end NoLetter
