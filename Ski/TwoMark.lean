import Ski.TwoStones
import Ski.FirstCall
open Term
open SteeredLoop (on)

/-!
# TwoMark: a two-mark simulation of the real run by the marked run, up to the first call

Head reduction only (`ParityStack.Hd`).  Notation as in `TwoStones`: `ρ` a bottom, the applied unary count
`p U = pdg ρ 0 ⬝ U = S ρ (S (S ρ)) U`, its handle `H U = S (S ρ) U`.

THE RELATION.  `Img P Q m p`, by structure on the marked term `m`: `S` ↦ `S`; each `K` position of `m` is filled
independently by some term satisfying `P`; each `I` position by some term satisfying `Q`.  This is a filling of mark
POSITIONS, not a substitution: two different opaque counts `U ≠ s` can both fill `K` positions.

THE SIMULATION.  `lockstep2`: a head run from a real term related to a marked term stays related to the marked run
until the marked run first has a non-`S` head.  Before that time the marked run is `S`-headed, so is the real run,
and nothing at all is called in the real run.

THE RESULT, POSITIONALLY.  From `ρ U H s f r` with `ρ` `S`-headed and `ρ`, `H` free of `I` in marked form (in
particular the unary place `pdg ρ 0` with a pure bottom), for ANY terms `U`, `s`, `f` and ANY tail `r`: no fresh or
tail POSITION (a position the marked run carries as `I`) reaches the head before a position filled by a copy of `U`
or `s` (a `K` position, possibly inside the bottom or the handle) does (`fresh_after_call`, `count_fresh_after_call`,
`handle_fresh_after_call`).  The reading is positional: a spelling reading ("no term of the run is `f` applied to
arguments") is false, e.g. for `f = S` the start itself is (`positional_f_S`); and if `f` occurs inside `U` or `s`,
the call of `U` or `s` may itself bring `f` along.  `fresh_after_call_real` keeps the marked side in its first
disjunct, and its second disjunct says nothing when `U` or `s` is `S` (`real_right_trivial`).

APPLIED.  In the ping-pong of two unary counts (`TwoStones`, bottom `S S`), at the third firing the first call is
the original stale partner `p V`, at time 7 (`third_firing_fresh`, `third_firing_calls_stale`, `marked7`,
`third_B_is_stale`: any call permitted by the second disjunct is this one).

NOT PROVED.  Anything about the run after that first call; other place formats; a format with one stone per round.
No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand re-derivation).  Every result elaborates with no `sorry`, no
`native_decide`, no axiom declaration and no `set_option`, and also with auto-bound implicits switched off;
`#print axioms` on every declaration gives `propext` and `Quot.sound` only (several use fewer).  The two wrong pins
(6 steps; the fresh partner called instead of the stale one) are rejected.  `img_step` was re-derived by hand on
`S y z x → y x (z x)`: the two copies of the real `x` fill the two copies of the marked `x` by the same relation;
`img_step_none`: a stuck `S`-headed marked term (fewer than three arguments, or stuck inside) has a stuck image.
`lockstep2`'s second outcome is the FIRST time the marked run is not `S`-headed (a `Hd` run is `S`-headed before its
end), and the real run is `S`-headed until then, so nothing at all is called before it.  READING: `Img` is positional.
"The fresh partner does not reach the head" means: no position that the marked run carries as `I` (the fresh entry
and every tail entry) is at the head; it does not mean that no real term is spelled `f ⬝ ...` (with `f = S` the start
itself is).  "`U` or `s` is called" means: a `K` position is at the head, filled by a copy of `U` or `s`, possibly a
copy inside the bottom or the handle; if `U = s` or `f` occurs inside them, the call may itself bring `f` along.
The real-side form `fresh_after_call_real` keeps `Img` in its first outcome, and its second outcome is trivial when
`U` or `s` is `S`; the positional forms are the results.  For the third firing, the second outcome is forced to be
the time-7 call of the original partner `p V` (`third_B_is_stale`, contributed by the review, with `marked7`,
`imgL_len`, `on_inj`, `args_onK`, `positional_f_S`, `real_right_trivial`; these have had no second reading).  The run
counts (`fire7`, `two_firings`, 7 + 7) were recounted by hand.  SCOPE: nothing is said about the run after the first
call; only the start `ρ U H s f r` with `ρ`, `H` free of `I` in marked form (in particular the unary place `pdg ρ 0`
with a pure bottom) is covered; other place formats and the one-stone format are open.  No claim about universality.
-/

namespace TwoMark
open ParityStack (Hd)
open ParityReader (hdS hdK)
open Routes (hasI)

/-- `p` is the marked term `m` with each `K` filled by a `P`-term and each `I` by a `Q`-term, position by position. -/
def Img (P Q : Term → Prop) : Term → Term → Prop
  | .S, p => p = S
  | .K, p => P p
  | .I, p => Q p
  | .app f x, p => ∃ f' x', p = f' ⬝ x' ∧ Img P Q f f' ∧ Img P Q x x'

variable {P Q : Term → Prop}

/-- one head step of the marked run is matched by one head step of the real run -/
theorem img_step : ∀ {m m₁ p : Term}, Img P Q m p → hdS m = true → step? m = some m₁ →
    ∃ p₁, step? p = some p₁ ∧ Img P Q m₁ p₁
  | .app f x, m₁, _, hi, hs, h => by
    obtain ⟨f', x', rfl, hf, hx⟩ := hi
    unfold step? at h
    cases hf0 : step? f with
    | some f0 =>
      rw [hf0] at h; cases h
      obtain ⟨f1, e1, i1⟩ := img_step hf hs hf0
      refine ⟨f1 ⬝ x', ?_, ⟨f1, x', rfl, i1, hx⟩⟩
      show step? (f' ⬝ x') = _
      unfold step?
      rw [e1]
    | none =>
      rw [hf0] at h
      match f, hs, h, hf with
      | .app (.app .S y) z, _, h, hf =>
        cases h
        obtain ⟨f2, z', rfl, ⟨s', y', rfl, hS, hy⟩, hz⟩ := hf
        cases hS
        exact ⟨y' ⬝ x' ⬝ (z' ⬝ x'), rfl, ⟨_, _, rfl, ⟨_, _, rfl, hy, hx⟩, ⟨_, _, rfl, hz, hx⟩⟩⟩
      | .app (.app (.app _ _) _) _, _, h, _ => cases h
      | .app .S _, _, h, _ => cases h
      | .S, _, h, _ => cases h

/-- a stopped `S`-headed marked term has a stopped image -/
theorem img_step_none : ∀ {m p : Term}, Img P Q m p → hdS m = true → step? m = none → step? p = none
  | .S, _, h, _, _ => by cases h; rfl
  | .app f x, _, hi, hs, h => by
    obtain ⟨f', x', rfl, hf, hx⟩ := hi
    unfold step? at h
    cases hf0 : step? f with
    | some f0 => rw [hf0] at h; cases h
    | none =>
      rw [hf0] at h
      have e := img_step_none hf hs hf0
      show step? (f' ⬝ x') = none
      unfold step?
      rw [e]
      match f, hs, h, hf with
      | .app (.app .S y) z, _, h, _ => cases h
      | .app (.app (.app a b) c) d, _, _, hf =>
        obtain ⟨f2, d', rfl, ⟨f3, c', rfl, ⟨f4, b', rfl, _, _⟩, _⟩, _⟩ := hf
        rfl
      | .app .S _, _, _, hf =>
        obtain ⟨f2, y', rfl, hS, _⟩ := hf
        cases hS; rfl
      | .S, _, _, hf => cases hf; rfl

/-- **TWO-MARK LOCKSTEP.**  Any head run of `n` steps from a real term `p` that is an image of a marked term `m`
either is, at time `n`, an image of the marked run of `n` steps, or the marked run is NOT `S`-headed (a mark is at
its head) at an earlier time `j < n`; then the real run at time `j` is an image of that marked term. -/
theorem lockstep2 : ∀ (n : Nat) (m p q : Term), Img P Q m p → Hd n p q →
    (∃ m', Hd n m m' ∧ Img P Q m' q) ∨
    (∃ j m' q', j < n ∧ Hd j m m' ∧ hdS m' = false ∧ Hd j p q' ∧ Img P Q m' q') := by
  intro n
  induction n with
  | zero => intro m p q hi h; cases h; exact .inl ⟨m, .refl _, hi⟩
  | succ n ih =>
    intro m p q hi h
    cases hs : hdS m with
    | false => exact .inr ⟨0, m, p, Nat.succ_pos n, .refl _, hs, .refl _, hi⟩
    | true =>
      cases h with
      | step h1 hsp h' =>
        cases hm : step? m with
        | none => rw [img_step_none hi hs hm] at h1; cases h1
        | some m1 =>
          obtain ⟨p1, e1, i1⟩ := img_step hi hs hm
          have e2 : p1 = _ := Option.some.inj (e1.symm.trans h1)
          subst e2
          rcases ih m1 p1 q i1 h' with ⟨m', hr, he⟩ | ⟨j, m', q', hj, hr, hk, hq, he⟩
          · exact .inl ⟨m', .step hm hs hr, he⟩
          · exact .inr ⟨j + 1, m', q', Nat.succ_lt_succ hj, .step hm hs hr, hk, .step e1 hsp hq, he⟩

/-! ## Images of spines -/

theorem on_snoc (c x : Term) (l : List Term) : on c (l ++ [x]) = on c l ⬝ x := by
  simp [List.foldl_append]

/-- the image of a `K`-headed marked term is a `P`-term applied to arguments: a CALL of a filling of `K` -/
theorem img_hdK : ∀ {m q : Term}, Img P Q m q → hdK m = true → ∃ c l, P c ∧ q = on c l
  | .K, _, h, _ => ⟨_, [], h, rfl⟩
  | .app f _, _, h, hk => by
    obtain ⟨f', x', rfl, hf, -⟩ := h
    obtain ⟨c, l, hc, rfl⟩ := img_hdK (m := f) hf hk
    exact ⟨c, l ++ [x'], hc, (on_snoc c x' l).symm⟩

theorem img_pure : ∀ {t : Term}, HnfS.PureS t → Img P Q t t
  | _, .S => rfl
  | _, .app h1 h2 => ⟨_, _, rfl, img_pure h1, img_pure h2⟩

theorem img_on_I : ∀ (r : List Term) {a b : Term}, Img P Q a b → (∀ c ∈ r, Q c) →
    Img P Q (on a (r.map fun _ => I)) (on b r)
  | [], _, _, h, _ => h
  | x :: r, a, b, h, hr =>
    img_on_I r (a := a ⬝ I) (b := b ⬝ x) ⟨b, x, rfl, h, hr x (by simp)⟩ (fun c hc => hr c (by simp [hc]))

/-- a `Stn` term (two stones, or `K`-headed) is `S`-headed or `K`-headed -/
theorem stn_cases {v : Term} (g : TwoStones.Stn v) : hdS v = true ∨ hdK v = true := by
  rcases g with ⟨g, -⟩ | g
  · exact .inl g
  · exact .inr g

/-- argument lists related entry by entry (same length) -/
def ImgL (P Q : Term → Prop) : List Term → List Term → Prop
  | [], [] => True
  | x :: a, y :: b => Img P Q x y ∧ ImgL P Q a b
  | _, _ => False

/-- the image of a spine `on h lm` is a spine `on h' l` with `h'` the image of `h` and the arguments related one by one:
positions are kept -/
theorem img_spine : ∀ (lm : List Term) {h q : Term}, Img P Q (on h lm) q →
    ∃ h' l, q = on h' l ∧ Img P Q h h' ∧ ImgL P Q lm l
  | [], _, _, hi => ⟨_, [], rfl, hi, trivial⟩
  | x :: lm, h, _, hi => by
    obtain ⟨h2, l, rfl, ⟨h', x', rfl, i1, i2⟩, il⟩ := img_spine lm (h := h ⬝ x) hi
    exact ⟨h', x' :: l, rfl, i1, i2, il⟩

/-! ## The real two-stone law -/

/-- **TRANSFER of `two_stones`.**  Let the marked term `m` be `S`-headed with two stones, and the real term `p` an image
of it (marks `K` filled by `P`-terms, marks `I` by `Q`-terms).  Then every head run of `n` steps from `p` either
(A) ends at an image of the marked run's term at time `n`, which is `S`-headed or `K`-headed and in particular NOT
`I`-headed (no `Q`-filled position is at the head), or (B) passes, at a time `j < n`, through a CALL `on c l` of a
`P`-term `c` that FILLS the head mark: the marked run is then `on K lm` and the arguments correspond one by one
(`ImgL`); before `j` the marked run is `S`-headed with two stones. -/
theorem real_two_stones {m p q : Term} {n : Nat} (hs : hdS m = true) (g : 2 ≤ TwoStones.stones (GrowthWall.args m))
    (hi : Img P Q m p) (h : Hd n p q) :
    (∃ m', Hd n m m' ∧ Img P Q m' q ∧ (hdS m' = true ∨ hdK m' = true) ∧ ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ P c ∧ Hd j p (on c l) ∧ Hd j m (on K lm) ∧ ImgL P Q lm l) := by
  rcases lockstep2 n m p q hi h with ⟨m', hr, he⟩ | ⟨j, m', q', hj, hr, hk, hq, he⟩
  · have st := TwoStones.stn_hd hr (.inl ⟨hs, g⟩)
    exact .inl ⟨m', hr, he, stn_cases st, TwoStones.stn_not_I st⟩
  · have st := TwoStones.stn_hd hr (.inl ⟨hs, g⟩)
    rcases stn_cases st with h1 | h1
    · rw [h1] at hk; cases hk
    · obtain ⟨lm, rfl⟩ := ForLoop.spineK h1
      obtain ⟨c, l, rfl, hc, hl⟩ := img_spine lm he
      exact .inr ⟨j, c, l, lm, hj, hc, hq, hr, hl⟩

/-- the general marked start of the no-skip shape: bottom, rest, handle, stale, fresh, tail (all tail entries marked
`I` as well) -/
def mstart (ρm Hm : Term) (r : List Term) : Term := on (ρm ⬝ K ⬝ Hm ⬝ K ⬝ I) (r.map fun _ => I)

theorem mstart_stones {ρm Hm : Term} (hρ : hasI ρm = false) (hH : hasI Hm = false)
    (r : List Term) : 2 ≤ TwoStones.stones (GrowthWall.args (mstart ρm Hm r)) := by
  have e : GrowthWall.args (mstart ρm Hm r) =
      GrowthWall.args ρm ++ (K :: Hm :: K :: I :: r.map fun _ => I) := by
    unfold mstart; rw [GrowthWall.args_on]; simp [GrowthWall.args]
  rw [e, TwoStones.stones_append_free _ _ (TwoStones.args_noI hρ)]
  have hIt : hasI I = true := rfl
  have hKf : hasI K = false := rfl
  have hKk : hdK K = true := rfl
  simp only [TwoStones.stones, hH, hKf, hKk, hIt, Bool.false_eq_true, if_false, if_true, SealClosed.bn]
  omega

/-- the fillings of the start: `K` ↦ the rest `U` or the stale partner `s`; `I` ↦ the fresh partner `f` or a tail entry -/
def PU (U s : Term) (c : Term) : Prop := c = U ∨ c = s
def QF (f : Term) (r : List Term) (c : Term) : Prop := c = f ∨ c ∈ r

theorem img_start {ρm Hm ρ H U s f : Term} (r : List Term) (iρ : Img (PU U s) (QF f r) ρm ρ)
    (iH : Img (PU U s) (QF f r) Hm H) :
    Img (PU U s) (QF f r) (mstart ρm Hm r) (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) := by
  refine img_on_I r ?_ (fun c hc => .inr hc)
  exact ⟨_, f, rfl, ⟨_, s, rfl, ⟨_, H, rfl, ⟨ρ, U, rfl, iρ, .inl rfl⟩, iH⟩, .inr rfl⟩, .inl rfl⟩

/-- **NO FRESH OR TAIL POSITION REACHES THE HEAD BEFORE A POSITION FILLED BY `U` OR `s` DOES.**  Marked bottom `ρm`
and handle `Hm`: free of `I`, `ρm` `S`-headed (`Hm` may contain `K`).  Real bottom `ρ` and handle `H`: images of them
in which the `K`s are filled by `U` or `s` (for a pure bottom `ρ = ρm`; for the count's handle `S (S ρ) U`,
`Hm = S (S ρ) K`).  `U`, `s`, `f` and the tail `r` are ANY terms.  Then every head run from `ρ U H s f r` either
(A) has, at its end, the image of a marked term that is `S`- or `K`-headed and never `I`-headed: the position of the
`f` that started fifth (and of every original tail entry) is not at the head, or
(B) has CALLED `U` or `s` at an earlier time `j < n`: the real term is `on c l` (`c = U ∨ c = s`) and the marked term
at that time is `on K lm` with `lm`, `l` related one by one, so `c` is the filling of the head mark (not a coincidence
of spelling).  The reading is positional: it is not claimed that no term of the run is spelled `f ⬝ ...`. -/
theorem fresh_after_call {ρm Hm ρ H U s f : Term} (hρ : hasI ρm = false) (hρs : hdS ρm = true) (hH : hasI Hm = false)
    (r : List Term) (iρ : Img (PU U s) (QF f r) ρm ρ) (iH : Img (PU U s) (QF f r) Hm H)
    {n : Nat} {q : Term} (h : Hd n (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) q) :
    (∃ m', Hd n (mstart ρm Hm r) m' ∧ Img (PU U s) (QF f r) m' q ∧ (hdS m' = true ∨ hdK m' = true) ∧
      ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = U ∨ c = s) ∧ Hd j (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) (on c l) ∧
      Hd j (mstart ρm Hm r) (on K lm) ∧ ImgL (PU U s) (QF f r) lm l) := by
  have hs : hdS (mstart ρm Hm r) = true := by unfold mstart; rw [SealClosed.hdS_on]; exact hρs
  exact real_two_stones hs (mstart_stones hρ hH r) (img_start r iρ iH) h

/-- the image of an `S`-headed marked term is `S` applied to arguments (the head position holds `S`, not a filling) -/
theorem img_hdS_on : ∀ {m q : Term}, Img P Q m q → hdS m = true → ∃ l, q = on S l
  | .S, _, h, _ => by cases h; exact ⟨[], rfl⟩
  | .app f _, _, h, hs => by
    obtain ⟨f', x', rfl, hf, -⟩ := h
    obtain ⟨l, rfl⟩ := img_hdS_on (m := f) (q := f') hf hs
    exact ⟨l ++ [x'], (on_snoc S x' l).symm⟩

/-- **REAL-SIDE FORM.**  Every term `q` of every head run from `ρ U H s f r` (hypotheses of `fresh_after_call`) is
either `S` applied to arguments, as the image of an `S`-headed term of the marked run (the first disjunct keeps the
marked side), or the run has reached a term `U` or `s` applied to arguments at some time `j ≤ n`.  The second
disjunct says nothing when `U` or `s` is `S` (`real_right_trivial`); the positional form is `fresh_after_call`. -/
theorem fresh_after_call_real {ρm Hm ρ H U s f : Term} (hρ : hasI ρm = false) (hρs : hdS ρm = true)
    (hH : hasI Hm = false) (r : List Term) (iρ : Img (PU U s) (QF f r) ρm ρ) (iH : Img (PU U s) (QF f r) Hm H)
    {n : Nat} {q : Term} (h : Hd n (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) q) :
    (∃ m' l, Hd n (mstart ρm Hm r) m' ∧ Img (PU U s) (QF f r) m' q ∧ hdS m' = true ∧ q = on S l) ∨
    (∃ j c l, j ≤ n ∧ (c = U ∨ c = s) ∧ Hd j (on (ρ ⬝ U ⬝ H ⬝ s ⬝ f) r) (on c l)) := by
  rcases fresh_after_call hρ hρs hH r iρ iH h with ⟨m', hr, he, hk, -⟩ | ⟨j, c, l, -, hj, hc, hq, -, -⟩
  · rcases hk with hk | hk
    · obtain ⟨l, rfl⟩ := img_hdS_on he hk
      exact .inl ⟨m', l, hr, he, hk, rfl⟩
    · obtain ⟨c, l, hc, rfl⟩ := img_hdK he hk
      exact .inr ⟨n, c, l, Nat.le_refl n, hc, h⟩
  · exact .inr ⟨j, c, l, Nat.le_of_lt hj, hc, hq⟩

/-! ## The applied counts: `p_ρ U = pdg ρ 0 ⬝ U` -/

/-- the marked start of a count fired on a stale and a fresh partner -/
def cstart (ρ : Term) (r : List Term) : Term := on (BorrowCounter.pdg ρ 0 ⬝ K ⬝ K ⬝ I) (r.map fun _ => I)

theorem cstart_stones {ρ : Term} (hρ : HnfS.PureS ρ) (r : List Term) :
    hdS (cstart ρ r) = true ∧ 2 ≤ TwoStones.stones (GrowthWall.args (cstart ρ r)) := by
  have hp := (SealClosed.pure_iff ρ).2 hρ
  have hρI : hasI ρ = false := by
    cases e : hasI ρ with
    | false => rfl
    | true => exact absurd e hp.2
  have hρs : hdS ρ = true := SealClosed.pure_hdS hp.1 hp.2
  have hkρ : hdK ρ = false := ParityReader.hdK_of_hdS hρs
  have hSS : hasI (S ⬝ (S ⬝ ρ)) = false := by
    show (hasI S || (hasI S || hasI ρ)) = false; rw [hρI]; rfl
  refine ⟨by unfold cstart; rw [SealClosed.hdS_on]; rfl, ?_⟩
  have e : GrowthWall.args (cstart ρ r) = [ρ, S ⬝ (S ⬝ ρ), K, K, I] ++ r.map fun _ => I := by
    unfold cstart; rw [GrowthWall.args_on]; rfl
  rw [e]
  have hIt : hasI I = true := rfl
  have hKf : hasI K = false := rfl
  have hKk : hdK K = true := rfl
  have hkSS : hdK (S ⬝ (S ⬝ ρ)) = false := rfl
  simp only [List.cons_append, List.nil_append, TwoStones.stones, hρI, hSS, hKf, hIt, hkρ, hkSS, hKk,
    Bool.false_eq_true, if_false, if_true, SealClosed.bn]
  omega

theorem pure_pdg {ρ : Term} (hρ : HnfS.PureS ρ) : HnfS.PureS (BorrowCounter.pdg ρ 0) :=
  .app (.app .S hρ) (.app .S (.app .S hρ))

/-- **THE COUNT FORM (any pure bottom `ρ`, ANY `U`, `s`, `f`, ANY tail `r`).**  In every head run from
`p_ρ U ⬝ s ⬝ f ⬝ r` (`p_ρ U = pdg ρ 0 ⬝ U`, which builds the handle `S (S ρ) U` itself), either (A) the term at time `n`
is the image of the marked run's term (rest and stale marked `K`, fresh and tail marked `I`), which is `S`- or
`K`-headed and never `I`-headed: the position of the fresh `f` (and of every original tail entry) is not at the head;
or (B) a position filled by the rest `U` or the stale partner `s` has been CALLED (`on c l`, `c = U ∨ c = s`) at a
time `j < n`. -/
theorem count_fresh_after_call {ρ : Term} (hρ : HnfS.PureS ρ) (U s f : Term) (r : List Term) {n : Nat} {q : Term}
    (h : Hd n (on (BorrowCounter.pdg ρ 0 ⬝ U ⬝ s ⬝ f) r) q) :
    (∃ m', Hd n (cstart ρ r) m' ∧ Img (PU U s) (QF f r) m' q ∧ (hdS m' = true ∨ hdK m' = true) ∧
      ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = U ∨ c = s) ∧ Hd j (on (BorrowCounter.pdg ρ 0 ⬝ U ⬝ s ⬝ f) r) (on c l) ∧
      Hd j (cstart ρ r) (on K lm) ∧ ImgL (PU U s) (QF f r) lm l) := by
  have hi : Img (PU U s) (QF f r) (cstart ρ r) (on (BorrowCounter.pdg ρ 0 ⬝ U ⬝ s ⬝ f) r) := by
    refine img_on_I r ?_ (fun c hc => .inr hc)
    exact ⟨_, f, rfl, ⟨_, s, rfl, ⟨_, U, rfl, img_pure (pure_pdg hρ), .inl rfl⟩, .inr rfl⟩, .inl rfl⟩
  exact real_two_stones (cstart_stones hρ r).1 (cstart_stones hρ r).2 hi h

/-- the same at the bottom's list, with the handle: pure `ρ`, `H = S (S ρ) U` (marked `S (S ρ) K`) -/
theorem handle_fresh_after_call {ρ : Term} (hρ : HnfS.PureS ρ) (U s f : Term) (r : List Term) {n : Nat} {q : Term}
    (h : Hd n (on (ρ ⬝ U ⬝ (S ⬝ (S ⬝ ρ) ⬝ U) ⬝ s ⬝ f) r) q) :
    (∃ m', Hd n (mstart ρ (S ⬝ (S ⬝ ρ) ⬝ K) r) m' ∧ Img (PU U s) (QF f r) m' q ∧
      (hdS m' = true ∨ hdK m' = true) ∧ ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = U ∨ c = s) ∧ Hd j (on (ρ ⬝ U ⬝ (S ⬝ (S ⬝ ρ) ⬝ U) ⬝ s ⬝ f) r) (on c l) ∧
      Hd j (mstart ρ (S ⬝ (S ⬝ ρ) ⬝ K) r) (on K lm) ∧ ImgL (PU U s) (QF f r) lm l) := by
  have hp := (SealClosed.pure_iff ρ).2 hρ
  have hρI : hasI ρ = false := by
    cases e : hasI ρ with
    | false => rfl
    | true => exact absurd e hp.2
  have hH : hasI (S ⬝ (S ⬝ ρ) ⬝ K) = false := by
    show (hasI S || (hasI S || hasI ρ) || hasI K) = false; rw [hρI]; rfl
  exact fresh_after_call hρI (SealClosed.pure_hdS hp.1 hp.2) hH r (img_pure hρ)
    ⟨_, U, rfl, img_pure (.app .S (.app .S hρ)), .inl rfl⟩ h

/-! ## Positional, not spelling -/

/-- with `f = S` the real start is itself `f` applied to arguments at time 0, with no call: the results are about
positions (`Img`), and a spelling reading "no term of the run is `f` applied to arguments" would be false. -/
theorem positional_f_S (U s : Term) :
    Hd 0 (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ U ⬝ s ⬝ S) []) (on S [TwoStones.ρ, S ⬝ (S ⬝ TwoStones.ρ), U, s, S]) :=
  .refl _

/-- the second disjunct of `fresh_after_call_real` holds trivially when `U = S` (`j = 0`, `c = S`): the real start is
`S`-headed. -/
theorem real_right_trivial (H s f : Term) :
    ∃ j c l, j ≤ 0 ∧ (c = S ∨ c = s) ∧ Hd j (on (S ⬝ S ⬝ S ⬝ H ⬝ s ⬝ f) []) (on c l) :=
  ⟨0, S, [S, S, H, s, f], Nat.le_refl 0, .inl rfl, .refl _⟩

/-! ## Application to the actual counts (`ρ = S S`; `p`, `H`, `J` of `TwoStones`) -/

/-- **THE ROUND, after two firings.**  `p (p W') ⬝ p V ⬝ z ⇒14` the bottom's start of the third firing: the count
`p W'` on the STALE partner `p V`, the FRESH partner `X = V (p W' ⬝ p V)`, and five more entries (`two_firings`). -/
theorem round_start (W' V z : Term) :
    Hd 14 (TwoStones.p (TwoStones.p W') ⬝ TwoStones.p V ⬝ z)
      (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ W' ⬝ TwoStones.p V ⬝ (V ⬝ (TwoStones.p W' ⬝ TwoStones.p V)))
        [V ⬝ TwoStones.H V ⬝ (TwoStones.p W' ⬝ TwoStones.p V), TwoStones.J V (TwoStones.p W' ⬝ TwoStones.p V),
          TwoStones.p W' ⬝ TwoStones.H (TwoStones.p W') ⬝ TwoStones.p V,
          TwoStones.J (TwoStones.p W') (TwoStones.p V), z]) :=
  TwoStones.two_firings (TwoStones.p W') V z

/-- the fresh partner and the tail at the third firing -/
def X3 (W' V : Term) : Term := V ⬝ (TwoStones.p W' ⬝ TwoStones.p V)
def R3 (W' V z : Term) : List Term :=
  [V ⬝ TwoStones.H V ⬝ (TwoStones.p W' ⬝ TwoStones.p V), TwoStones.J V (TwoStones.p W' ⬝ TwoStones.p V),
    TwoStones.p W' ⬝ TwoStones.H (TwoStones.p W') ⬝ TwoStones.p V, TwoStones.J (TwoStones.p W') (TwoStones.p V), z]

theorem pure_ρ : HnfS.PureS TwoStones.ρ := .app .S .S

/-- **THE THIRD FIRING, ANY CONTINUATION.**  From the state at time 14 of `p (p W') ⬝ p V ⬝ z` (`round_start`), every
head run either keeps the position of the fresh partner `X3 = V (p W' ⬝ p V)` (and of the tail) off the head, as the
image of the marked run, or has first CALLED a position filled by the rest `W'` or the stale partner `p V` (the
ORIGINAL second count); `third_B_is_stale` shows that the second case is the call of `p V` at time 7. -/
theorem third_firing_fresh (W' V z : Term) {n : Nat} {q : Term}
    (h : Hd n (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ W' ⬝ TwoStones.p V ⬝ X3 W' V) (R3 W' V z)) q) :
    (∃ m', Hd n (cstart TwoStones.ρ (R3 W' V z)) m' ∧
      Img (PU W' (TwoStones.p V)) (QF (X3 W' V) (R3 W' V z)) m' q ∧ (hdS m' = true ∨ hdK m' = true) ∧
      ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = W' ∨ c = TwoStones.p V) ∧
      Hd j (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ W' ⬝ TwoStones.p V ⬝ X3 W' V) (R3 W' V z)) (on c l) ∧
      Hd j (cstart TwoStones.ρ (R3 W' V z)) (on K lm) ∧
      ImgL (PU W' (TwoStones.p V)) (QF (X3 W' V) (R3 W' V z)) lm l) :=
  count_fresh_after_call pure_ρ W' (TwoStones.p V) (X3 W' V) (R3 W' V z) h

/-- … and what the actual run does: after 7 more steps the STALE partner `p V` is called (alternative (B), `c = p V`,
`j = 7`): the second count is fired from its ORIGINAL value (`three_firings`, `fire7`). -/
theorem third_firing_calls_stale (W' V z : Term) :
    Hd 7 (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ W' ⬝ TwoStones.p V ⬝ X3 W' V) (R3 W' V z))
      (on (TwoStones.p V) ([W' ⬝ TwoStones.p V, W' ⬝ TwoStones.H W' ⬝ TwoStones.p V, TwoStones.J W' (TwoStones.p V)] ++
        (X3 W' V :: R3 W' V z))) :=
  (TwoStones.fire7 W' (TwoStones.p V)).apps (X3 W' V :: R3 W' V z)

/-- a CALLED count fires on its first argument (7 steps): calling the stale `p V` replays the partner from `V`;
calling a rest that is itself a count `p Y` pops it again. -/
theorem called_count_fires (Y a : Term) (l : List Term) :
    Hd 7 (on (TwoStones.p Y) (a :: l))
      (on (a ⬝ (Y ⬝ a) ⬝ (Y ⬝ TwoStones.H Y ⬝ a) ⬝ TwoStones.J Y a) l) :=
  (TwoStones.fire7 Y a).apps l

/-! ## The second disjunct at the third firing is the stale call at time 7 -/

/-- the MARKED third firing stops at time 7 with the stale mark (the fourth entry of `cstart`, the `K` filled by
`p V`) at the head -/
theorem marked7 (a1 a2 a3 a4 a5 : Term) :
    Hd 7 (cstart TwoStones.ρ [a1, a2, a3, a4, a5])
      (on K [K ⬝ K, K ⬝ TwoStones.H K ⬝ K, TwoStones.J K K, I, I, I, I, I, I]) := .of_runH rfl

theorem imgL_len : ∀ {lm l : List Term}, ImgL P Q lm l → lm.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (imgL_len h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem on_inj : ∀ (l : List Term) {l' : List Term} {c c' : Term}, l.length = l'.length → on c l = on c' l' →
    c = c' ∧ l = l'
  | [], [], _, _, _, e => ⟨e, rfl⟩
  | x :: l, y :: l', c, c', hl, e => by
    have h := on_inj l (c := c ⬝ x) (c' := c' ⬝ y) (Nat.succ.inj hl) e
    cases h.1
    exact ⟨rfl, by rw [h.2]⟩

theorem args_onK (l : List Term) : GrowthWall.args (on K l) = l := by rw [GrowthWall.args_on]; rfl

/-- **THE FIRST CALL AT THE THIRD FIRING IS THE STALE PARTNER.**  In `third_firing_fresh`, any instance of the second
disjunct has `j = 7` and `c = p V` (the stale partner, by position), whatever `n`. -/
theorem third_B_is_stale (W' V z : Term) {j : Nat} {c : Term} {l lm : List Term}
    (hq : Hd j (on (BorrowCounter.pdg TwoStones.ρ 0 ⬝ W' ⬝ TwoStones.p V ⬝ X3 W' V) (R3 W' V z)) (on c l))
    (hm : Hd j (cstart TwoStones.ρ (R3 W' V z)) (on K lm))
    (hl : ImgL (PU W' (TwoStones.p V)) (QF (X3 W' V) (R3 W' V z)) lm l) :
    j = 7 ∧ c = TwoStones.p V := by
  have m7 := marked7 (V ⬝ TwoStones.H V ⬝ (TwoStones.p W' ⬝ TwoStones.p V))
    (TwoStones.J V (TwoStones.p W' ⬝ TwoStones.p V))
    (TwoStones.p W' ⬝ TwoStones.H (TwoStones.p W') ⬝ TwoStones.p V) (TwoStones.J (TwoStones.p W') (TwoStones.p V)) z
  have hk : ∀ lm', hdK (on K lm') = true := fun lm' => ForLoop.hdK_on lm' K
  have hj7 : j = 7 := by
    rcases Nat.lt_trichotomy j 7 with h | h | h
    · exact (FirstCall.lockstep_excl m7 hm h (hk lm)).elim
    · exact h
    · exact (FirstCall.lockstep_excl hm m7 h (hk _)).elim
  subst hj7
  have e := FirstCall.hd_det hq (third_firing_calls_stale W' V z)
  have em := FirstCall.hd_det hm m7
  have elm : lm = [K ⬝ K, K ⬝ TwoStones.H K ⬝ K, TwoStones.J K K, I, I, I, I, I, I] := by
    rw [← args_onK lm, em, args_onK]
  have hlen := imgL_len hl
  rw [elm] at hlen
  exact ⟨rfl, (on_inj l (by rw [← hlen]; rfl) e).1⟩

end TwoMark
