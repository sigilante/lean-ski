import Ski.ReloadFix
open Term HnfS

/-!
# Goal Q, stage 3b: a reserve copy of the reload store, and the last-argument law

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q).  Stage 3b tried to keep a RESERVE COPY of the reload store at
runtime instead of building a fixed point.  The copy can be kept for ever; what is not built is the step
that installs it as the new first side at the zero branch.

**Proved here** (for all terms in free places):
* `keep_front`: with the second store `D = S ⬝ Y` (written once; `Y` any store), every return to the
  second side `S ⬝ cl ⬝ D` makes the packet `t = S ⬝ Y ⬝ zv q` in one step (`ReloadRun.front`).  So a copy
  of `Y` is re-created at every round, endlessly, with nothing spent.
* `keep_first`: `t`-shaped first sides work: a pair of `Lq` whose first side is `S ⬝ Y ⬝ z` is read as
  `Y` (`Lq.first` and one more step).
* `step_last`, `hd_last` (**the last-argument law**): in every head run the last argument of the START term
  is reached from the last argument of the END term by right children only (`Rt`): a step either leaves
  the last argument alone or replaces `x` by `z ⬝ x`.
* `hd_two_last`: with `ReloadFix.hd_two`, a head run of at least one step that ends in `S ⬝ α ⬝ β` has the
  start's last argument on the right spine of `α`.
* `no_front_copy`, `prefix_first`: instances.  A head run of at least one step from `F ⬝ V` never ends EXACTLY at a reserve-shaped term `S ⬝ Y ⬝ z` (runs ending with further arguments are not covered) in front
  of a visitor `V` (from `F ⬝ V`, any `F`) unless `V` lies on the right spine of `Y`; and if the base
  program `C` works before it touches the reader (`C ⬝ n` runs ≥ 1 step to `S ⬝ α ⬝ β`), the term `α` that
  then receives the reader has `n` on its right spine.

**Not proved / not built.**  No base program `C` with `C ⬝ n ⬝ R ↠ R ⬝ hl Y' R` taking `Y'` from the
reserve; no class closed under passes with the copy; no endless run.  The sub-goal left open (hand analysis,
recorded in the notes, not a theorem): the zero branch must hand the reader `R` a holder whose first side
contains `D`'s copy, but `D`'s copy is reached only inside `n` and `R` (as `t ⬝ x` for the probe `x` given
to `oo q t`), and a holder `S ⬝ (T3 ⬝ Y') ⬝ R` must be assembled in front of `R`, i.e. by a run of the prefix
`C ⬝ n` alone, which by `hd_two_last` ends in a head whose first part carries `n` on its right spine.
Nothing about universality.
-/

namespace ReloadKeep
open ParityReader ParityStack
open AddrStack (on)
open SameCopy (over)
open FirstReader (Pk)
open LastingPair (cv)
open ReusedLoop (cl zv)
open ReloadBase (Lq fq)

/-- The last argument of a term (the term itself if it is an atom). -/
def last : Term → Term
  | .app _ x => x
  | t => t

/-- `Rt x y`: `x` is reached from `y` by right children only. -/
inductive Rt : Term → Term → Prop
  | refl (x : Term) : Rt x x
  | app (c : Term) {x y : Term} : Rt x y → Rt x (c ⬝ y)

theorem Rt.trans {x y z : Term} (h : Rt x y) (h' : Rt y z) : Rt x z := by
  induction h' with
  | refl _ => exact h
  | app c _ ih => exact .app c (ih h)

/-- A head step either keeps the last argument or puts something in front of it. -/
theorem step_last {t t' : Term} (hh : hdS t = true) (hs : step? t = some t') : Rt (last t) (last t') := by
  rcases ReloadFix.step_cases hh hs with ⟨y, z, x, rfl, rfl⟩ | ⟨f, x, f', rfl, rfl, _, _⟩
  · exact .app z (.refl x)
  · exact .refl x

/-- **The last-argument law**: along a head run the last argument only gains left neighbours. -/
theorem hd_last : ∀ {n : Nat} {a b : Term}, Hd n a b → Rt (last a) (last b)
  | _, _, _, .refl _ => .refl _
  | _, _, _, .step h1 h2 h3 => (step_last h2 h1).trans (hd_last h3)

/-- A run of at least one step ending in `S ⬝ α ⬝ β` has the start's last argument on `α`'s right spine. -/
theorem hd_two_last {n : Nat} {a α β : Term} (h : Hd (n + 1) a (S ⬝ α ⬝ β)) : Rt (last a) α :=
  (ReloadFix.hd_two h).elim fun _ h => hd_last h.2

/-- A reserve-shaped term `S ⬝ Y ⬝ z` is computed in front of the visitor `V` only if `V` is on `Y`'s right
spine. -/
theorem no_front_copy {k : Nat} {F V Y z : Term} (h : Hd (k + 1) (F ⬝ V) (S ⬝ Y ⬝ z)) : Rt V Y :=
  hd_two_last h

/-- If `C ⬝ n` runs before the reader is touched, the receiver `α` of the reader carries `n`. -/
theorem prefix_first {k : Nat} {C n α β : Term} (h : Hd (k + 1) (C ⬝ n) (S ⬝ α ⬝ β)) : Rt n α :=
  hd_two_last h

/-- **The reserve is re-created at every return**: with `D = S ⬝ Y` the packet is `S ⬝ Y ⬝ zv q`. -/
theorem keep_front (Y q : Term) (r : List Term) :
    Hd 1 (on (S ⬝ cl ⬝ (S ⬝ Y) ⬝ zv q) r) (on (cl ⬝ zv q ⬝ (S ⬝ Y ⬝ zv q)) r) :=
  ReloadRun.front (S ⬝ Y) (zv q) r

/-- **A reserve-shaped first side is read as its store.** -/
theorem keep_first {Z Y z q : Term} {c : Nat} {b : Bool} (h : Lq Z c b (S ⬝ Y ⬝ z) q) {κ : Nat} {V : Term}
    (hV : Pk κ V) (r : List Term) : ∃ r', Hd (fq b + κ + 1) (on (q ⬝ V) r) (on (Y ⬝ V) r') := by
  obtain ⟨r₁, h1⟩ := h.first hV r
  have h2 : Hd 1 (S ⬝ Y ⬝ z ⬝ V) (on (Y ⬝ V) [z ⬝ V]) := .of_runH rfl
  exact ⟨_, h1.trans (over h2 r₁)⟩

end ReloadKeep
