import Ski.CBlockLaw2
open Term

/-!
# DriverPiece: heads trace to the start (seed of the general block-shape law; Goal H, towards (L) for any driver)

`heads`: every item of every reduct of `t`, and every argument subterm of an item, has the head of some argument
subterm of `t` (a wrap `b ⋆ c` has the head of `b`, an earlier item; `SelfCall.item_origin`).  `head_from_start`:
the head of a reduct is the head of `t` or of one of its argument subterms.  `driver_piece`: a block run from an
`S`-headed `ton D items` that ends with the variable `x d` at the head consumed a piece of the start headed by
`x d`; `driver_piece_of`: if `x d` occurs in no item of the start, that argument subterm is a piece of the driver's
term `D` itself (one whose leftmost leaf is `x d`).  "Consumed" is narrative: the theorems assert existence and
head-equality, not that the piece reached the head during the run.

This is a seed, not a law: for the `S (S [·]) S` driver the piece is `S x d` and the block shape follows by
computation (`Ski/CBlockLaw2.lean`).  For a general `NonDeg` driver context the law would need to follow the
driver piece through the run (one-way flow, `Dilemma.TrkA`) and show what the block can write before it is
consumed.  Not done.  Nothing about universality.
-/
namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open SelfCall (ArgSub Desc Origin item_origin)
open OrbitImage.VarLaw (occ)
local infixl:100 " ⋆ " => Tm.app

/-- **Heads come from the start.**  Every item of every reduct of `t` (and every argument subterm of an item) has
the head of some argument subterm of `t`. -/
theorem heads (t : Tm) : ∀ (n : Nat) (u : Tm), trun n t = some u → ∀ y, Desc y u →
    ∃ x, ArgSub x t ∧ thd x = thd y := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro u hu y hy
    rcases item_origin t n u hu y hy with h1 | ⟨m, hm, v, hv, b, c, e, hb, _⟩
    · exact ⟨y, h1, rfl⟩
    · subst e
      obtain ⟨x, hx, hx'⟩ := ih m hm v hv b (Or.inl hb)
      exact ⟨x, hx, hx'⟩

/-- **The head of a reduct is the head of the start or of one of its argument subterms.** -/
theorem head_from_start {t : Tm} {n : Nat} {u : Tm} (h : trun n t = some u) :
    thd u = thd t ∨ ∃ x, ArgSub x t ∧ thd x = thd u := by
  cases n with
  | zero => simp only [trun, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | succ n =>
    obtain ⟨u', hu', hs, hst⟩ := TwinLaw.trun_last n h
    obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs hst
    have hd := (TwinLaw.step_items hs ht hst).1
    have ha : a ∈ targs u' := by rw [ht]; simp
    obtain ⟨x, hx, hx'⟩ := heads t n u' hu' a (Or.inl ha)
    exact Or.inr ⟨x, hx, by rw [hx', hd]⟩

/-- **The driver piece** (seed of the general block-shape law).  If a block run from `ton D items` with head `S`
ends with the variable `x d` at the head, then some argument subterm of the start has head `x d`: a piece of
the driver's own term `D` whose leftmost leaf is `x d`, or a piece of an item holding `x d`.  So a block whose
only occurrence of `x d` is inside `D` can end only by consuming a piece of `D` headed by `x d`. -/
theorem driver_piece {D : Tm} {items : List Tm} {n : Nat} {u : Tm} {d : Nat}
    (hs : thdS (ton D items) = true) (h : trun n (ton D items) = some u) (hu : thd u = .x d) :
    ∃ x, ArgSub x (ton D items) ∧ thd x = .x d := by
  rcases head_from_start h with h1 | ⟨x, hx, hx'⟩
  · rw [FirstArrival.thd_S hs] at h1; rw [h1] at hu; cases hu
  · exact ⟨x, hx, by rw [hx', hu]⟩

theorem argSub_ton_cases {x : Tm} : ∀ (l : List Tm) (h : Tm), ArgSub x (ton h l) →
    ArgSub x h ∨ x ∈ l ∨ ∃ y ∈ l, ArgSub x y
  | [], h, hx => Or.inl hx
  | a :: l, h, hx => by
    rcases argSub_ton_cases l (h ⋆ a) hx with h1 | h1 | ⟨y, hy, h1⟩
    · rcases SelfCall.argSub_app_inv h1 with h2 | h2 | h2
      · exact Or.inr (Or.inl (by rw [h2]; simp))
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨a, by simp, h2⟩)
    · exact Or.inr (Or.inl (by simp [h1]))
    · exact Or.inr (Or.inr ⟨y, by simp [hy], h1⟩)

theorem occ_of_argSub {j : Nat} {x y : Tm} (h : ArgSub x y) (hx : occ j x = true) : occ j y = true := by
  induction h with
  | arg f a => exact OrbitImage.VarLaw.occ_app.2 (Or.inr hx)
  | left a _ ih => exact OrbitImage.VarLaw.occ_app.2 (Or.inl (ih hx))
  | right f _ ih => exact OrbitImage.VarLaw.occ_app.2 (Or.inr (ih hx))

/-- **The driver piece, formally.**  If `x d` occurs in no item of the start, the argument subterm with head
`x d` is a piece of the driver's term `D` itself. -/
theorem driver_piece_of (D : Tm) {items : List Tm} {n : Nat} {u : Tm} {d : Nat}
    (hs : thdS (ton D items) = true) (hfree : ∀ y ∈ items, occ d y = false)
    (h : trun n (ton D items) = some u) (hu : thd u = .x d) : ∃ x, ArgSub x D ∧ thd x = .x d := by
  obtain ⟨x, hx, hxd⟩ := driver_piece hs h hu
  have hox : occ d x = true := occ_of_thd_var x d hxd
  rcases argSub_ton_cases items D hx with h1 | h1 | ⟨y, hy, h1⟩
  · exact ⟨x, h1, hxd⟩
  · rw [hfree x h1] at hox; cases hox
  · have := occ_of_argSub h1 hox; rw [hfree y hy] at this; cases this

end Dilemma
