import Ski.CBlockLaw2
open Term

/-!
# DriverPiece: heads trace to the start (seed of the general block-shape law; Goal H, towards (L) for any driver)

`heads`: every item of every reduct of `t`, and every argument subterm of an item, has the head of some argument
subterm of `t` (a wrap `b ⋆ c` has the head of `b`, an earlier item; `SelfCall.item_origin`).  `head_from_start`:
the head of a reduct is the head of `t` or of one of its argument subterms.  `driver_piece`: a block run from an
`S`-headed `ton D items` that ends with the variable `x d` at the head consumed a piece of the start headed by
`x d` — for a driver term `D` holding the only occurrence of `x d`, a piece of `D` whose leftmost leaf is `x d`.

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

end Dilemma
