import Ski.SelfCall
open Term

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage.VarLaw (occ)
open SelfCall (ArgSub Desc Origin item_origin sz)

local infixl:100 " ⋆ " => Tm.app

/-! ## Step 0: birth adjacency -/

/-- Every argument subterm of `t` is an item of `t` or an argument subterm of an item. -/
theorem argSub_desc : ∀ {x t : Tm}, ArgSub x t → Desc x t
  | _, .app f a, .arg _ _ => Or.inl (by simp [targs])
  | x, .app f a, .right _ h => Or.inr ⟨a, by simp [targs], h⟩
  | x, .app f a, .left _ h => by
    rcases argSub_desc h with h1 | ⟨y, hy, h1⟩
    · exact Or.inl (by simp [targs, h1])
    · exact Or.inr ⟨y, by simp [targs, hy], h1⟩

/-- **Wrap origin.**  An argument subterm of a reduct of `t` that is not an argument subterm of `t` is a wrap
`b ⋆ c` of two items of an earlier reduct. -/
theorem wrap_origin {t : Tm} {n : Nat} {u x : Tm} (h : trun n t = some u) (hx : ArgSub x u)
    (hn : ¬ ArgSub x t) : ∃ m, m < n ∧ ∃ u', trun m t = some u' ∧ ∃ b c, x = b ⋆ c ∧ b ∈ targs u' ∧ c ∈ targs u' := by
  rcases item_origin t n u h x (argSub_desc hx) with h1 | h1
  · exact absurd h1 hn
  · exact h1

/-- Decidable argument-subterm test. -/
def subB (x : Tm) : Tm → Bool
  | .app f a => decide (a = x) || subB x f || subB x a
  | _ => false

theorem subB_of_argSub {x t : Tm} (h : ArgSub x t) : subB x t = true := by
  induction h with
  | arg f a => simp [subB]
  | left a _ ih => simp [subB, ih]
  | right f _ ih => simp [subB, ih]

theorem not_argSub_of_subB {x t : Tm} (h : subB x t = false) : ¬ ArgSub x t :=
  fun ha => by rw [subB_of_argSub ha] at h; cases h

/-- `x j` occurs in `t` at an argument position (as the right child of some node). -/
def occArg (j : Nat) : Tm → Bool
  | .app f a => decide (a = .x j) || occArg j f || occArg j a
  | _ => false

theorem argSub_subst {j : Nat} (σ : Nat → Tm) : ∀ {t : Tm}, occArg j t = true → ArgSub (σ j) (RoundCert.subst σ t)
  | .app f a, h => by
    have h' : (decide (a = .x j) || occArg j f || occArg j a) = true := h
    rcases Bool.or_eq_true_iff.1 h' with h2 | h2
    · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
      · rw [decide_eq_true_eq] at h3; rw [h3]; exact .arg _ _
      · exact .left _ (argSub_subst σ h3)
    · exact .right _ (argSub_subst σ h2)
  | .S, h | .K, h | .I, h | .x _, h => by cases h

theorem argSub_ton {x h : Tm} : ∀ (l : List Tm), ArgSub x h → ArgSub x (ton h l)
  | [], hx => hx
  | a :: l, hx => argSub_ton l (.left a hx)

/-- The written slot term of a block. -/
def wrTerm (c : KCert) (p : Phase) (j : Nat) : Tm := MultiCert.itrT (c.cx j) (.x j) (p.wrAt j)

/-- **Birth adjacency.**  In a phase whose block test holds, if `x j` stands at an argument position of the
template and the written term of slot `j` is not an argument subterm of the block start, then that term was
BORN as a wrap `b ⋆ c` at some step of the block run, `b` and `c` being adjacent items then (by `twin_pair`): the
layer function `b` and the slot's previous content `c` stood at indices 1, 2 of an `S`-headed state. -/
theorem birth (c : KCert) (p : Phase) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) (j : Nat)
    (hj : j < c.k) (ho : occArg j p.top = true) (hn : subB (wrTerm c p j) (c.blockStart p) = false) :
    ∃ m, m < p.blockLen ∧ ∃ u', trun m (c.blockStart p) = some u' ∧
      ∃ b d, wrTerm c p j = b ⋆ d ∧ b ∈ targs u' ∧ d ∈ targs u' := by
  have hx : ArgSub (wrTerm c p j) (c.blockEnd p) := by
    have := argSub_subst (j := j) (subK c.k (fun j => MultiCert.itrT (c.cx j) (.x j) (p.wrAt j)) p.zn) ho
    simp only [subK, if_pos hj] at this
    exact argSub_ton _ this
  exact wrap_origin hb hx (not_argSub_of_subB hn)

/-! ### The coupled block `CBlock.cb` -/

theorem cb_occArg : occArg 1 OrbitImage.CBlock.phA.top = true := by decide
theorem cb_not_sub : subB (wrTerm OrbitImage.CBlock.cb OrbitImage.CBlock.phA 1)
    (OrbitImage.CBlock.cb.blockStart OrbitImage.CBlock.phA) = false := by decide
theorem cb_wr : wrTerm OrbitImage.CBlock.cb OrbitImage.CBlock.phA 1 = .S ⋆ .x 1 := by decide

/-- The written term `S x1` is born at step 1, from `S x0 ; S ; x1` → `x0 ; x1 ; S x1`: `b = S`, `c = x1`. -/
theorem cb_birth : (trun 1 (OrbitImage.CBlock.cb.blockStart OrbitImage.CBlock.phA)).map targs =
    some [.x 0, .x 1, .S ⋆ .x 1, .x 2] := by decide

/-- **The residue**: at the block end two items carry `x1`, the written slot `S x1` and the merged twin
`x1 (S x1)`. -/
theorem cb_residue : (targs (OrbitImage.CBlock.cb.blockEnd OrbitImage.CBlock.phA)).map (occ 1) =
    [true, true, false] := by decide
theorem cb_start_one : (targs (OrbitImage.CBlock.cb.blockStart OrbitImage.CBlock.phA)).map (occ 1) =
    [false, false, true, false] := by decide

end Dilemma
