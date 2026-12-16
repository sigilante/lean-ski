import Ski.Gluing
open Term

/-!
# Horn: the twin-order dilemma at the certificate level (Goal H, steps 2 and 3)

HORN 2 (`h` after `j`), PROVED: `horn2_same_source`.  Let the next template have the driver as its head variable
and the coupled slot `j` (hole-keeping context) as a bare item; let the next driver be refilled with no extra
layer (`ex drv' = 0`: the frame ends with a JUMP to `x (src drv')`); and let the frame start put every item
holding `x (src drv')` behind every item holding `x (src j)`.  If the frame test holds, `src j = src drv'`: the
coupled slot and the next driver are refilled from the same source.  (By `Gluing.glue`: the item that reaches
the head glues onto itself every item that was ahead of it, so slot `j`'s term, an item of the frame end, holds
`x (src drv')`; a slot term holds one variable.)  So in this configuration coupling is SELF-FEED: the slot that
the block grows is a copy of the value that drives it (`OrbitImage`'s doubling shape), not a transfer between two
independent counters.  Not covered: `ex drv' ≥ 1` (the head of the frame end is the context's head, not a jump),
templates whose slot `j` is not a bare item, and the order "`h` before `j`" (horn 3).
-/

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage.VarLaw (occ occ_ton occ_subst_of occ_itrT occ_trun occ_itrT_inv)
local infixl:100 " ⋆ " => Tm.app

theorem thd_subst_var (σ : Nat → Tm) : ∀ (t : Tm) (v : Nat), thd t = .x v → thd (RoundCert.subst σ t) = thd (σ v)
  | .x w, v, h => by cases h; rfl
  | .app f a, v, h => thd_subst_var σ f v h
  | .S, v, h | .K, v, h | .I, v, h => by cases h

theorem mem_targs_subst (σ : Nat → Tm) : ∀ (t : Tm) (y : Tm), y ∈ targs t → RoundCert.subst σ y ∈ targs (RoundCert.subst σ t)
  | .app f a, y, hy => by
    have hy' : y ∈ targs f ++ [a] := hy
    show RoundCert.subst σ y ∈ targs (RoundCert.subst σ f) ++ [RoundCert.subst σ a]
    rcases List.mem_append.1 hy' with h1 | h1
    · exact List.mem_append.2 (Or.inl (mem_targs_subst σ f y h1))
    · rw [List.mem_singleton.1 h1]; simp
  | .S, _, hy | .K, _, hy | .I, _, hy | .x _, _, hy => by cases hy

theorem mem_targs_ton {y h : Tm} : ∀ (l : List Tm), y ∈ targs h → y ∈ targs (ton h l)
  | [], hy => hy
  | a :: l, hy => mem_targs_ton l (by show y ∈ targs h ++ [a]; exact List.mem_append.2 (Or.inl hy))

/-- **Horn 2 at the certificate level: same source.**  Let the next template have the driver as its head
variable and the coupled slot `j` (hole-keeping context) as a bare item, let the next driver be refilled with no extra layer
(`ex drv' = 0`, so the frame ends with a JUMP to `x (src drv')`), and let the frame start put every item holding
`x (src drv')` behind every item holding `x (src j)`.  If the frame test holds, then `src j = src drv'`: the
coupled slot and the next driver are refilled from the SAME source. -/
theorem horn2_same_source (c : KCert) (p q : Phase) (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : thdS (c.frameStart p) = true) (hd : q.drv < c.k) (hhead : thd q.top = .x q.drv) (hex : p.exAt q.drv = 0)
    (j : Nat) (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs q.top) {L M : List Tm} (hLM : targs (c.frameStart p) = L ++ M)
    (hL : ∀ s ∈ L, occ (p.srcAt q.drv) s = false) (hM : ∀ s ∈ M, occ (p.srcAt j) s = false) :
    p.srcAt j = p.srcAt q.drv := by
  -- the frame end has head x (src drv')
  have hhd : thd (c.frameEnd p q) = .x (p.srcAt q.drv) := by
    show thd (ton (RoundCert.subst _ q.top) p.fpush) = _
    rw [StallLaw.thd_ton, thd_subst_var _ q.top q.drv hhead]
    simp only [subK, if_pos hd, hex]; rfl
  -- the start is S applied to L ++ M
  have e0 : c.frameStart p = ton .S (L ++ M) := by
    have := TwinLaw.eq_ton (c.frameStart p)
    rw [FirstArrival.thd_S hs, hLM] at this; exact this
  rw [e0] at hf
  -- slot j's term is an item of the frame end and holds x (src j)
  have hitem : MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j) ∈ targs (c.frameEnd p q) := by
    have := mem_targs_subst (subK c.k (fun j => MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) p.fz) q.top _ hjt
    simp only [RoundCert.subst, subK, if_pos hj] at this
    exact mem_targs_ton _ this
  have hoj : occ (p.srcAt j) (MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) = true :=
    occ_itrT _ _ _ hv (by simp [occ]) _
  have := Gluing.glue hL hM hf hhd _ hitem hoj
  have := occ_itrT_inv _ _ _ _ this
  simp only [occ, decide_eq_true_eq] at this
  exact this

end Dilemma
