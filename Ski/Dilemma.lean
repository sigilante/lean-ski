import Ski.SelfCall
import Ski.OneLoop
open Term

/-!
# Dilemma: the mechanics of the twin-order dilemma (Goal H, steps 0 to 2)

STEP 0, birth of a written layer: `wrap_origin`, `birth`; on `CBlock.cb`: `cb_birth`, `cb_residue`.
STEP 1, the refill window: `window`, `refill_window`; instances `fs15_src`, `fs21_src`, `of21_items`.
STEP 2, one-way flow: `move` (an index `k ≥ 3` goes to `k − 1 + |targs a|`), `forward_atom` (item count),
`atom_step` (an atom-headed step copies item 2 to the front and merges item 1 onto it), `nonatom_step` (nothing
moves forward), `TrkA`/`trkA_forward` (a tracked index moves forward by at most the number of atom-headed steps),
`head_of_step`, `first_consumed`.  The laws at the certificate level are in `Ski/Horn.lean`; the gluing law in
`Ski/Gluing.lean`; the control in `Ski/GluingK.lean`.
-/

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage.VarLaw (occ occ_ton occ_subst_of occ_itrT occ_trun)
open FifthArg (chain lf Start)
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

/-- **Birth of a written layer.**  In a phase whose block test holds, if `x j` stands at an argument position of
the template and the written term of slot `j` is not an argument subterm of the block start, then that term is
a wrap `b ⋆ d` of two items `b`, `d` of ONE earlier reduct of the block run.  (By `TwinLaw.step_items` the two
were in fact the items at indices 1, 2 of an `S`-headed state and the wrap was born at the next step, but
`Origin` does not record that.  `d` is the slot's previous content only when the context has the shape
`L ⋆ [·]`, as `S [·]` in `CBlock.cb`; for `S (S [·]) S` the top node splits as `(S (S y)) ⋆ S`.) -/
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


/-! ## Step 1: the refill window -/

theorem occ_ton_inv (i : Nat) : ∀ (l : List Tm) (t : Tm), occ i (ton t l) = true → occ i t = true ∨ ∃ y ∈ l, occ i y = true
  | [], t, h => Or.inl h
  | a :: l, t, h => by
    rcases occ_ton_inv i l (t ⋆ a) h with h1 | ⟨y, hy, h1⟩
    · rcases OrbitImage.VarLaw.occ_app.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨a, by simp, h2⟩
    · exact Or.inr ⟨y, by simp [hy], h1⟩

/-- **The refill window.**  Let the frame start of a phase be `h i0 i1 i2 i3 rest…` with none of `h i0`, `i1`,
`i2` a chain and `i3`, if an atom, occurring in none of them (`Start`), and let the frame test hold.  Then the
frame end is the run of the window `h i0 i1 i2` with `i3, rest…` standing behind it UNTOUCHED, and every
variable occurring in the frame end occurs in that run (hence in the window, `occ_trun`) or in `i3, rest…`. -/
theorem window {c : KCert} {p q : Phase} {h i0 i1 i2 i3 : Tm} {rest : List Tm}
    (hfs : c.frameStart p = ton (h ⋆ i0 ⋆ i1 ⋆ i2 ⋆ i3) rest) (hst : Start (h ⋆ i0) i1 i2 i3)
    (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q)) :
    ∃ u₀, trun p.frameLen (h ⋆ i0 ⋆ i1 ⋆ i2) = some u₀ ∧ c.frameEnd p q = ton u₀ (i3 :: rest) ∧
      ∀ l, occ l (c.frameEnd p q) = true → occ l u₀ = true ∨ ∃ y ∈ i3 :: rest, occ l y = true := by
  rw [hfs] at hf
  obtain ⟨u₀, h0, e⟩ := InputBlind.input_unused hst rest hf
  refine ⟨u₀, h0, e, fun l ho => ?_⟩
  rw [e] at ho
  exact occ_ton_inv l _ _ ho

/-- The source of the next driver occurs in the frame end when the next driver is live with a hole-keeping
context (as in `OrbitLaw.src_live`). -/
theorem src_occ_frameEnd (c : KCert) (p q : Phase) (hd : q.drv < c.k) (hl : occ q.drv q.top = true)
    (hv : OrbitImage.hasVar (c.cx q.drv) = true) : occ (p.srcAt q.drv) (c.frameEnd p q) = true := by
  apply occ_ton
  apply occ_subst_of _ _ _ q.drv hl
  simp only [subK, if_pos hd]
  exact occ_itrT _ _ _ hv (by simp [occ]) _

/-- **Where the refill comes from.**  Under the hypotheses of `window`, the source variable of the next driver
(live, `hasVar` context) occurs in the window `h i0 i1 i2`, or in one of the untouched items `i3, rest…`.  The
second disjunct is NOT excluded here: a next-template item may be an old item carried over. -/
theorem refill_window {c : KCert} {p q : Phase} {h i0 i1 i2 i3 : Tm} {rest : List Tm}
    (hfs : c.frameStart p = ton (h ⋆ i0 ⋆ i1 ⋆ i2 ⋆ i3) rest) (hst : Start (h ⋆ i0) i1 i2 i3)
    (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q)) (hd : q.drv < c.k)
    (hl : occ q.drv q.top = true) (hv : OrbitImage.hasVar (c.cx q.drv) = true) :
    occ (p.srcAt q.drv) (h ⋆ i0 ⋆ i1 ⋆ i2) = true ∨ ∃ y ∈ i3 :: rest, occ (p.srcAt q.drv) y = true := by
  obtain ⟨u₀, h0, _, hocc⟩ := window hfs hst hf
  rcases hocc _ (src_occ_frameEnd c p q hd hl hv) with h1 | h1
  · exact Or.inl (occ_trun _ h0 h1)
  · exact Or.inr h1

/-! ### Instances -/

/-- `c15`: the frame start is `S (S S) (S S) x1 W` with the first two items chains, so the window law does not
apply; the source `x1` of the next driver is item 2 all the same. -/
theorem fs15_src : (targs (KCert.frameStart Ex15.c15 (Ex15.c15.ph 0)))[2]? = some (.x 1) ∧
    (Ex15.c15.ph 0).srcAt (Ex15.c15.ph 1).drv = 1 := by decide

/-- `c21` as an `MCert` (so `window`, a `KCert` statement, does not literally apply): both frame starts are `Start`
terms (`OneLoop.start21a`, `start21b`) and the counter `x0`,
the source of the next driver, is item 2 of the window. -/
theorem fs21_src : (targs OneLoop.fs21a)[2]? = some (.x 0) ∧ (targs OneLoop.fs21b)[2]? = some OneLoop.Wt ∧
    occ 0 OneLoop.Wt = true := by decide


/-! ## Step 2: one-way flow -/

/-- **Where an item goes in one step.**  Under a step on items `a :: b :: c :: R`, the item at index `k ≥ 3` is at
index `k - 1 + |targs a|` afterwards: it moves FORWARD, by exactly one, iff `a` is an atom; otherwise it stays or
moves back.  (The items `b`, `c` become `c`, `b ⋆ c` at indices `|targs a|`, `|targs a| + 1`: `TwinLaw.step_items`,
not part of this statement.) -/
theorem move {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (k : Nat) (hk : 3 ≤ k) :
    (targs t₁)[k - 1 + (targs a).length]? = (targs t)[k]? := by
  rw [(TwinLaw.step_items hs ht h).2, TwinLaw.get_step hk, ht]

theorem targs_nil_iff : ∀ a : Tm, targs a = [] ↔ (a = .S ∨ a = .K ∨ a = .I ∨ ∃ i, a = .x i)
  | .S => by simp [targs]
  | .K => by simp [targs]
  | .I => by simp [targs]
  | .x i => by simp [targs]
  | .app f x => by simp [targs]

/-- The item count after a step: `|targs t₁| + 1 = |targs t| + |targs a|`.  (So the list shrinks by one iff `a` is an
atom; with `move` this is why an item moves forward only under an atom.) -/
theorem forward_atom {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : (targs t₁).length + 1 = (targs t).length + (targs a).length := by
  rw [(TwinLaw.step_items hs ht h).2, ht]; simp; omega

/-- Tracking with a count of the steps whose first item is an atom (`targs a = []`). -/
inductive TrkA : Tm → Nat → Tm → Nat → Nat → Prop
  | refl (t : Tm) (j : Nat) : TrkA t j t j 0
  | step {t t₁ u a b c : Tm} {R : List Tm} {j j' s : Nat} :
      thdS t = true → targs t = a :: b :: c :: R → tstep t = some t₁ → 3 ≤ j →
      TrkA t₁ (j - 1 + (targs a).length) u j' s → TrkA t j u j' (s + (if (targs a).length = 0 then 1 else 0))

/-- **One-way flow.**  A tracked INDEX (the item at it while in range, by `move`) moves forward by at most the number
of atom-headed steps: `j ≤ j' + s`. -/
theorem trkA_forward : ∀ {t j u j' s}, TrkA t j u j' s → j ≤ j' + s
  | _, _, _, _, _, .refl _ _ => by omega
  | _, _, _, _, _, .step (a := a) _ _ _ _ k => by
    have ih := trkA_forward k
    split <;> omega

/-- **The jump.**  After a step the head is the head of the consumed first item: a variable at the head of the
result means the first item was headed by that variable. -/
theorem head_of_step {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : thd t₁ = thd a := (TwinLaw.step_items hs ht h).1

/-- **An atom-headed step merges the item at index 1 and advances the item at index 2.**  Under a step whose first
item is an atom, the item `b` at index 1 becomes the composite `b ⋆ c` at index 1, the item `c` at index 2 moves to
index 0, and every item at index `k ≥ 3` moves to `k - 1`. -/
theorem atom_step {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (ha : targs a = []) : targs t₁ = c :: (b ⋆ c) :: R := by
  rw [(TwinLaw.step_items hs ht h).2, ha]; rfl

/-- **A non-atom step moves nothing forward**: every item at index `k ≥ 3` is at index `≥ k` afterwards. -/
theorem nonatom_step {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (ha : targs a ≠ []) (k : Nat) (hk : 3 ≤ k) :
    ∃ k', k ≤ k' ∧ (targs t₁)[k']? = (targs t)[k]? := by
  refine ⟨k - 1 + (targs a).length, ?_, move hs ht h k hk⟩
  have : 0 < (targs a).length := List.length_pos_iff.2 ha
  omega

/-- After a step the head is the head of the first item (`head_of_step` without the three-item hypothesis).  Gloss:
if the run goes on the first item is consumed; a variable-headed first item ends the run under `trun` (the jump). -/
theorem first_consumed {t t₁ : Tm} {a : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: R)
    (h : tstep t = some t₁) : thd t₁ = thd a := by
  obtain ⟨a', b, c, R', ht'⟩ := UnitLaw.three_items hs h
  rw [ht'] at ht; cases ht
  exact (TwinLaw.step_items hs ht' h).1

/-- `ofMulti Ex21.c21`, a genuine `KCert`: the frame start of phase 0 has four items; the first three are not
chains, the fourth is the leaf `x2`, which occurs in none of them. -/
theorem of21_items : (targs (KCert.frameStart (ofMulti Ex21.c21) ((ofMulti Ex21.c21).ph 0))).length = 4 ∧
    ((targs (KCert.frameStart (ofMulti Ex21.c21) ((ofMulti Ex21.c21).ph 0))).take 3).map chain = [false, false, false] ∧
    (targs (KCert.frameStart (ofMulti Ex21.c21) ((ofMulti Ex21.c21).ph 0)))[3]? = some (.x 2) := by decide

end Dilemma
