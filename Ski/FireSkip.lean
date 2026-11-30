import Ski.S10Frame
import Ski.S10Closure
import Ski.Fuel
open Term HnfS

/-!
# The F-skip continuation is silent and eternal (an instance of S10's Loop)

Note: `notes/UNIV-N2-SKIP.md` (universality plan, item N2, rung R3).

The term `S F S S S` fires at head step 0.  Its head reduct `F S (S S) S` has the frame
`[tw8, tw8, S, S S, S]`.  This module proves that every frame `[tw8, tw8, S, V] ++ R` is silent
(never seats `F`) and eternal, for every term `V` and every list `R`; so `Fire_F` is not closed
under head steps, and no predicate invariant under head steps (such as "the value in a model of
the S-law lies in a set") agrees with `Fire_F` on pure S-terms.

The run is a binary counter.  With `D = tw8 S`:
`P 0 = D`, `A k = S (P k)`, `G k = A k (S (A k))`, `P (k+1) = S (A k) (G k)`.
A revolution frame is `[tw7, S, X, c] ++ deposit`, and `X` is `G j₁ (G j₂ (⋯ (G jₘ B)))` with
`B = P k` or `B = A k` (`St.term`).  One revolution (`trans`) takes `X` to `next X`:
* `G j Y  ↦ G 0 (G 1 (⋯ (G (j-1) Y)))`   in `9 + 2j` steps;
* `A k    ↦ G 0 (⋯ (G (k-1) (P (k+1))))` in `9 + 2k` steps;
* `P k    ↦ G 0 (⋯ (G (k-1) (A k)))`     in `8 + 2k` steps;
and it pops only the window and `c`; everything below `c` is a tail of a `Quiet` segment.

* `rev`: the 8 steps from `[tw7, S, X, c]`, for every `X` and `c`.
* `chain`: `args (P j) ++ [u]` reaches `[tw7, S, Gs j u] ++ ws j u` in `2j` quiet steps.
* `trans`: one revolution, for every state and every `c`.
* `skip_silent_eternal`: `[tw8, tw8, S, V] ++ R` is silent and eternal (Loop).
* `witness_fires`, `witness_step`, `witness_silent`: `S F S S S` fires at step 0, its head step
  gives `F S (S S) S`, and that frame is silent.
* `not_step_invariant`: no predicate invariant under pure-S head steps agrees with `Fire_F` on pure
  S-terms.
* `no_fold_recognizer`: no set of blocks recognizes `Fire_F` through `HnfS.fold` (the S1
  38-block route is closed).
-/

namespace FireSkip
open S10

/-! ## The terms -/

/-- `D = tw8 S`, the term whose frame `[tw7, S]` opens every revolution. -/
def D : Term := tw 8 ⬝ S

/-- `P 0 = D`, `P (k+1) = S (A k) (G k)` with `A k = S (P k)`, `G k = A k (S (A k))`. -/
def P : Nat → Term
  | 0 => D
  | k + 1 => S ⬝ (S ⬝ P k) ⬝ ((S ⬝ P k) ⬝ (S ⬝ (S ⬝ P k)))

def A (k : Nat) : Term := S ⬝ P k
def G (k : Nat) : Term := A k ⬝ (S ⬝ A k)

theorem P_succ (k : Nat) : P (k + 1) = S ⬝ A k ⬝ G k := rfl

/-- The revolution terms of `X`: `b₀ = S`, `b₁ = X`, `b_{k+1} = b_{k-1} b_k`. -/
def b2 (X : Term) : Term := S ⬝ X
def b3 (X : Term) : Term := X ⬝ b2 X
def b4 (X : Term) : Term := b2 X ⬝ b3 X
def b5 (X : Term) : Term := b3 X ⬝ b4 X
def b6 (X : Term) : Term := b4 X ⬝ b5 X
def b7 (X : Term) : Term := b5 X ⬝ b6 X
def b8 (X : Term) : Term := b6 X ⬝ b7 X

/-- `Gs j u = G 0 (G 1 (⋯ (G (j-1) u)))`. -/
def Gs : Nat → Term → Term
  | 0, u => u
  | j + 1, u => Gs j (G j ⬝ u)

/-- The deposit of `chain j u`. -/
def ws : Nat → Term → List Term
  | 0, _ => []
  | j + 1, u => ws j (G j ⬝ u) ++ [u ⬝ (G j ⬝ u)]

/-! ## Seats are never `F` -/

theorem tw_ne_F_2 : tw 2 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_3 : tw 3 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_4 : tw 4 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_5 : tw 5 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_6 : tw 6 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_7 : tw 7 ≠ F := ne_F_of_isF rfl
theorem tw_ne_F_8 : tw 8 ≠ F := ne_F_of_isF rfl
theorem S_ne_F : S ≠ F := ne_F_of_isF rfl

theorem P_ne_F : ∀ j, P j ≠ F
  | 0 => ne_F_of_isF rfl
  | 1 => ne_F_of_isF rfl
  | _ + 2 => ne_F_of_isF rfl

theorem A_ne_F (j : Nat) : A j ≠ F := ne_F_of_isF rfl

/-- The eighth seat of a revolution, `X b2 b4 b6`, is never `F`, whatever `X` is. -/
theorem b7_ne_F (X : Term) : b7 X ≠ F := ne_F_of_isF rfl

/-! ## Quiet-segment plumbing -/

theorem qapp {n : Nat} {a b : List Term} (h : Quiet n a b) (r : List Term) :
    Quiet n (a ++ r) (b ++ r) := by
  intro R
  have := h (r ++ R)
  simpa only [List.append_assoc] using this

theorem qseq {n m : Nat} {a b c : List Term} (h₁ : Quiet n a b) (h₂ : Quiet m b c) :
    Quiet (n + m) a c := by
  have h₁' : Quiet n a (b ++ []) := by simpa using h₁
  simpa using Quiet.trans h₁' h₂

theorem qcast {n n' : Nat} {a a' b b' : List Term} (h : Quiet n a b) (hn : n = n')
    (ha : a = a') (hb : b = b') : Quiet n' a' b' := by
  subst hn ha hb; exact h

/-- One step with a non-`F` seat. -/
theorem quiet1 {x : Term} (hx : x ≠ F) (y z : Term) (r : List Term) :
    Quiet 1 (x :: y :: z :: r) (args x ++ z :: (y ⬝ z) :: r) := by
  refine Quiet.of_nil rfl ?_
  intro k hk l' hl'
  have : k = 0 := by omega
  subst this
  simp only [frun, Option.some.injEq] at hl'
  subst hl'
  simp only [seat, ne_eq, Option.some.injEq]
  exact hx

theorem args_app (f x : Term) : args (f ⬝ x) = args f ++ [x] := rfl

/-! ## One revolution opens in 8 steps -/

theorem rev7 (X : Term) : Quiet 7 [tw 7, S, X] [b7 X, b8 X] :=
  Quiet.of_qrun rfl

/-- `[tw7, S, X, c] ↦ args X ++ [b2, b4, b6, c, b8 c]` in 8 quiet steps, for every `X`, `c`. -/
theorem rev (X c : Term) :
    Quiet 8 [tw 7, S, X, c] (args X ++ [b2 X, b4 X, b6 X, c, b8 X ⬝ c]) := by
  have h1 : Quiet 7 ([tw 7, S, X] ++ [c]) ([b7 X, b8 X] ++ [c]) := qapp (rev7 X) [c]
  have h2 := quiet1 (b7_ne_F X) (b8 X) c []
  refine qcast (qseq h1 h2) rfl rfl ?_
  simp [args_app, b7, b5, b3, List.append_assoc]

/-! ## The descent through `P j` -/

theorem chain : ∀ (j : Nat) (u : Term),
    Quiet (2 * j) (args (P j) ++ [u]) ([tw 7, S, Gs j u] ++ ws j u)
  | 0, u => qcast (Quiet.refl _) rfl rfl (by simp [Gs, ws]; rfl)
  | j + 1, u => by
    have s1 : Quiet 1 [A j, G j, u] (args (A j) ++ [u, G j ⬝ u]) := quiet1 (A_ne_F j) _ _ []
    have s2 : Quiet 1 [P j, u, G j ⬝ u] (args (P j) ++ [G j ⬝ u, u ⬝ (G j ⬝ u)]) :=
      quiet1 (P_ne_F j) _ _ []
    have ih : Quiet (2 * j) (args (P j) ++ [G j ⬝ u, u ⬝ (G j ⬝ u)])
        ([tw 7, S, Gs j (G j ⬝ u)] ++ ws j (G j ⬝ u) ++ [u ⬝ (G j ⬝ u)]) :=
      qcast (qapp (chain j (G j ⬝ u)) [u ⬝ (G j ⬝ u)]) rfl (by simp [List.append_assoc]) rfl
    have := qseq (qseq s1 s2) ih
    refine qcast this (by omega) rfl ?_
    simp [Gs, ws]

/-! ## States and one revolution -/

/-- Revolution states: `X = G j₁ (⋯ (G jₘ B))`, `B = P k` or `A k`. -/
inductive St
  | p (k : Nat)
  | a (k : Nat)
  | g (j : Nat) (s : St)

def St.term : St → Term
  | .p k => P k
  | .a k => A k
  | .g j s => G j ⬝ s.term

/-- `gsSt j s` represents `Gs j s.term`. -/
def gsSt : Nat → St → St
  | 0, s => s
  | j + 1, s => gsSt j (.g j s)

theorem gsSt_term : ∀ (j : Nat) (s : St), (gsSt j s).term = Gs j s.term
  | 0, _ => rfl
  | j + 1, s => by simp only [gsSt, Gs]; rw [gsSt_term j (.g j s)]; rfl

/-- The counter: the state of the next revolution. -/
def next : St → St
  | .p k => gsSt k (.a k)
  | .a k => gsSt k (.p (k + 1))
  | .g j s => gsSt j s

/-- Steps of one revolution. -/
def gap : St → Nat
  | .p k => 8 + 2 * k
  | .a k => 9 + 2 * k
  | .g j _ => 9 + 2 * j

/-- What follows `[tw7, S, X']` after one revolution (its head is the next `c`). -/
def tl : St → Term → List Term
  | .p k, c => let X := P k
      ws k (b2 X) ++ [b4 X, b6 X, c, b8 X ⬝ c]
  | .a k, c => let X := A k
      ws k (b4 X) ++ [b2 X ⬝ b4 X, b6 X, c, b8 X ⬝ c]
  | .g j s, c => let X := G j ⬝ s.term
      ws j s.term ++ [(S ⬝ A j) ⬝ s.term, b2 X, b4 X, b6 X, c, b8 X ⬝ c]

theorem b2_P (k : Nat) : b2 (P k) = A k := rfl
theorem b4_A (k : Nat) : b4 (A k) = P (k + 1) := rfl

/-- **One revolution**, for every state and every `c`. -/
theorem trans : ∀ (s : St) (c : Term),
    Quiet (gap s) [tw 7, S, s.term, c] ([tw 7, S, (next s).term] ++ tl s c)
  | .p k, c => by
    have h1 := rev (P k) c
    have h2 := qapp (chain k (b2 (P k))) [b4 (P k), b6 (P k), c, b8 (P k) ⬝ c]
    have := qseq h1 (qcast h2 rfl (by simp [List.append_assoc]) rfl)
    refine qcast this (by simp [gap] <;> omega) rfl ?_
    simp only [next, gsSt_term, St.term, tl, List.append_assoc, b2_P]
    try rfl
  | .a k, c => by
    have h1 := rev (A k) c
    have h2 := quiet1 (P_ne_F k) (b2 (A k)) (b4 (A k)) [b6 (A k), c, b8 (A k) ⬝ c]
    have h3 := qapp (chain k (b4 (A k))) [b2 (A k) ⬝ b4 (A k), b6 (A k), c, b8 (A k) ⬝ c]
    have := qseq (qseq h1 h2) (qcast h3 rfl (by simp [List.append_assoc]) rfl)
    refine qcast this (by simp [gap] <;> omega) rfl ?_
    simp only [next, gsSt_term, St.term, tl, List.append_assoc, b4_A]
    try rfl
  | .g j s, c => by
    let X := G j ⬝ s.term
    have h1 := rev X c
    have h2 := quiet1 (P_ne_F j) (S ⬝ A j) s.term [b2 X, b4 X, b6 X, c, b8 X ⬝ c]
    have h3 := qapp (chain j s.term) [(S ⬝ A j) ⬝ s.term, b2 X, b4 X, b6 X, c, b8 X ⬝ c]
    have := qseq (qseq h1 h2) (qcast h3 rfl (by simp [List.append_assoc]) rfl)
    refine qcast this (by simp [gap] <;> omega) rfl ?_
    simp only [next, gsSt_term, tl, List.append_assoc]
    try rfl

theorem tl_ne_nil (s : St) (c : Term) : tl s c ≠ [] := by
  cases s <;> simp [tl]

theorem gap_pos (s : St) : 1 ≤ gap s := by
  cases s <;> simp [gap] <;> omega

/-! ## The run and Loop -/

/-- The state and fourth entry at revolution `i`, from `[tw7, S, D, V]`. -/
def seq (V : Term) : Nat → St × Term
  | 0 => (.p 0, V)
  | i + 1 => (next (seq V i).1, (tl (seq V i).1 (seq V i).2).headD S)

/-- The revolution frame `κ(i) = [tw7, S, X_i, c_i]`. -/
def cfg (V : Term) (i : Nat) : List Term :=
  [tw 7, S, (seq V i).1.term, (seq V i).2]

theorem cfg_step (V : Term) (i : Nat) :
    QuietD (gap (seq V i).1 - 1 + 1) (cfg V i) (cfg V (i + 1)) := by
  rcases h : seq V i with ⟨s, c⟩
  have ht := trans s c
  have hne := tl_ne_nil s c
  obtain ⟨d, J, hdJ⟩ : ∃ d J, tl s c = d :: J := by
    cases e : tl s c with
    | nil => exact absurd e hne
    | cons d J => exact ⟨d, J, rfl⟩
  refine ⟨J, ?_⟩
  have hg : gap s - 1 + 1 = gap s := by have := gap_pos s; omega
  refine qcast ht hg.symm (by simp [cfg, h]) ?_
  simp [cfg, seq, h, hdJ]

/-- **The F-skip continuation is silent and eternal**, for every `V` and every tail `R`. -/
theorem skip_silent_eternal (V : Term) (R : List Term) :
    Silent ([tw 8, tw 8, S, V] ++ R) ∧ Eternal ([tw 8, tw 8, S, V] ++ R) := by
  have hl := loop_silent_eternal (cfg V) (fun i => gap (seq V i).1 - 1) (cfg_step V)
  have h0 : Quiet 1 [tw 8, tw 8, S, V] (cfg V 0) := quiet1 tw_ne_F_8 (tw 8) S [V]
  exact silent_eternal_append R (Quiet.silent_eternal h0 hl)

/-- After revolution 0 the run is the run of the `V`-free frame `cfg V 1` with the deposit
`[b6 D, V, b8 D V] ++ R` carried along untouched. -/
theorem skip_deposit (V : Term) :
    Quiet 9 [tw 8, tw 8, S, V] ([tw 7, S, A 0, b4 D] ++ [b6 D, V, b8 D ⬝ V]) := by
  have h0 : Quiet 1 [tw 8, tw 8, S, V] [tw 7, S, P 0, V] := quiet1 tw_ne_F_8 (tw 8) S [V]
  have h1 := trans (.p 0) V
  refine qcast (qseq h0 h1) rfl rfl ?_
  rfl

/-! ## The witness and the consequence -/

/-- `t₀ = S F S S S`. -/
def t0 : Term := S ⬝ F ⬝ S ⬝ S ⬝ S
/-- Its head reduct `F S (S S) S`. -/
def t1 : Term := F ⬝ S ⬝ (S ⬝ S) ⬝ S

theorem witness_step : step? t0 = some t1 := rfl

theorem witness_fires : FiresAt (args t0) 0 :=
  ⟨⟨args t0, rfl, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem args_t1 : args t1 = [tw 8, tw 8, S, S ⬝ S] ++ [S] := rfl

theorem witness_silent : Silent (args t1) := by
  rw [args_t1]; exact (skip_silent_eternal (S ⬝ S) [S]).1

theorem witness_not_fires (n : Nat) : ¬ FiresAt (args t1) n :=
  fun h => h.not_silent witness_silent

/-- `Fire_F` on terms (UNIV-N2-FIRE §1): the frame run of `args t` has a first firing.  Meaningful on
pure S-terms; there it implies term-level firing (`S10.TFiresAt.of_firesAt`). -/
def Fire (t : Term) : Prop := ∃ n, FiresAt (args t) n

theorem pure_t0 : PureS t0 := by
  unfold t0 F; repeat constructor

/-- **`Fire_F` is not closed under head steps**, hence not under conversion. -/
theorem fire_not_step_closed : Fire t0 ∧ ¬ Fire t1 ∧ Step t0 t1 :=
  ⟨⟨0, witness_fires⟩, fun ⟨n, h⟩ => witness_not_fires n h, step?_sound witness_step⟩

/-- **No predicate invariant under pure-S head steps recognizes `Fire_F` on pure S-terms.**
Membership of the value of `t` in a set, in any applicative structure satisfying the S-law, is
such a predicate. -/
theorem not_step_invariant (Pr : Term → Prop)
    (hinv : ∀ t u, PureS t → Step t u → (Pr t ↔ Pr u)) :
    ¬ ∀ t, PureS t → (Pr t ↔ Fire t) := by
  intro h
  have e0 := (h t0 pure_t0).mpr fire_not_step_closed.1
  have e1 := (hinv t0 t1 pure_t0 fire_not_step_closed.2.2).mp e0
  have p1 : PureS t1 := by unfold t1 F; repeat constructor
  exact fire_not_step_closed.2.1 ((h t1 p1).mp e1)

/-- **The 38-block route is closed**: no set `U` of blocks has, for every pure S-term `t`,
`Fire t ↔ HnfS.fold t ∈ U`.  The block fold is invariant under weak steps of pure S-terms
(`HnfS.fold_wsteps`), hence under head steps. -/
theorem no_fold_recognizer (U : Nat → Prop) :
    ¬ ∀ t, PureS t → (Fire t ↔ U (HnfS.fold t)) := by
  intro h
  refine not_step_invariant (fun t => U (HnfS.fold t)) ?_ (fun t ht => (h t ht).symm)
  intro t u ht hs
  rw [(HnfS.fold_wsteps (WSteps.single (Step.weak hs)) ht).2]

end FireSkip
