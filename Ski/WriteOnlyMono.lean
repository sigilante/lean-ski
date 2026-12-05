import Ski.PureSBasics
import Ski.Fuel

/-!
# Write-only monotonicity for pure S (UNIV-P4-MONO §2–§4, corrected statements)

Notes: `notes/UNIV-P4-MONO.md`, §2–§4 and the section "Corrected statements after the Wizard".
Everything is over `PureSBasics.Open.VTerm` (pure S with variables `var n`): the frame is
`c x₀ x₁ ⋯ x_N` with `c` closed (`isOpen c = false`), `N ≥ 2`, `xᵢ = var i`.

* **Frames.** An *S-state* is a stack `l = [a₁, a₂, …]` standing for the term `S a₁ a₂ ⋯`
  (`sfold l`).  `sstep` is the S-step: it pops `a₁ a₂ a₃` and, when `a₁` is S-headed, pushes
  `vargs a₁ ++ [a₃, a₂ a₃]`.  `HeadStep l v F` is the head step: `a₁` is `xᵥ`-headed, and head
  reduction ends at the head normal form `xᵥ F₁ ⋯ F_L`.  `srun k` is `k` S-steps.
* **Bridge.** `hstep` is head reduction on `VTerm` (the S-rule at the head redex, shaped like
  `step?`; on pure-S terms it agrees with `step?` through `emb`, `hstep_emb`) and `viter k` is `k`
  head steps.  `run_terms`: every head-reduction sequence from a `Good` S-state (the initial state
  of `c x₀ ⋯ x_N`, or one satisfying the invariant) is an S-run, possibly followed by one head
  step, after which reduction stops.
* **Merged invariant** (`InvAt`, the Wizard's form): stack `= W ++ tail j N`, where
  `tail j N = [x_j, …, x_N]` is untouched; worked items have variables `< j`; `opens W ≥ j`;
  `j ≤ 2`; `j = 0 → opens W = 0 ∧ |W| ≥ 2`; `j = 1 → opens W ≥ 2`; `j = 2 ∧ opens W = 2 →`
  the open worked items are exactly an `x₀`-headed application and an `x₁`-headed item
  (`Regime`, `regime_exact`).  The initial state is handled separately (`Good`).
  `inv_step`/`init_step`: every S-step preserves it (Lemma Ω + FRONTIER + REGIME at once).
* **Results.** `first_head` (Cor. FIRST-HEAD), `mono_frame`/`mono` (Theorem MONO 1–2),
  `n_ind` (Lemma N-IND), `mono_mf` (every head pair lies in `M_f`, `f(i) = max(i, 2)`).
  After the Wizard review: `mono_struct` and `mono_x2` (MONO in structural form on head reduction,
  including the position of an unconsumed `x₂`), `hnf_head` (an hnf of `c x₀ ⋯ x_N` reached by head
  reduction is `x₀`- or `x₁`-headed, never S-headed), `hstep_emb` (agreement with `step?`).
-/

namespace WriteOnlyMono
open PureSBasics.Open

local infixl:70 " ∙ " => VTerm.app

/-! ## 1. Head, spine, openness -/

/-- The head atom of a term. -/
def vhd : VTerm → VTerm
  | .app f _ => vhd f
  | t => t

/-- The arguments of a term: `t = vhd t a₁ ⋯ a_q` with `vargs t = [a₁, …, a_q]`. -/
def vargs : VTerm → List VTerm
  | .app f x => vargs f ++ [x]
  | _ => []

/-- The term contains a variable. -/
def isOpen : VTerm → Bool
  | .S => false
  | .var _ => true
  | .app f x => isOpen f || isOpen x

/-- Every variable of the term is `< j`. -/
def Below (j : Nat) : VTerm → Prop
  | .S => True
  | .var v => v < j
  | .app f x => Below j f ∧ Below j x

def isApp : VTerm → Bool
  | .app _ _ => true
  | _ => false

/-- The number of open items of a list. -/
def opens : List VTerm → Nat
  | [] => 0
  | w :: ws => (isOpen w).toNat + opens ws

theorem vhd_app (f x : VTerm) : vhd (f ∙ x) = vhd f := rfl

theorem vhd_atom : ∀ t : VTerm, vhd t = .S ∨ ∃ v, vhd t = .var v
  | .S => .inl rfl
  | .var v => .inr ⟨v, rfl⟩
  | .app f _ => vhd_atom f

theorem isOpen_of_vhd_var : ∀ {t : VTerm} {v : Nat}, vhd t = .var v → isOpen t = true
  | .S, _, h => by cases h
  | .var _, _, _ => rfl
  | .app f _, _, h => by
    have : isOpen f = true := isOpen_of_vhd_var (t := f) h
    simp [isOpen, this]

theorem vhd_of_closed : ∀ {t : VTerm}, isOpen t = false → vhd t = .S
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app f _, h => by
    simp only [isOpen, Bool.or_eq_false_iff] at h
    exact vhd_of_closed (t := f) h.1

theorem below_mono {j j' : Nat} (hj : j ≤ j') : ∀ {t : VTerm}, Below j t → Below j' t
  | .S, _ => trivial
  | .var _, h => Nat.lt_of_lt_of_le h hj
  | .app _ _, h => ⟨below_mono hj h.1, below_mono hj h.2⟩

theorem below_of_closed {j : Nat} : ∀ {t : VTerm}, isOpen t = false → Below j t
  | .S, _ => trivial
  | .var _, h => by cases h
  | .app _ _, h => by
    simp only [isOpen, Bool.or_eq_false_iff] at h
    exact ⟨below_of_closed h.1, below_of_closed h.2⟩

theorem closed_of_below_zero : ∀ {t : VTerm}, Below 0 t → isOpen t = false
  | .S, _ => rfl
  | .var _, h => absurd h (Nat.not_lt_zero _)
  | .app _ _, h => by
    simp only [isOpen, closed_of_below_zero h.1, closed_of_below_zero h.2, Bool.or_false]

theorem below_vhd : ∀ {j v : Nat} {t : VTerm}, Below j t → vhd t = .var v → v < j
  | _, _, .S, _, e => by cases e
  | _, _, .var _, h, e => by cases e; exact h
  | _, _, .app _ _, h, e => below_vhd h.1 e

theorem below_vargs {j : Nat} : ∀ {t : VTerm}, Below j t → ∀ d ∈ vargs t, Below j d
  | .S, _, d, hd => by simp [vargs] at hd
  | .var _, _, d, hd => by simp [vargs] at hd
  | .app _ _, h, d, hd => by
    simp only [vargs, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact below_vargs h.1 d hd
    · exact h.2

theorem closed_vargs {t : VTerm} (h : isOpen t = false) : ∀ d ∈ vargs t, isOpen d = false :=
  fun d hd => closed_of_below_zero (below_vargs (below_of_closed h) d hd)

theorem vargs_ne_nil {t : VTerm} (h : isApp t = true) : vargs t ≠ [] := by
  cases t with
  | app f x => simp [vargs]
  | _ => cases h

/-- A term is its head applied to its arguments. -/
theorem fold_vargs : ∀ t : VTerm, (vargs t).foldl (· ∙ ·) (vhd t) = t
  | .S => rfl
  | .var _ => rfl
  | .app f x => by
    simp only [vargs, vhd, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [fold_vargs f]

theorem vhd_foldl : ∀ (r : List VTerm) (t : VTerm), vhd (r.foldl (· ∙ ·) t) = vhd t
  | [], _ => rfl
  | w :: r, t => by rw [List.foldl_cons, vhd_foldl r (t ∙ w)]; rfl

theorem vargs_foldl : ∀ (r : List VTerm) (t : VTerm), vargs (r.foldl (· ∙ ·) t) = vargs t ++ r
  | [], t => by simp
  | w :: r, t => by rw [List.foldl_cons, vargs_foldl r (t ∙ w)]; simp [vargs]

theorem eq_S_of_vargs_nil {t : VTerm} (hv : vhd t = .S) (h : vargs t = []) : t = .S := by
  have := fold_vargs t
  rw [h, hv] at this
  exact this.symm

/-! ### Counting open items -/

theorem opens_append : ∀ (a b : List VTerm), opens (a ++ b) = opens a + opens b
  | [], b => by simp [opens]
  | w :: a, b => by simp only [List.cons_append, opens, opens_append a b]; omega

theorem opens_le_length : ∀ l : List VTerm, opens l ≤ l.length
  | [] => Nat.le_refl _
  | w :: l => by
    have := opens_le_length l
    have := Bool.toNat_le (isOpen w)
    simp only [opens, List.length_cons]
    omega

theorem opens_eq_zero : ∀ {l : List VTerm}, opens l = 0 → ∀ w ∈ l, isOpen w = false
  | [], _, w, hw => by simp at hw
  | x :: l, h, w, hw => by
    simp only [opens] at h
    rcases List.mem_cons.mp hw with rfl | hw
    · cases hx : isOpen w
      · rfl
      · simp [hx] at h
    · exact opens_eq_zero (by omega) w hw

theorem opens_of_closed : ∀ {l : List VTerm}, (∀ w ∈ l, isOpen w = false) → opens l = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [opens, h x (List.mem_cons_self ..), opens_of_closed (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    rfl

/-- An open S-headed term has an open argument. -/
theorem opens_vargs : ∀ {t : VTerm}, vhd t = .S → isOpen t = true → 1 ≤ opens (vargs t)
  | .S, _, h => by cases h
  | .var _, e, _ => by cases e
  | .app f x, e, h => by
    simp only [vargs, opens_append, opens]
    cases hx : isOpen x
    · simp only [isOpen, hx, Bool.or_false] at h
      have := opens_vargs (t := f) e h
      omega
    · simp

/-! ## 2. The untouched tail `x_j ⋯ x_N` -/

/-- `tail j N = [x_j, x_{j+1}, …, x_N]`. -/
def tail (j N : Nat) : List VTerm := (List.range' j (N + 1 - j)).map .var

theorem tail_cons {j N : Nat} (h : j ≤ N) : tail j N = .var j :: tail (j + 1) N := by
  unfold tail
  have e : N + 1 - j = (N + 1 - (j + 1)) + 1 := by omega
  rw [e]
  rfl

theorem tail_length (j N : Nat) : (tail j N).length = N + 1 - j := by
  simp [tail]

theorem tail_nil {j N : Nat} (h : N < j) : tail j N = [] := by
  unfold tail
  have e : N + 1 - j = 0 := by omega
  rw [e]
  rfl

theorem getElem?_tail {j N k : Nat} {w : VTerm} (h : (tail j N)[k]? = some w) :
    w = .var (j + k) ∧ j + k ≤ N := by
  have hk : k < N + 1 - j := by
    apply Nat.lt_of_not_le
    intro hk
    rw [List.getElem?_eq_none (by rw [tail_length]; exact hk)] at h
    cases h
  unfold tail at h
  rw [List.getElem?_map, List.getElem?_range' hk] at h
  simp only [Option.map_some, Option.some.injEq, Nat.one_mul] at h
  exact ⟨h.symm, by omega⟩

theorem getElem?_tail_of_le {j N i : Nat} (h1 : j ≤ i) (h2 : i ≤ N) :
    (tail j N)[i - j]? = some (.var i) := by
  unfold tail
  rw [List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some, Nat.one_mul]
  congr 2
  omega

theorem tail_split {N : Nat} (hN : 2 ≤ N) : tail 0 N = tail 0 2 ++ tail 3 N := by
  rw [tail_cons (by omega : 0 ≤ N), tail_cons (by omega : 1 ≤ N), tail_cons (by omega : 2 ≤ N),
    tail_cons (by omega : 0 ≤ 2), tail_cons (by omega : 1 ≤ 2), tail_cons (by omega : 2 ≤ 2),
    tail_nil (by omega : 2 < 3)]
  rfl


theorem toNat_or_left (a b : Bool) : a.toNat ≤ (a || b).toNat := by cases a <;> cases b <;> decide

theorem open_of_opens_two {a b : VTerm} (h : 2 ≤ opens [a, b]) :
    isOpen a = true ∧ isOpen b = true := by
  simp only [opens] at h
  cases ha : isOpen a <;> cases hb : isOpen b <;> simp_all

/-! ## 3. S-steps, head steps, runs -/

/-- The S-step on the S-state `S a₁ a₂ a₃ r⃗` (the list is `[a₁, a₂, a₃] ++ r⃗`): when `a₁` is
    S-headed, `S a₁ a₂ a₃ r⃗ → a₁ a₃ (a₂ a₃) r⃗ = S (vargs a₁) a₃ (a₂ a₃) r⃗`.  Otherwise `none`. -/
def sstep : List VTerm → Option (List VTerm)
  | x :: y :: z :: r => if vhd x = .S then some (vargs x ++ z :: (y ∙ z) :: r) else none
  | _ => none

/-- Exactly `n` S-steps. -/
def srun : Nat → List VTerm → Option (List VTerm)
  | 0, l => some l
  | n + 1, l => (sstep l).bind (srun n)

/-- The head step from the S-state `l`: `a₁` is `xᵥ`-headed, and `S a₁ a₂ a₃ r⃗` steps to the
    head normal form `xᵥ F₁ ⋯ F_L` with `F = vargs a₁ ++ [a₃, a₂ a₃] ++ r⃗`. -/
def HeadStep (l : List VTerm) (v : Nat) (F : List VTerm) : Prop :=
  ∃ x y z r, l = x :: y :: z :: r ∧ vhd x = .var v ∧ F = vargs x ++ z :: (y ∙ z) :: r

/-! ## 4. The merged S-state invariant -/

/-- An `x₀`-headed application. -/
def IsP (w : VTerm) : Prop := vhd w = .var 0 ∧ isApp w = true

/-- An `x₁`-headed item. -/
def IsQ (w : VTerm) : Prop := vhd w = .var 1

/-- REGIME (ii): every open worked item is an `x₀`-headed application or `x₁`-headed, and both
    kinds occur.  With `opens W = 2` this says the open worked items are exactly one of each
    (`regime_exact`). -/
def Regime (W : List VTerm) : Prop :=
  (∀ w ∈ W, isOpen w = true → IsP w ∨ IsQ w) ∧ (∃ w ∈ W, IsP w) ∧ (∃ w ∈ W, IsQ w)

/-- The Wizard's merged invariant on the worked part `W` with `j` consumed variables. -/
def InvAt (j : Nat) (W : List VTerm) : Prop :=
  j ≤ 2 ∧ (∀ w ∈ W, Below j w) ∧ j ≤ opens W ∧ (j = 0 → opens W = 0 ∧ 2 ≤ W.length) ∧
    (j = 1 → 2 ≤ opens W) ∧ (j = 2 → opens W = 2 → Regime W)

/-- The stack is `W ++ [x_j, …, x_N]` with `InvAt j W`. -/
def Inv (N : Nat) (l : List VTerm) : Prop := ∃ j W, l = W ++ tail j N ∧ InvAt j W

/-- The initial S-state of `c x₀ ⋯ x_N`, or a state satisfying the invariant. -/
def Good (N : Nat) (c : VTerm) (l : List VTerm) : Prop := l = vargs c ++ tail 0 N ∨ Inv N l

theorem IsP.isOpen {w : VTerm} (h : IsP w) : isOpen w = true := isOpen_of_vhd_var h.1
theorem IsQ.isOpen {w : VTerm} (h : IsQ w) : isOpen w = true := isOpen_of_vhd_var h

theorem invAt_len {j : Nat} {W : List VTerm} (h : InvAt j W) : 2 ≤ W.length := by
  obtain ⟨hj2, -, hjo, h0, h1, -⟩ := h
  have := opens_le_length W
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact (h0 rfl).2
  · have := h1 rfl; omega
  · omega

/-- **Preservation (Lemma Ω, FRONTIER, REGIME).**  Every S-step from a state satisfying the
    invariant leads to a state satisfying it. -/
theorem inv_step {N j : Nat} {W l' : List VTerm} (hN : 2 ≤ N) (hI : InvAt j W)
    (hs : sstep (W ++ tail j N) = some l') : Inv N l' := by
  have hlen := invAt_len hI
  obtain ⟨hj2, hB, hjo, h0, h1, h2⟩ := hI
  rcases W with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, W'⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · -- m = 2: x_j is consumed as a₃
    rw [tail_cons (by omega : j ≤ N)] at hs
    simp only [List.cons_append, List.nil_append, sstep] at hs
    split at hs
    case isFalse => cases hs
    case isTrue hS =>
    cases hs
    refine ⟨j + 1, vargs a₁ ++ [.var j, a₂ ∙ .var j], by simp, ?_⟩
    have hon : opens (vargs a₁ ++ [.var j, a₂ ∙ .var j]) = opens (vargs a₁) + 2 := by
      simp [opens_append, opens, isOpen]
    have hj : j = 0 ∨ j = 1 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with h | h | h
      · exact .inl h
      · exact .inr h
      · exfalso
        subst h
        have := opens_le_length [a₁, a₂]
        have hreg := h2 rfl (by simp at this; omega)
        have ha1 := (open_of_opens_two hjo).1
        rcases hreg.1 a₁ (by simp) ha1 with hp | hq
        · rw [hp.1] at hS; cases hS
        · rw [hq] at hS; cases hS
    have hB' : ∀ w ∈ vargs a₁ ++ [.var j, a₂ ∙ .var j], Below (j + 1) w := by
      intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · exact below_mono (Nat.le_succ j) (below_vargs (hB a₁ (by simp)) w hw)
      · show j < j + 1; omega
      · exact ⟨below_mono (Nat.le_succ j) (hB a₂ (by simp)), (show j < j + 1 by omega)⟩
    rcases hj with rfl | rfl
    · exact ⟨by omega, hB', by omega, fun h => absurd h (by omega), fun _ => by omega,
        fun h => absurd h (by omega)⟩
    · have ha1 := (open_of_opens_two (h1 rfl)).1
      have := opens_vargs hS ha1
      exact ⟨by omega, hB', by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ h => absurd h (by omega)⟩
  · -- m ≥ 3: nothing is consumed
    simp only [List.cons_append, sstep] at hs
    split at hs
    case isFalse => cases hs
    case isTrue hS =>
    cases hs
    refine ⟨j, vargs a₁ ++ a₃ :: (a₂ ∙ a₃) :: W', by simp, ?_⟩
    have hon : opens (vargs a₁ ++ a₃ :: (a₂ ∙ a₃) :: W') =
        opens (vargs a₁) + (isOpen a₃).toNat + (isOpen a₂ || isOpen a₃).toNat + opens W' := by
      simp only [opens_append, opens, isOpen]; omega
    have hoo : opens (a₁ :: a₂ :: a₃ :: W') =
        (isOpen a₁).toNat + (isOpen a₂).toNat + (isOpen a₃).toNat + opens W' := by
      simp only [opens]; omega
    have hv1 : (isOpen a₁).toNat ≤ opens (vargs a₁) := by
      cases h : isOpen a₁
      · exact Nat.zero_le _
      · exact opens_vargs hS h
    have hor := toNat_or_left (isOpen a₂) (isOpen a₃)
    -- Lemma Ω: the open count does not decrease
    have hΩ : opens (a₁ :: a₂ :: a₃ :: W') ≤ opens (vargs a₁ ++ a₃ :: (a₂ ∙ a₃) :: W') := by
      omega
    have hB' : ∀ w ∈ vargs a₁ ++ a₃ :: (a₂ ∙ a₃) :: W', Below j w := by
      intro w hw
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with hw | rfl | rfl | hw
      · exact below_vargs (hB a₁ (by simp)) w hw
      · exact hB _ (by simp)
      · exact ⟨hB a₂ (by simp), hB a₃ (by simp)⟩
      · exact hB w (by simp [hw])
    refine ⟨hj2, hB', by omega, ?_, fun h => by have := h1 h; omega, ?_⟩
    · intro hj0
      have hc := opens_eq_zero (h0 hj0).1
      have c1 : isOpen a₁ = false := hc a₁ (by simp)
      have c2 : isOpen a₂ = false := hc a₂ (by simp)
      have c3 : isOpen a₃ = false := hc a₃ (by simp)
      have cW : opens W' = 0 := opens_of_closed (fun w hw => hc w (by simp [hw]))
      refine ⟨?_, by simp; omega⟩
      rw [hon, opens_of_closed (closed_vargs c1), c2, c3, cW]
      rfl
    · intro hj2' hnew
      have hW2 : opens (a₁ :: a₂ :: a₃ :: W') = 2 := by omega
      have reg := h2 hj2' hW2
      have c1 : isOpen a₁ = false := by
        cases h : isOpen a₁
        · rfl
        · rcases reg.1 a₁ (by simp) h with hp | hq
          · rw [hp.1] at hS; cases hS
          · rw [hq] at hS; cases hS
      have hd0 : opens (vargs a₁) = 0 := opens_of_closed (closed_vargs c1)
      -- the count is unchanged, so an open a₃ forces an open a₂
      have hor' : (isOpen a₂ || isOpen a₃).toNat = (isOpen a₂).toNat := by
        rw [c1] at hoo; simp only [Bool.toNat_false] at hoo; omega
      have h23 : (isOpen a₂ || isOpen a₃) = true → isOpen a₂ = true := by
        intro h
        cases h' : isOpen a₂
        · rw [h, h'] at hor'; cases hor'
        · rfl
      refine ⟨?_, ?_, ?_⟩
      · intro w hw hwo
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hw | rfl | rfl | hw
        · rw [closed_vargs c1 w hw] at hwo; cases hwo
        · exact reg.1 _ (by simp) hwo
        · rcases reg.1 a₂ (by simp) (h23 hwo) with hp | hq
          · exact .inl ⟨hp.1, rfl⟩
          · exact .inr hq
        · exact reg.1 w (by simp [hw]) hwo
      · obtain ⟨P, hP, hPP⟩ := reg.2.1
        simp only [List.mem_cons] at hP
        rcases hP with rfl | rfl | rfl | hP
        · rw [hPP.isOpen] at c1; cases c1
        · exact ⟨P ∙ a₃, by simp, hPP.1, rfl⟩
        · exact ⟨P, by simp, hPP⟩
        · exact ⟨P, by simp [hP], hPP⟩
      · obtain ⟨Q, hQ, hQQ⟩ := reg.2.2
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | rfl | rfl | hQ
        · rw [hQQ.isOpen] at c1; cases c1
        · exact ⟨Q ∙ a₃, by simp, hQQ⟩
        · exact ⟨Q, by simp, hQQ⟩
        · exact ⟨Q, by simp [hQ], hQQ⟩

/-- The first S-step from the initial state of a closed `c` leads to a state satisfying the
    invariant (FRONTIER (d) and REGIME (i)). -/
theorem init_step {N : Nat} {c : VTerm} {l' : List VTerm} (hc : isOpen c = false) (hN : 2 ≤ N)
    (hs : sstep (vargs c ++ tail 0 N) = some l') : Inv N l' := by
  have hcl := closed_vargs hc
  generalize vargs c = W at hs hcl
  rcases W with _ | ⟨a₁, _ | ⟨a₂, W'⟩⟩
  · rw [tail_cons (by omega : 0 ≤ N), tail_cons (by omega : 1 ≤ N),
      tail_cons (by omega : 2 ≤ N)] at hs
    simp [sstep, vhd] at hs
  · rw [tail_cons (by omega : 0 ≤ N), tail_cons (by omega : 1 ≤ N)] at hs
    simp only [List.cons_append, List.nil_append, sstep] at hs
    split at hs
    case isFalse => cases hs
    case isTrue hS =>
    cases hs
    have hd := closed_vargs (hcl a₁ (by simp))
    refine ⟨2, vargs a₁ ++ [.var 1, .var 0 ∙ .var 1], by simp, ?_⟩
    have hon : opens (vargs a₁ ++ [.var 1, .var 0 ∙ .var 1]) = 2 := by
      rw [opens_append, opens_of_closed hd]; rfl
    refine ⟨Nat.le_refl _, ?_, by omega, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun _ _ => ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · exact below_of_closed (hd w hw)
      · show 1 < 2; omega
      · exact ⟨(show 0 < 2 by omega), (show 1 < 2 by omega)⟩
    · refine ⟨?_, ⟨.var 0 ∙ .var 1, by simp, rfl, rfl⟩, ⟨.var 1, by simp, rfl⟩⟩
      intro w hw hwo
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · rw [hd w hw] at hwo; cases hwo
      · exact .inr rfl
      · exact .inl ⟨rfl, rfl⟩
  · apply inv_step hN _ hs
    exact ⟨Nat.zero_le _, fun w hw => below_of_closed (hcl w hw), Nat.zero_le _,
      fun _ => ⟨opens_of_closed hcl, by simp⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩

theorem good_step {N : Nat} {c : VTerm} {l l' : List VTerm} (hc : isOpen c = false) (hN : 2 ≤ N)
    (hg : Good N c l) (hs : sstep l = some l') : Good N c l' := by
  rcases hg with rfl | ⟨j, W, rfl, hI⟩
  · exact .inr (init_step hc hN hs)
  · exact .inr (inv_step hN hI hs)

/-- Every S-state reached from `c x₀ ⋯ x_N` is `Good`. -/
theorem good_srun {N : Nat} {c : VTerm} (hc : isOpen c = false) (hN : 2 ≤ N) :
    ∀ (k : Nat) {l₀ l : List VTerm}, Good N c l₀ → srun k l₀ = some l → Good N c l
  | 0, _, _, hg, h => by cases h; exact hg
  | k + 1, l₀, l, hg, h => by
    simp only [srun] at h
    cases hs : sstep l₀ with
    | none => rw [hs] at h; cases h
    | some l₁ =>
      rw [hs] at h
      exact good_srun hc hN k (good_step hc hN hg hs) h

theorem good_init {N : Nat} {c : VTerm} {k : Nat} {l : List VTerm} (hc : isOpen c = false)
    (hN : 2 ≤ N) (h : srun k (vargs c ++ tail 0 N) = some l) : Good N c l :=
  good_srun hc hN k (.inl rfl) h

/-- FRONTIER (a): every reached S-state has at least `N + 1 ≥ 3` items (the run never stalls). -/
theorem good_len {N : Nat} {c : VTerm} {l : List VTerm} (hN : 2 ≤ N) (hg : Good N c l) :
    N + 1 ≤ l.length := by
  rcases hg with rfl | ⟨j, W, rfl, hI⟩
  · simp [tail_length]
  · have := opens_le_length W
    obtain ⟨hj2, -, hjo, -⟩ := hI
    simp only [List.length_append, tail_length]
    omega

/-! ### REGIME (ii) exactly: one `x₀`-headed application and one `x₁`-headed item -/

/-- Decidable form of `IsP`. -/
def isPb (w : VTerm) : Bool := decide (vhd w = .var 0) && isApp w
/-- Decidable form of `IsQ`. -/
def isQb (w : VTerm) : Bool := decide (vhd w = .var 1)

theorem opens_eq_countP : ∀ l : List VTerm, opens l = l.countP isOpen
  | [] => rfl
  | w :: l => by
    rw [opens, List.countP_cons, opens_eq_countP l]
    cases isOpen w <;> simp <;> omega

theorem countP_split : ∀ {l : List VTerm}, (∀ w ∈ l, isOpen w = true → IsP w ∨ IsQ w) →
    l.countP isOpen = l.countP isPb + l.countP isQb
  | [], _ => rfl
  | w :: l, h => by
    have ih := countP_split (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons, ih]
    cases ho : isOpen w
    · have hp : isPb w = false := by
        cases hpb : isPb w
        · rfl
        · simp only [isPb, Bool.and_eq_true, decide_eq_true_eq] at hpb
          rw [isOpen_of_vhd_var hpb.1] at ho; cases ho
      have hq : isQb w = false := by
        cases hqb : isQb w
        · rfl
        · simp only [isQb, decide_eq_true_eq] at hqb
          rw [isOpen_of_vhd_var hqb] at ho; cases ho
      simp [hp, hq]
    · rcases h w (List.mem_cons_self ..) ho with hp | hq
      · have : isQb w = false := by simp [isQb, hp.1]
        simp [isPb, hp.1, hp.2, this]; omega
      · have hq' : vhd w = .var 1 := hq
        have : isPb w = false := by simp [isPb, hq']
        simp [isQb, hq', this]; omega

/-- With `opens W = 2`, `Regime W` says the open worked items are exactly one `x₀`-headed
    application and one `x₁`-headed item. -/
theorem regime_exact {W : List VTerm} (h : Regime W) (h2 : opens W = 2) :
    W.countP isPb = 1 ∧ W.countP isQb = 1 := by
  have e := countP_split h.1
  rw [← opens_eq_countP, h2] at e
  obtain ⟨P, hP, hPP⟩ := h.2.1
  obtain ⟨Q, hQ, hQQ⟩ := h.2.2
  have p1 : 0 < W.countP isPb := List.countP_pos_iff.mpr ⟨P, hP, by simp [isPb, hPP.1, hPP.2]⟩
  have q1 : 0 < W.countP isQb := List.countP_pos_iff.mpr ⟨Q, hQ, by simp only [isQb, decide_eq_true_eq]; exact hQQ⟩
  exact ⟨by omega, by omega⟩

/-! ## 5. FIRST-HEAD, MONO and N-IND on frames -/

/-- FRONTIER (b) with (O1): every S-state reached from `c x₀ ⋯ x_N` is the initial one or has the
    form `W ++ [x_j, …, x_N]` with `j ≤ 2`, the variables of `W` among `x₀ … x_{j−1}`, and at
    least `j` open items in `W`.  So `x₃, …, x_N` are never popped, and `x₂` is popped only by
    the head step. -/
theorem reach_inv {N k : Nat} {c : VTerm} {l : List VTerm} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : srun k (vargs c ++ tail 0 N) = some l) :
    l = vargs c ++ tail 0 N ∨
      ∃ j W, l = W ++ tail j N ∧ j ≤ 2 ∧ (∀ w ∈ W, Below j w) ∧ j ≤ opens W := by
  rcases good_init hc hN h with h | ⟨j, W, e, hj, hB, ho, -⟩
  · exact .inl h
  · exact .inr ⟨j, W, e, hj, hB, ho⟩

theorem first_head_frame {N v : Nat} {c : VTerm} {l F : List VTerm} (hc : isOpen c = false)
    (hN : 2 ≤ N) (hg : Good N c l) (hh : HeadStep l v F) : v ≤ 1 := by
  obtain ⟨x, y, z, r, rfl, hx, -⟩ := hh
  rcases hg with hg | ⟨j, W, hl, hI⟩
  · cases hv : vargs c with
    | nil =>
      rw [hv, List.nil_append, tail_cons (by omega : 0 ≤ N)] at hg
      injection hg with e
      subst e
      cases hx
      omega
    | cons a _ =>
      rw [hv, List.cons_append] at hg
      injection hg with e
      subst e
      rw [vhd_of_closed (closed_vargs hc x (by rw [hv]; simp))] at hx
      cases hx
  · have hlen := invAt_len hI
    obtain ⟨hj2, hB, -⟩ := hI
    rcases W with _ | ⟨a, W'⟩
    · simp at hlen
    · rw [List.cons_append] at hl
      injection hl with e
      subst e
      have := below_vhd (hB _ (by simp)) hx
      omega

/-- The run of `S x₀ ⋯ x_N`: the head step at once, to `x₀ x₂ (x₁ x₂) x₃ ⋯ x_N`. -/
theorem run_S {N k v : Nat} {l F : List VTerm} (hN : 2 ≤ N)
    (h : srun k (vargs .S ++ tail 0 N) = some l) (hh : HeadStep l v F) :
    k = 0 ∧ v = 0 ∧ F = .var 2 :: (.var 1 ∙ .var 2) :: tail 3 N := by
  have e : vargs .S ++ tail 0 N = .var 0 :: .var 1 :: .var 2 :: tail 3 N := by
    rw [tail_cons (by omega : 0 ≤ N), tail_cons (by omega : 1 ≤ N), tail_cons (by omega : 2 ≤ N)]
    rfl
  rw [e] at h
  cases k with
  | succ k => simp [srun, sstep, vhd] at h
  | zero =>
    cases h
    obtain ⟨x, y, z, r, hl, hx, rfl⟩ := hh
    injection hl with e1 hl; injection hl with e2 hl; injection hl with e3 e4
    subst e1 e2 e3 e4
    cases hx
    exact ⟨rfl, rfl, rfl⟩

/-- **Theorem MONO, structural form.**  Let `c` be closed pure S, `N ≥ 2`, and let the S-state
    `l` reached from `c x₀ ⋯ x_N` make the head step with `x₀` at the head, ending at
    `x₀ F₁ ⋯ F_L`.  Then `F = G ++ [x_{j'}, …, x_N]` where:
    * `j' ≤ 3` (only `x₀, x₁, x₂` are ever consumed) and the variables of `G` are `< j'`;
    * `j' ≤ |G| + 1`, so the tail item `xᵢ` sits at 1-based position `i + δ`, `δ = |G| + 1 − j' ≥ 0`;
    * if `x₂` is consumed (`j' = 3`), then `G = D ++ [x₂, Q x₂]` with the variables of `D` and
      `Q` among `x₀, x₁`, and `D = []` only for `c = S`. -/
theorem mono_frame {N : Nat} {c : VTerm} {l F : List VTerm} (hc : isOpen c = false) (hN : 2 ≤ N)
    (hg : Good N c l) (hh : HeadStep l 0 F) :
    ∃ G j', F = G ++ tail j' N ∧ j' ≤ 3 ∧ (∀ g ∈ G, Below j' g) ∧ j' ≤ G.length + 1 ∧
      (j' = 3 → ∃ D Q, G = D ++ [.var 2, Q ∙ .var 2] ∧ (∀ d ∈ D, Below 2 d) ∧ Below 2 Q ∧
        (D = [] → c = .S)) := by
  obtain ⟨x, y, z, r, rfl, hx, rfl⟩ := hh
  rcases hg with hg | ⟨j, W, hl, hI⟩
  · -- the initial state: only `c = S` makes the head step there
    cases hv : vargs c with
    | nil =>
      have hcS := eq_S_of_vargs_nil (vhd_of_closed hc) hv
      rw [hv, List.nil_append, tail_cons (by omega : 0 ≤ N), tail_cons (by omega : 1 ≤ N),
        tail_cons (by omega : 2 ≤ N)] at hg
      injection hg with e1 hg; injection hg with e2 hg; injection hg with e3 e4
      subst e1 e2 e3 e4
      refine ⟨[.var 2, .var 1 ∙ .var 2], 3, rfl, Nat.le_refl _, ?_, by simp, fun _ =>
        ⟨[], .var 1, rfl, by simp, (show 1 < 2 by omega), fun _ => hcS⟩⟩
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · show 2 < 3; omega
      · exact ⟨(show 1 < 3 by omega), (show 2 < 3 by omega)⟩
    | cons a _ =>
      rw [hv, List.cons_append] at hg
      injection hg with e
      subst e
      rw [vhd_of_closed (closed_vargs hc x (by rw [hv]; simp))] at hx
      cases hx
  · have hlen := invAt_len hI
    obtain ⟨hj2, hB, hjo, h0, h1, h2⟩ := hI
    rcases W with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, W'⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · -- m = 2: the head step consumes `x_j`
      rw [tail_cons (by omega : j ≤ N)] at hl
      simp only [List.cons_append, List.nil_append] at hl
      injection hl with e1 hl; injection hl with e2 hl; injection hl with e3 e4
      subst e1 e2 e3 e4
      refine ⟨vargs x ++ [.var j, y ∙ .var j], j + 1, by simp, by omega, ?_, by simp; omega, ?_⟩
      · intro w hw
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw | rfl | rfl
        · exact below_mono (Nat.le_succ j) (below_vargs (hB x (by simp)) w hw)
        · show j < j + 1; omega
        · exact ⟨below_mono (Nat.le_succ j) (hB y (by simp)), (show j < j + 1 by omega)⟩
      · intro hj3
        have hj : j = 2 := by omega
        subst hj
        have := opens_le_length [x, y]
        have reg := h2 rfl (by simp at this; omega)
        have ho := open_of_opens_two hjo
        have hP : IsP x := by
          rcases reg.1 x (by simp) ho.1 with hp | hq
          · exact hp
          · rw [hq] at hx; cases hx
        refine ⟨vargs x, y, rfl, below_vargs (hB x (by simp)), hB y (by simp), fun hD => ?_⟩
        exact absurd hD (vargs_ne_nil hP.2)
    · -- m ≥ 3: nothing is consumed
      simp only [List.cons_append] at hl
      injection hl with e1 hl; injection hl with e2 hl; injection hl with e3 e4
      subst e1 e2 e3 e4
      refine ⟨vargs x ++ z :: (y ∙ z) :: W', j, by simp, by omega, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro w hw
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hw | rfl | rfl | hw
        · exact below_vargs (hB x (by simp)) w hw
        · exact hB _ (by simp)
        · exact ⟨hB y (by simp), hB z (by simp)⟩
        · exact hB w (by simp [hw])
      · -- open count: at most the top item is lost
        have hon : opens (vargs x ++ z :: (y ∙ z) :: W') =
            opens (vargs x) + (isOpen z).toNat + (isOpen y || isOpen z).toNat + opens W' := by
          simp only [opens_append, opens, isOpen]; omega
        have hoo : opens (x :: y :: z :: W') =
            (isOpen x).toNat + (isOpen y).toNat + (isOpen z).toNat + opens W' := by
          simp only [opens]; omega
        have := toNat_or_left (isOpen y) (isOpen z)
        have := Bool.toNat_le (isOpen x)
        have := opens_le_length (vargs x ++ z :: (y ∙ z) :: W')
        omega

/-! ### Reading positions off the structural form -/

theorem getElem?_tail_split {G : List VTerm} {j N p : Nat} {w : VTerm}
    (h : (G ++ tail j N)[p]? = some w) :
    w ∈ G ∨ (G.length ≤ p ∧ w = .var (j + (p - G.length)) ∧ j + (p - G.length) ≤ N) := by
  by_cases hp : p < G.length
  · rw [List.getElem?_append_left hp] at h
    exact .inl (List.mem_of_getElem? h)
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨e, hle⟩ := getElem?_tail h
    exact .inr ⟨by omega, e, hle⟩

/-- Positions in the structural form: for `2 ≤ i ≤ N`, `xᵢ` heads exactly one item, the bare
    `xᵢ`; for `i ≥ 3` at 1-based position `i + δ`; for `i = 2` at 1-based position 1 only if
    `c = S`.  Every `xᵢ`-headed item (`i ≥ 1`) has 1-based position `≥ i`, except `x₂` at 1 for
    `c = S`. -/
theorem positions {N : Nat} {c : VTerm} {F : List VTerm} (hN : 2 ≤ N)
    (hF : ∃ G j', F = G ++ tail j' N ∧ j' ≤ 3 ∧ (∀ g ∈ G, Below j' g) ∧ j' ≤ G.length + 1 ∧
      (j' = 3 → ∃ D Q, G = D ++ [.var 2, Q ∙ .var 2] ∧ (∀ d ∈ D, Below 2 d) ∧ Below 2 Q ∧
        (D = [] → c = .S))) :
    N ≤ F.length ∧
    (∀ i, 2 ≤ i → i ≤ N → ∃ p, F[p]? = some (.var i) ∧
        (∀ p' w, F[p']? = some w → vhd w = .var i → p' = p) ∧
        (3 ≤ i → p + 1 = i + (F.length - N)) ∧ (i = 2 → p = 0 → c = .S)) ∧
    (∀ p w i, F[p]? = some w → vhd w = .var i → 1 ≤ i → i ≤ p + 1 ∨ (i = 2 ∧ p = 0 ∧ c = .S)) := by
  obtain ⟨G, j', rfl, hj3, hB, hjG, hx2⟩ := hF
  have hlen : (G ++ tail j' N).length = G.length + (N + 1 - j') := by
    simp [tail_length]
  have hb : ∀ i, 2 ≤ i → i ≤ N → ∃ p, (G ++ tail j' N)[p]? = some (.var i) ∧
      (∀ p' w, (G ++ tail j' N)[p']? = some w → vhd w = .var i → p' = p) ∧
      (3 ≤ i → p + 1 = i + ((G ++ tail j' N).length - N)) ∧ (i = 2 → p = 0 → c = .S) := by
    intro i hi2 hiN
    by_cases hij : j' ≤ i
    · -- `xᵢ` is a tail item
      refine ⟨G.length + (i - j'), ?_, ?_, fun _ => by rw [hlen]; omega, fun _ _ => (by omega : False).elim⟩
      · rw [List.getElem?_append_right (by omega)]
        have : G.length + (i - j') - G.length = i - j' := by omega
        rw [this]
        exact getElem?_tail_of_le hij hiN
      · intro p' w hw hv
        rcases getElem?_tail_split hw with hw | ⟨hp, rfl, _⟩
        · have := below_vhd (hB w hw) hv; omega
        · cases hv; omega
    · -- `x₂` was consumed
      have hj : j' = 3 := by omega
      have hi : i = 2 := by omega
      subst hj hi
      obtain ⟨D, Q, rfl, hD, hQ, hDS⟩ := hx2 rfl
      have eF : D ++ [.var 2, Q ∙ .var 2] ++ tail 3 N = D ++ (.var 2 :: (Q ∙ .var 2) :: tail 3 N) := by
        simp
      refine ⟨D.length, ?_, ?_, fun h => absurd h (by omega), fun _ h0 => hDS ?_⟩
      · rw [eF, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · intro p' w hw hv
        rw [eF] at hw
        by_cases hp : p' < D.length
        · rw [List.getElem?_append_left hp] at hw
          have := below_vhd (hD w (List.mem_of_getElem? hw)) hv; omega
        · rw [List.getElem?_append_right (by omega)] at hw
          match hk : p' - D.length, hw with
          | 0, _ => omega
          | 1, hw =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hw
            subst hw
            have := below_vhd hQ hv; omega
          | k + 2, hw =>
            simp only [List.getElem?_cons_succ] at hw
            have := (getElem?_tail hw).1
            subst this
            simp only [vhd, VTerm.var.injEq] at hv; omega
      · exact List.eq_nil_of_length_eq_zero h0
  refine ⟨by rw [hlen]; omega, hb, ?_⟩
  intro p w i hw hv hi1
  by_cases hi : i = 1
  · exact .inl (by omega)
  by_cases hi' : i = 2
  · subst hi'
    obtain ⟨p₀, _, huniq, -, hS⟩ := hb 2 (Nat.le_refl _) hN
    have := huniq p w hw hv
    subst this
    by_cases h0 : p = 0
    · exact .inr ⟨rfl, h0, hS rfl h0⟩
    · exact .inl (by omega)
  · rcases getElem?_tail_split hw with hw | ⟨hp, rfl, _⟩
    · have := below_vhd (hB w hw) hv; exact (by omega : False).elim
    · cases hv; exact .inl (by omega)

/-! ### Lemma N-IND -/

theorem sstep_append {l l' : List VTerm} (R : List VTerm) (h : sstep l = some l') :
    sstep (l ++ R) = some (l' ++ R) := by
  match l, h with
  | x :: y :: z :: r, h =>
    simp only [sstep] at h
    split at h
    · cases h; simp [sstep, *]
    · cases h

theorem srun_append {c : VTerm} (hc : isOpen c = false) :
    ∀ (k : Nat) {l : List VTerm} (R : List VTerm), Good 2 c l →
      srun k (l ++ R) = (srun k l).map (· ++ R)
  | 0, _, _, _ => rfl
  | k + 1, l, R, hg => by
    have hlen := good_len (Nat.le_refl 2) hg
    match l, hlen, hg with
    | x :: y :: z :: r, _, hg =>
      by_cases hx : vhd x = .S
      · have hs : sstep (x :: y :: z :: r) = some (vargs x ++ z :: (y ∙ z) :: r) := by
          simp [sstep, hx]
        have ih := srun_append hc k R (good_step hc (Nat.le_refl 2) hg hs)
        simp only [srun, sstep_append R hs, hs, Option.bind_some]
        exact ih
      · have hs : sstep (x :: y :: z :: r) = none := by simp [sstep, hx]
        have hs' : sstep (x :: y :: z :: r ++ R) = none := by simp [sstep, hx]
        simp only [srun, hs, hs', Option.bind_none, Option.map_none]

theorem headStep_append_iff {l F R : List VTerm} {v : Nat} (hl : 3 ≤ l.length) :
    HeadStep (l ++ R) v F ↔ ∃ F₂, HeadStep l v F₂ ∧ F = F₂ ++ R := by
  match l, hl with
  | x :: y :: z :: r, _ =>
    constructor
    · rintro ⟨x', y', z', r', e, hx, rfl⟩
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨_, ⟨_, _, _, r, rfl, hx, rfl⟩, by simp⟩
    · rintro ⟨F₂, ⟨x', y', z', r', e, hx, rfl⟩, rfl⟩
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨x, y, z, r ++ R, rfl, hx, by simp⟩

/-- **Lemma N-IND.**  For closed pure-S `c` and `N ≥ 2`, the S-run of `c x₀ ⋯ x_N` is the S-run of
    `c x₀ x₁ x₂` with `x₃ ⋯ x_N` carried untouched below it, and its head step (if any) is the head
    step of the `N = 2` run with the same tail appended.

    Consequently (not stated here as a theorem): whether the run is write-only and its head
    variable do not depend on `N ≥ 2`; if the `N = 2` run ends at `x₀ F₂` with `L₂ = |F₂|`, the
    `N` run ends at `x₀ (F₂ ++ [x₃, …, x_N])`, so `δ = L − N = L₂ − 2` for every `N`, and the head
    relations satisfy `φ^(N) = φ^(2) ∪ {(i, i + δ) : 3 ≤ i ≤ N}` (1-based positions). -/
theorem n_ind {c : VTerm} {N : Nat} (hc : isOpen c = false) (hN : 2 ≤ N) (k : Nat) :
    srun k (vargs c ++ tail 0 N) = (srun k (vargs c ++ tail 0 2)).map (· ++ tail 3 N) ∧
    ∀ l, srun k (vargs c ++ tail 0 2) = some l → ∀ v F,
      (HeadStep (l ++ tail 3 N) v F ↔ ∃ F₂, HeadStep l v F₂ ∧ F = F₂ ++ tail 3 N) := by
  refine ⟨?_, fun l hl v F => headStep_append_iff (by
    have := good_len (Nat.le_refl 2) (good_init hc (Nat.le_refl 2) hl); omega)⟩
  rw [tail_split hN, ← List.append_assoc]
  exact srun_append hc k _ (.inl rfl)


/-! ## 6. Head reduction on terms, and the bridge -/

/-- One head-reduction step on pure-S terms with variables: the S-rule at the head redex
    (shaped like `step?`; see `hstep_emb`).  `none` on a head normal form. -/
def hstep : VTerm → Option VTerm
  | .app f x =>
    match hstep f with
    | some f' => some (f' ∙ x)
    | none =>
      match f with
      | .app (.app .S y) z => some (y ∙ x ∙ (z ∙ x))
      | _ => none
  | _ => none

/-- Exactly `k` head steps. -/
def viter : Nat → VTerm → Option VTerm
  | 0, t => some t
  | k + 1, t => (hstep t).bind (viter k)

/-- `hstep` is an S-step (`VStep`). -/
theorem hstep_sound : ∀ {t u : VTerm}, hstep t = some u → VStep t u
  | .S, _, h => by simp [hstep] at h
  | .var _, _, h => by simp [hstep] at h
  | .app f x, u, h => by
    simp only [hstep] at h
    split at h
    · rename_i f' hf
      cases h
      exact .left x (hstep_sound hf)
    · split at h
      · cases h; exact .S _ _ _
      · cases h

theorem viter_sound : ∀ {k : Nat} {t u : VTerm}, viter k t = some u → VSteps t u
  | 0, t, u, h => by cases h; exact .refl t
  | k + 1, t, u, h => by
    simp only [viter] at h
    cases hs : hstep t with
    | none => rw [hs] at h; cases h
    | some t' => rw [hs] at h; exact .step (hstep_sound hs) (viter_sound h)

/-- A variable-headed term is a head normal form. -/
theorem hstep_var : ∀ {t : VTerm} {v : Nat}, vhd t = .var v → hstep t = none
  | .S, _, h => by cases h
  | .var _, _, _ => rfl
  | .app f x, v, h => by
    have ih := hstep_var (t := f) h
    simp only [hstep, ih]
    split
    · simp [vhd] at h
    · rfl

theorem hstep_foldl : ∀ (r : List VTerm) {t t' : VTerm}, hstep t = some t' →
    hstep (r.foldl (· ∙ ·) t) = some (r.foldl (· ∙ ·) t')
  | [], _, _, h => h
  | w :: r, t, t', h => by
    simp only [List.foldl_cons]
    exact hstep_foldl r (by simp [hstep, h])

/-- The term `S a₁ a₂ ⋯` of an S-state. -/
def sfold (l : List VTerm) : VTerm := l.foldl (· ∙ ·) .S

theorem bridge_sstep {l l' : List VTerm} (h : sstep l = some l') :
    hstep (sfold l) = some (sfold l') := by
  match l, h with
  | x :: y :: z :: r, h =>
    simp only [sstep] at h
    split at h
    · rename_i hS
      cases h
      have e := fold_vargs x
      rw [hS] at e
      simp only [sfold, List.foldl_append, e, List.foldl_cons]
      exact hstep_foldl r rfl
    · cases h

theorem bridge_head {l F : List VTerm} {v : Nat} (h : HeadStep l v F) :
    hstep (sfold l) = some (F.foldl (· ∙ ·) (.var v)) := by
  obtain ⟨x, y, z, r, rfl, hx, rfl⟩ := h
  have e := fold_vargs x
  rw [hx] at e
  simp only [sfold, List.foldl_append, e, List.foldl_cons]
  exact hstep_foldl r rfl

/-- **The bridge.**  Head reduction from a `Good` S-state is the S-run, until (possibly) one head
    step to a variable-headed head normal form, after which it stops. -/
theorem run_terms {N : Nat} {c : VTerm} (hc : isOpen c = false) (hN : 2 ≤ N) :
    ∀ (k : Nat) {l : List VTerm} {u : VTerm}, Good N c l → viter k (sfold l) = some u →
      (∃ l', srun k l = some l' ∧ u = sfold l') ∨
      (∃ k' l' v F, k' < k ∧ srun k' l = some l' ∧ HeadStep l' v F ∧
        u = F.foldl (· ∙ ·) (.var v))
  | 0, l, u, _, h => by cases h; exact .inl ⟨l, rfl, rfl⟩
  | k + 1, l, u, hg, h => by
    have hlen := good_len hN hg
    match l, hlen, hg, h with
    | x :: y :: z :: r, _, hg, h =>
      rcases vhd_atom x with hS | ⟨v, hv⟩
      · have hs : sstep (x :: y :: z :: r) = some (vargs x ++ z :: (y ∙ z) :: r) := by
          simp [sstep, hS]
        simp only [viter, bridge_sstep hs, Option.bind_some] at h
        rcases run_terms hc hN k (good_step hc hN hg hs) h with
          ⟨l', h1, h2⟩ | ⟨k', l', v', F, hk, h1, h2, h3⟩
        · exact .inl ⟨l', by simp only [srun, hs, Option.bind_some]; exact h1, h2⟩
        · exact .inr ⟨k' + 1, l', v', F, by omega,
            by simp only [srun, hs, Option.bind_some]; exact h1, h2, h3⟩
      · have hh : HeadStep (x :: y :: z :: r) v (vargs x ++ z :: (y ∙ z) :: r) :=
          ⟨x, y, z, r, rfl, hv, rfl⟩
        simp only [viter, bridge_head hh, Option.bind_some] at h
        cases k with
        | zero => cases h; exact .inr ⟨0, _, v, _, by omega, rfl, hh, rfl⟩
        | succ k =>
          have hn := hstep_var (t := (vargs x ++ z :: (y ∙ z) :: r).foldl (· ∙ ·) (.var v))
            (by rw [vhd_foldl]; rfl)
          simp only [viter] at h
          rw [hn] at h
          cases h

/-- `c x₀ x₁ ⋯ x_N` with `xᵢ = var i`. -/
def frameTerm (c : VTerm) (N : Nat) : VTerm := (tail 0 N).foldl (· ∙ ·) c

theorem frameTerm_eq {c : VTerm} {N : Nat} (hc : isOpen c = false) :
    frameTerm c N = sfold (vargs c ++ tail 0 N) := by
  have e := fold_vargs c
  rw [vhd_of_closed hc] at e
  simp only [frameTerm, sfold, List.foldl_append, e]

/-- A head normal form reached from `c x₀ ⋯ x_N` with a variable at its head comes from a head
    step of an S-state of the run, and its arguments are that step's items. -/
theorem hnf_of_viter {c u : VTerm} {N k v : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var v) :
    ∃ k' l, srun k' (vargs c ++ tail 0 N) = some l ∧ HeadStep l v (vargs u) := by
  rw [frameTerm_eq hc] at h
  rcases run_terms hc hN k (.inl rfl) h with ⟨l', -, rfl⟩ | ⟨k', l', v', F, -, h1, h2, rfl⟩
  · rw [sfold, vhd_foldl] at hv; cases hv
  · rw [vhd_foldl] at hv
    cases hv
    refine ⟨k', l', h1, ?_⟩
    rw [vargs_foldl]
    simpa [vargs] using h2

/-! ## 7. Headline theorems on head reduction -/

/-- **Corollary FIRST-HEAD.**  Let `c` be a closed pure-S term (`isOpen c = false`) and `N ≥ 2`.
    If head reduction (`viter k`, `k` head steps) of `c x₀ x₁ ⋯ x_N` (`xᵢ = var i`) reaches a term
    `u` whose head is a variable `xᵥ`, then `v = 0` or `v = 1`. -/
theorem first_head {c u : VTerm} {N k v : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var v) : v ≤ 1 := by
  obtain ⟨k', l, hl, hh⟩ := hnf_of_viter hc hN h hv
  exact first_head_frame hc hN (good_init hc hN hl) hh

/-- **Theorem MONO 1–2.**  Let `c` be a closed pure-S term and `N ≥ 2`, and let head reduction of
    `c x₀ x₁ ⋯ x_N` reach (after `k` head steps) a term `u = x₀ F₁ ⋯ F_L` (write-only), with
    `F = vargs u`.  Positions below are 0-based (`F[p]` is `F_{p+1}`).
    1. `N ≤ L`, i.e. `δ = L − N ≥ 0`.
    2. For `2 ≤ i ≤ N`, exactly one `F_p` is `xᵢ`-headed, and it is the bare `xᵢ`; for `i ≥ 3` its
       1-based position is `i + δ`; for `i = 2` its 1-based position is 1 iff `c = S`.
    3. Every `xᵢ`-headed `F_p` with `i ≥ 1` has 1-based position `≥ i`, except `x₂` at position 1,
       which occurs exactly for `c = S`.
    MONO puts no constraint on the number of `x₁`-headed entries. -/
theorem mono {c u : VTerm} {N k : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var 0) :
    N ≤ (vargs u).length ∧
    (∀ i, 2 ≤ i → i ≤ N → ∃ p, (vargs u)[p]? = some (.var i) ∧
        (∀ p' w, (vargs u)[p']? = some w → vhd w = .var i → p' = p) ∧
        (3 ≤ i → p + 1 = i + ((vargs u).length - N)) ∧ (i = 2 → (p = 0 ↔ c = .S))) ∧
    (∀ p w i, (vargs u)[p]? = some w → vhd w = .var i → 1 ≤ i →
        i ≤ p + 1 ∨ (i = 2 ∧ p = 0 ∧ c = .S)) := by
  obtain ⟨k', l, hl, hh⟩ := hnf_of_viter hc hN h hv
  obtain ⟨hL, hb, hc3⟩ := positions hN (mono_frame hc hN (good_init hc hN hl) hh)
  refine ⟨hL, fun i hi2 hiN => ?_, hc3⟩
  obtain ⟨p, hp, huniq, h3, h2⟩ := hb i hi2 hiN
  refine ⟨p, hp, huniq, h3, fun hi => ⟨h2 hi, fun hcS => ?_⟩⟩
  subst hi hcS
  obtain ⟨-, -, hF⟩ := run_S hN hl hh
  exact (huniq 0 (.var 2) (by rw [hF]; rfl) rfl).symm

/-- MONO in the form used by HEAD-MOD2: with `f(i) = max(i, 2)`, every head pair `(i, p)` of a
    write-only run (1-based `p`, `i ≥ 1`) has `f(i) ≤ f(p)`, i.e. `φ_c ∈ M_f`. -/
theorem mono_mf {c u : VTerm} {N k : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var 0) :
    ∀ p w i, (vargs u)[p]? = some w → vhd w = .var i → 1 ≤ i → max i 2 ≤ max (p + 1) 2 := by
  intro p w i hw hwi hi
  rcases (mono hc hN h hv).2.2 p w i hw hwi hi with h1 | ⟨rfl, rfl, -⟩
  · exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · decide

/-! ## 8. Corollaries added after the Wizard review (F1, F2, F5) -/

/-- **MONO, structural form, on head reduction** (F1).  Let `c` be closed pure S, `N ≥ 2`, and let
    head reduction of `c x₀ ⋯ x_N` reach `u = x₀ F₁ ⋯ F_L` (`F = vargs u`).  Then
    `F = G ++ [x_{j'}, …, x_N]` with `j' ≤ 3` the number of consumed variables, the variables of
    `G` below `j'`, `j' ≤ |G| + 1`, and, if `x₂` is consumed (`j' = 3`),
    `G = D ++ [x₂, Q x₂]` with the variables of `D` and `Q` among `x₀, x₁` and `D = []` only for
    `c = S`. -/
theorem mono_struct {c u : VTerm} {N k : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var 0) :
    ∃ G j', vargs u = G ++ tail j' N ∧ j' ≤ 3 ∧ (∀ g ∈ G, Below j' g) ∧ j' ≤ G.length + 1 ∧
      (j' = 3 → ∃ D Q, G = D ++ [.var 2, Q ∙ .var 2] ∧ (∀ d ∈ D, Below 2 d) ∧ Below 2 Q ∧
        (D = [] → c = .S)) := by
  obtain ⟨k', l, hl, hh⟩ := hnf_of_viter hc hN h hv
  exact mono_frame hc hN (good_init hc hN hl) hh

/-- **The position of `x₂`** (F1).  In a write-only run of closed pure-S `c` on `x₀ ⋯ x_N`
    (`N ≥ 2`), ending at `u = x₀ F₁ ⋯ F_L`, either `x₂` is not consumed and the bare `x₂` sits at
    0-based position `p` with `p + 1 = 2 + (L − N)` (the same shift `δ` as every `xᵢ`, `i ≥ 3`), or
    `x₂` is consumed and `F = D ++ [x₂, Q x₂] ++ [x₃, …, x_N]` with the variables of `D` and `Q`
    among `x₀, x₁` and `D = []` only for `c = S`. -/
theorem mono_x2 {c u : VTerm} {N k : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hv : vhd u = .var 0) :
    (∃ p, (vargs u)[p]? = some (.var 2) ∧ p + 1 = 2 + ((vargs u).length - N)) ∨
    (∃ D Q, vargs u = D ++ .var 2 :: (Q ∙ .var 2) :: tail 3 N ∧ (∀ d ∈ D, Below 2 d) ∧
      Below 2 Q ∧ (D = [] → c = .S)) := by
  obtain ⟨G, j', hF, hj3, -, hjG, hx2⟩ := mono_struct hc hN h hv
  by_cases hj : j' = 3
  · obtain ⟨D, Q, rfl, hD, hQ, hDS⟩ := hx2 hj
    subst hj
    exact .inr ⟨D, Q, by rw [hF]; simp, hD, hQ, hDS⟩
  · refine .inl ⟨G.length + (2 - j'), ?_, ?_⟩
    · rw [hF, List.getElem?_append_right (by omega)]
      have e : G.length + (2 - j') - G.length = 2 - j' := by omega
      rw [e]
      exact getElem?_tail_of_le (by omega) hN
    · rw [hF, List.length_append, tail_length]
      omega

/-- **FIRST-HEAD, unconditional form** (F2).  Let `c` be closed pure S and `N ≥ 2`.  If head
    reduction of `c x₀ ⋯ x_N` reaches a head normal form `u` (`hstep u = none`), then the head of
    `u` is a variable `xᵥ` with `v ≤ 1`: never `S`, and never `x₂, …, x_N`. -/
theorem hnf_head {c u : VTerm} {N k : Nat} (hc : isOpen c = false) (hN : 2 ≤ N)
    (h : viter k (frameTerm c N) = some u) (hn : hstep u = none) :
    ∃ v, v ≤ 1 ∧ vhd u = .var v := by
  have h' := h
  rw [frameTerm_eq hc] at h'
  rcases run_terms hc hN k (.inl rfl) h' with ⟨l', h1, rfl⟩ | ⟨k', l', v, F, -, -, -, rfl⟩
  · exfalso
    have hlen0 := good_len hN (good_init hc hN h1)
    have hlen : 3 ≤ l'.length := by omega
    clear h1 h h' hlen0
    match l', hlen, hn with
    | x :: y :: z :: r, _, hn =>
      rcases vhd_atom x with hS | ⟨v, hv⟩
      · have hs : sstep (x :: y :: z :: r) = some (vargs x ++ z :: (y ∙ z) :: r) := by
          simp [sstep, hS]
        rw [bridge_sstep hs] at hn
        cases hn
      · rw [bridge_head ⟨x, y, z, r, rfl, hv, rfl⟩] at hn
        cases hn
  · have hv : vhd (F.foldl (· ∙ ·) (.var v)) = .var v := by rw [vhd_foldl]; rfl
    exact ⟨v, first_head hc hN h hv, hv⟩

/-- **`hstep` is `step?` on pure-S terms** (F5): for pure-S `t`,
    `hstep (emb t) = (step? t).map emb`, where `step?` is the fuel interpreter's contraction
    (`Ski/Fuel.lean`) and `emb` is the embedding `Term → VTerm` of `PureSBasics.Open`. -/
theorem hstep_emb : ∀ {t : Term}, HnfS.PureS t → hstep (emb t) = (step? t).map emb
  | .S, _ => rfl
  | .K, h => absurd h HnfS.PureS.not_K
  | .I, h => absurd h HnfS.PureS.not_I
  | .app f x, h => by
    have ih := hstep_emb h.app_inv.1
    have hf := h.app_inv.1
    simp only [emb, hstep, step?, ih]
    cases hs : step? f with
    | some f' => rfl
    | none =>
      simp only [Option.map_none]
      match f, hf with
      | .S, _ => rfl
      | .app .S y, _ => rfl
      | .app (.app .S y) z, _ => rfl
      | .app (.app (.app a b) y) z, _ => rfl
      | .app (.app .K y) z, hf => exact absurd hf.app_inv.1.app_inv.1 HnfS.PureS.not_K
      | .app (.app .I y) z, hf => exact absurd hf.app_inv.1.app_inv.1 HnfS.PureS.not_I
      | .app .K y, hf => exact absurd hf.app_inv.1 HnfS.PureS.not_K
      | .app .I y, hf => exact absurd hf.app_inv.1 HnfS.PureS.not_I

/-! ## Sanity checks (kernel evaluation) -/

/-- `S x₀ x₁ x₂ → x₀ x₂ (x₁ x₂)`: write-only, with `x₂` at 1-based position 1. -/
example : viter 1 (frameTerm .S 2) = some (.var 0 ∙ .var 2 ∙ (.var 1 ∙ .var 2)) := rfl

/-- `S S x₀ x₁ x₂ → S x₁ (x₀ x₁) x₂ → x₁ x₂ (x₀ x₁ x₂)`: the head is `x₁` (seating). -/
example : viter 2 (frameTerm (.S ∙ .S) 2) =
    some (.var 1 ∙ .var 2 ∙ (.var 0 ∙ .var 1 ∙ .var 2)) := rfl

end WriteOnlyMono
