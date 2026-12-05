import Ski.WriteOnlyMono

/-!
# The lazy bare machine and LOOKAHEAD for pure S (UNIV-P4-BARE-PROOF §10.2–10.3)

Notes: `notes/UNIV-P4-BARE-PROOF.md` §10.2–10.3 and the Wizard review of §10 appended to that
file (corrected Ω-BARE, FIRST-TOUCH strong form, `ω₀ ≠ 1`, corrected FRESH).

## The machine (`BState`, `Aux`, `Pull`, `SStep`, `Read`, `Path`)
Terms are `PureSBasics.Open.VTerm` (pure S with variables).  Position `i ≥ 1` of the word is the
variable `var i`.  A state `⟨h, s, L, k⟩` is a head `h`, a stack `s` (top first, so the term is
`h s₁ s₂ ⋯`), the number `L` of pulled positions, and the number `k = |w|` of known positions.
The cells are an arbitrary function `cell : ℕ → VTerm` of closed terms (`Cells cell`); position `i`
holds `cell i`, so every word, finite prefix or infinite, is covered.  The moves are:
* `Aux.unfold`: `⟨f x, s⟩ → ⟨f, x :: s⟩` (unfolding an application at the head; not a step);
* `Aux.known`: `⟨xᵢ, s⟩ → ⟨cell i, s⟩` when `i ≤ k` (a known position; not a step);
* `Pull.pull`: at head `S` with fewer than 3 stack items, append `x_{L+1}` at the bottom, `L := L+1`;
* `SStep.step`: `⟨S, a₁ :: a₂ :: a₃ :: r⟩ → ⟨a₁, a₃ :: (a₂ a₃) :: r⟩` (the S-rule; the only *step*);
* `Read.read`: at head `x_j` with `j > k` (a *read event*), the word is extended to length `j`:
  `k := j`.  The head `x_j` is then known and `Aux.known` substitutes `cell j`.
`Path cell n m σ τ` is a run from `σ` to `τ` with exactly `n` S-steps and `m` read moves.
`Init` is the start: a closed reader `R` gives `⟨R, [], 0, 0⟩`; `R = none` gives
`⟨x₁, [], 1, 0⟩`, the read event of `x₁` at the empty word (`modp_lib.BareM` starts the same way:
its node for the empty word is that read event, with `L = 1`).  `Reach cell σ`: `σ` is reached
from a start.  A *segment* is a run with no read move.  Along a run `k` only grows and each read
raises it by at least one (`path_mono`), so a run whose end points have the same `k` contains no
read move.  `move_det`: the machine is deterministic.  `sstep_agree`, `srun_agree`,
`headStep_agree` are one-directional: each `WriteOnlyMono.sstep`/`srun`/`HeadStep` gives a run of
the machine with no pull (and with `move_det`, the machine's run from that state is that one).
The converse is not stated as a theorem.

## Counts
`occ q t`: `t` contains a variable `v` with `q v`.  `above k t`: `t` contains a position `> k`
(an *unknown* position, i.e. `t` is open relative to `k`).  `hasVar x t`: `t` contains `x`.
`cnt p l`: the number of items of `l` satisfying `p`.  `wt p σ = [p σ.h] + cnt p σ.s` counts the
head as well; at an S-state (head `S`) it equals the stack count.  The notes' `ω` at an S-state is
`cnt (above k) σ.s`; `ω₀` at a read event of `x_j` is `cnt (above j) σ.s`; `c_x` is
`wt (hasVar x)`.

## Results
`drain` (DRAIN), `omega_path`/`omega_bare`/`omega_pull` (Ω-BARE, corrected), `pull_budget`
(PULL-BUDGET), `copy` (COPY), `first_touch`/`first_touch_step`/`touched` (FIRST-TOUCH, strong form),
`split` (SPLIT, simplified), `omega0_ne_one` (`ω₀ ≠ 1`), **`lookahead`** (Theorem LOOKAHEAD),
`pull_soon` (PULL-SOON), `fresh` (FRESH, corrected).  The engine is the state invariant `Inv`,
preserved by every move (`inv_path`) and true at every reachable state (`inv_reach`).

Scope: the identification of this machine with `modp_lib.BareM` (and `bp2_lib.IBareM`, and the
Wizard's `wb.py`) is by reading the code, not proved; their step, stack and arena caps are not
modelled (the machine here runs unboundedly).  Nothing here concerns liveness, chains or BARE-NMC.
-/

namespace BareLookahead
open PureSBasics.Open
open WriteOnlyMono (vhd vargs isOpen Below sstep srun HeadStep below_of_closed below_mono
  toNat_or_left)

local infixl:70 " ∙ " => VTerm.app

/-! ## 1. Occurrence counts -/

/-- `occ q t`: the term `t` contains a variable `v` with `q v = true`. -/
def occ (q : Nat → Bool) : VTerm → Bool
  | .S => false
  | .var v => q v
  | .app f x => occ q f || occ q x

/-- `above k t`: `t` contains a position `> k` (an unknown position when `k = |w|`). -/
abbrev above (k : Nat) : VTerm → Bool := occ (fun v => decide (k < v))

/-- `hasVar x t`: `t` contains the variable `x`. -/
abbrev hasVar (x : Nat) : VTerm → Bool := occ (fun v => decide (v = x))

/-- The number of items of a list satisfying `p`. -/
def cnt (p : VTerm → Bool) : List VTerm → Nat
  | [] => 0
  | w :: ws => (p w).toNat + cnt p ws

theorem cnt_append (p : VTerm → Bool) : ∀ a b : List VTerm, cnt p (a ++ b) = cnt p a + cnt p b
  | [], b => by simp [cnt]
  | w :: a, b => by simp only [List.cons_append, cnt, cnt_append p a b]; omega

theorem cnt_le_length (p : VTerm → Bool) : ∀ l : List VTerm, cnt p l ≤ l.length
  | [] => Nat.le_refl _
  | w :: l => by
    have := cnt_le_length p l
    have := Bool.toNat_le (p w)
    simp only [cnt, List.length_cons]
    omega

theorem cnt_mono {p p' : VTerm → Bool} (h : ∀ w, p w = true → p' w = true) :
    ∀ l : List VTerm, cnt p l ≤ cnt p' l
  | [] => Nat.le_refl _
  | w :: l => by
    have := cnt_mono h l
    have : (p w).toNat ≤ (p' w).toNat := by
      cases hw : p w
      · exact Nat.zero_le _
      · rw [h w hw]; exact Nat.le_refl _
    simp only [cnt]
    omega

theorem cnt_eq_zero {p : VTerm → Bool} : ∀ {l : List VTerm}, (∀ w ∈ l, p w = false) → cnt p l = 0
  | [], _ => rfl
  | w :: l, h => by
    simp only [cnt, h w (List.mem_cons_self ..),
      cnt_eq_zero (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    rfl

theorem occ_closed (q : Nat → Bool) : ∀ {t : VTerm}, isOpen t = false → occ q t = false
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app f x, h => by
    simp only [isOpen, Bool.or_eq_false_iff] at h
    simp only [occ, occ_closed q h.1, occ_closed q h.2, Bool.or_false]

theorem occ_below {q : Nat → Bool} {m : Nat} (hq : ∀ v, v < m → q v = false) :
    ∀ {t : VTerm}, Below m t → occ q t = false
  | .S, _ => rfl
  | .var v, h => hq v h
  | .app _ _, h => by simp only [occ, occ_below hq h.1, occ_below hq h.2, Bool.or_false]

theorem occ_imp {q q' : Nat → Bool} (hq : ∀ v, q v = true → q' v = true) :
    ∀ {t : VTerm}, occ q t = true → occ q' t = true
  | .S, h => h
  | .var v, h => hq v h
  | .app _ _, h => by
    simp only [occ, Bool.or_eq_true] at h ⊢
    exact h.imp (occ_imp hq) (occ_imp hq)

theorem toNat_or_le (a b : Bool) : (a || b).toNat ≤ a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

/-- An item containing `x` contains a position `> j` when `j < x`. -/
theorem hasVar_above {j x : Nat} (h : j < x) : ∀ w, hasVar x w = true → above j w = true :=
  fun _ => occ_imp (fun v hv => by
    have : v = x := of_decide_eq_true hv
    exact decide_eq_true (by omega))

/-! ## 2. The lazy bare machine -/

/-- A state: head `h`, stack `s` (top first), `L` pulled positions, `k` known positions. -/
structure BState where
  h : VTerm
  s : List VTerm
  L : Nat
  k : Nat

/-- Every cell is closed. -/
def Cells (cell : Nat → VTerm) : Prop := ∀ i, isOpen (cell i) = false

/-- The moves that are not steps: unfolding the head, and substituting a known position. -/
inductive Aux (cell : Nat → VTerm) : BState → BState → Prop
  | unfold (f x : VTerm) (s : List VTerm) (L k : Nat) :
      Aux cell ⟨f ∙ x, s, L, k⟩ ⟨f, x :: s, L, k⟩
  | known (i : Nat) (s : List VTerm) (L k : Nat) :
      i ≤ k → Aux cell ⟨.var i, s, L, k⟩ ⟨cell i, s, L, k⟩

/-- The pull: at head `S` with fewer than 3 items, `x_{L+1}` goes to the bottom. -/
inductive Pull : BState → BState → Prop
  | pull (s : List VTerm) (L k : Nat) :
      s.length < 3 → Pull ⟨.S, s, L, k⟩ ⟨.S, s ++ [.var (L + 1)], L + 1, k⟩

/-- The S-step `S a₁ a₂ a₃ r⃗ → a₁ a₃ (a₂ a₃) r⃗`. -/
inductive SStep : BState → BState → Prop
  | step (a b c : VTerm) (r : List VTerm) (L k : Nat) :
      SStep ⟨.S, a :: b :: c :: r, L, k⟩ ⟨a, c :: (b ∙ c) :: r, L, k⟩

/-- The read move at a read event (head `x_j`, `j > k`): the known prefix becomes `j` long. -/
inductive Read : BState → BState → Prop
  | read (j : Nat) (s : List VTerm) (L k : Nat) :
      k < j → Read ⟨.var j, s, L, k⟩ ⟨.var j, s, L, j⟩

/-- One move of any kind. -/
def Move (cell : Nat → VTerm) (σ τ : BState) : Prop :=
  Aux cell σ τ ∨ Pull σ τ ∨ SStep σ τ ∨ Read σ τ

/-- `Path cell n m σ τ`: a run from `σ` to `τ` with `n` S-steps and `m` read moves. -/
inductive Path (cell : Nat → VTerm) : Nat → Nat → BState → BState → Prop
  | refl (σ : BState) : Path cell 0 0 σ σ
  | aux {n m : Nat} {σ τ υ : BState} : Path cell n m σ τ → Aux cell τ υ → Path cell n m σ υ
  | pull {n m : Nat} {σ τ υ : BState} : Path cell n m σ τ → Pull τ υ → Path cell n m σ υ
  | step {n m : Nat} {σ τ υ : BState} : Path cell n m σ τ → SStep τ υ → Path cell (n + 1) m σ υ
  | read {n m : Nat} {σ τ υ : BState} : Path cell n m σ τ → Read τ υ → Path cell n (m + 1) σ υ

/-- The start states: a closed reader `R`, or `R = none` (the read state of `x₁`). -/
inductive Init : BState → Prop
  | reader (R : VTerm) : isOpen R = false → Init ⟨R, [], 0, 0⟩
  | none : Init ⟨.var 1, [], 1, 0⟩

/-- `σ` is reached from a start state. -/
def Reach (cell : Nat → VTerm) (σ : BState) : Prop :=
  ∃ σ₀ n m, Init σ₀ ∧ Path cell n m σ₀ σ

variable {cell : Nat → VTerm}

theorem Path.trans {n m n' m' : Nat} {σ τ υ : BState} (p : Path cell n m σ τ)
    (p' : Path cell n' m' τ υ) : Path cell (n + n') (m + m') σ υ := by
  induction p' with
  | refl => exact p
  | aux _ x ih => exact .aux (ih p) x
  | pull _ x ih => exact .pull (ih p) x
  | step _ x ih => exact .step (ih p) x
  | read _ x ih => exact .read (ih p) x

theorem Reach.path {σ τ : BState} {n m : Nat} (h : Reach cell σ) (p : Path cell n m σ τ) :
    Reach cell τ := by
  obtain ⟨σ₀, n₀, m₀, hi, p₀⟩ := h
  exact ⟨σ₀, _, _, hi, p₀.trans p⟩

theorem Aux.fields {σ τ : BState} (x : Aux cell σ τ) : τ.L = σ.L ∧ τ.k = σ.k := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem Pull.fields {σ τ : BState} (x : Pull σ τ) :
    τ.L = σ.L + 1 ∧ τ.k = σ.k ∧ σ.h = .S ∧ σ.s.length < 3 := by
  cases x with
  | pull s L k h => exact ⟨rfl, rfl, rfl, h⟩

theorem SStep.fields {σ τ : BState} (x : SStep σ τ) : τ.L = σ.L ∧ τ.k = σ.k ∧ σ.h = .S := by
  cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem Read.fields {σ τ : BState} (x : Read σ τ) :
    τ.L = σ.L ∧ σ.k < τ.k ∧ τ.h = σ.h ∧ τ.s = σ.s := by
  cases x with
  | read j s L k h => exact ⟨rfl, h, rfl, rfl⟩

/-- Along a run, `L` does not decrease, and each read move raises `k` by at least one. -/
theorem path_mono {n m : Nat} {σ τ : BState} (p : Path cell n m σ τ) :
    σ.L ≤ τ.L ∧ σ.k + m ≤ τ.k := by
  induction p with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | aux _ x ih =>
    obtain ⟨h1, h2⟩ := x.fields
    exact ⟨by omega, by omega⟩
  | pull _ x ih =>
    obtain ⟨h1, h2, -, -⟩ := x.fields
    exact ⟨by omega, by omega⟩
  | step _ x ih =>
    obtain ⟨h1, h2, -⟩ := x.fields
    exact ⟨by omega, by omega⟩
  | read _ x ih =>
    obtain ⟨h1, h2, -, -⟩ := x.fields
    exact ⟨by omega, by omega⟩

/-- **Determinism.** Each state has at most one successor. -/
theorem move_det {σ τ₁ τ₂ : BState} (h₁ : Move cell σ τ₁) (h₂ : Move cell σ τ₂) : τ₁ = τ₂ := by
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;>
    cases h₁ <;> cases h₂ <;>
    first | rfl | (exfalso; omega) | (exfalso; simp only [List.length_cons] at *; omega)

/-! ## 3. Agreement with `WriteOnlyMono.sstep` when no pull happens -/

/-- Unfolding a head term `t` puts its arguments on the stack: no step, pull or read. -/
theorem unfold_path (t : VTerm) (s : List VTerm) (L k : Nat) :
    Path cell 0 0 ⟨t, s, L, k⟩ ⟨vhd t, vargs t ++ s, L, k⟩ := by
  induction t generalizing s with
  | S => exact .refl _
  | var v => exact .refl _
  | app f x ihf _ =>
    have h := (Path.aux (Path.refl _) (Aux.unfold (cell := cell) f x s L k)).trans (ihf (x :: s))
    have e : vargs (f ∙ x) ++ s = vargs f ++ x :: s := by simp [vargs]
    rw [e]
    exact h

/-- **Agreement (one step), one direction.** If `WriteOnlyMono.sstep l = some l'`, this gives a
    run of the machine from the S-state `⟨S, l⟩` to the S-state `⟨S, l'⟩` with one S-step, made
    of that step and unfoldings: no pull, no known substitution and no read (`L` and `k`
    unchanged).  The converse is not stated; `move_det` says each state has at most one
    successor, but the uniqueness of this run is not proved as a separate theorem. -/
theorem sstep_agree {l l' : List VTerm} (L k : Nat) (h : sstep l = some l') :
    Path cell 1 0 ⟨.S, l, L, k⟩ ⟨.S, l', L, k⟩ := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp only [sstep, reduceCtorEq] at h
  split at h
  case isFalse => cases h
  case isTrue hS =>
    cases h
    have p := (Path.step (Path.refl _) (SStep.step a b c r L k)).trans
      (unfold_path (cell := cell) a (c :: (b ∙ c) :: r) L k)
    rw [hS] at p
    exact p

/-- **Agreement (head step), one direction.** `WriteOnlyMono.HeadStep l v F` gives a run of the
    machine from `⟨S, l⟩` to the state with head `x_v` and stack `F`: one S-step and unfoldings,
    no pull. -/
theorem headStep_agree {l F : List VTerm} {v : Nat} (L k : Nat) (h : HeadStep l v F) :
    Path cell 1 0 ⟨.S, l, L, k⟩ ⟨.var v, F, L, k⟩ := by
  obtain ⟨a, b, c, r, rfl, hv, rfl⟩ := h
  have p := (Path.step (Path.refl _) (SStep.step a b c r L k)).trans
    (unfold_path (cell := cell) a (c :: (b ∙ c) :: r) L k)
  rw [hv] at p
  exact p

/-- **Agreement (runs), one direction.** `WriteOnlyMono.srun n l = some l'` gives a machine run
    of exactly `n` S-steps from `⟨S, l⟩` to `⟨S, l'⟩` with no pull and no read. -/
theorem srun_agree {n : Nat} {l l' : List VTerm} (L k : Nat) (h : srun n l = some l') :
    Path cell n 0 ⟨.S, l, L, k⟩ ⟨.S, l', L, k⟩ := by
  induction n generalizing l with
  | zero =>
    simp only [srun, Option.some.injEq] at h
    subst h
    exact .refl _
  | succ n ih =>
    simp only [srun] at h
    cases hs : sstep l with
    | none => rw [hs] at h; cases h
    | some l₁ =>
      rw [hs, Option.bind_some] at h
      have p := (sstep_agree (cell := cell) L k hs).trans (ih h)
      rw [Nat.add_comm 1 n] at p
      exact p

/-! ## 4. Weights along moves -/

/-- `wt p σ`: the head and the stack items satisfying `p`. -/
def wt (p : VTerm → Bool) (σ : BState) : Nat := (p σ.h).toNat + cnt p σ.s

theorem wt_of_S {p : VTerm → Bool} {σ : BState} (hp : p .S = false) (h : σ.h = .S) :
    wt p σ = cnt p σ.s := by
  simp [wt, h, hp]

theorem wt_aux (hc : Cells cell) {q : Nat → Bool} {σ τ : BState} (x : Aux cell σ τ)
    (hq : ∀ i, i ≤ σ.k → q i = false) : wt (occ q) σ ≤ wt (occ q) τ := by
  cases x with
  | unfold f x s L k =>
    simp only [wt, occ, cnt]
    have := toNat_or_le (occ q f) (occ q x)
    omega
  | known i s L k hi =>
    simp only [wt, occ, hq i hi, occ_closed q (hc i), Bool.toNat_false]
    omega

theorem wt_pull {q : Nat → Bool} {σ τ : BState} (x : Pull σ τ) :
    wt (occ q) τ = wt (occ q) σ + (q (σ.L + 1)).toNat := by
  cases x with
  | pull s L k _ =>
    simp only [wt, occ, cnt_append, cnt, Bool.toNat_false]
    omega

theorem wt_sstep {q : Nat → Bool} {σ τ : BState} (x : SStep σ τ) :
    wt (occ q) σ ≤ wt (occ q) τ := by
  cases x with
  | step a b c r L k =>
    simp only [wt, occ, cnt, Bool.toNat_false]
    have := toNat_or_left (occ q b) (occ q c)
    omega

theorem wt_read {p : VTerm → Bool} {σ τ : BState} (x : Read σ τ) : wt p τ = wt p σ := by
  cases x; rfl

/-- No move except a known substitution of a `q`-variable lowers `wt (occ q)`. -/
theorem wt_path (hc : Cells cell) {q : Nat → Bool} {n m : Nat} {σ σ' : BState}
    (p : Path cell n m σ σ') : (∀ i, i ≤ σ'.k → q i = false) → wt (occ q) σ ≤ wt (occ q) σ' := by
  induction p with
  | refl => intro _; exact Nat.le_refl _
  | aux _ x ih =>
    intro hq
    have := x.fields
    exact Nat.le_trans (ih (fun i hi => hq i (by omega))) (wt_aux hc x (fun i hi => hq i (by omega)))
  | pull _ x ih =>
    intro hq
    have := x.fields
    have := wt_pull (q := q) x
    have := ih (fun i hi => hq i (by omega))
    omega
  | step _ x ih =>
    intro hq
    have := x.fields
    exact Nat.le_trans (ih (fun i hi => hq i (by omega))) (wt_sstep x)
  | read _ x ih =>
    intro hq
    have := x.fields
    rw [wt_read x]
    exact ih (fun i hi => hq i (by omega))

/-! ## 5. DRAIN -/

/-- The depth after unfolding the head: stack items plus head arguments. -/
def dep (σ : BState) : Nat := σ.s.length + (vargs σ.h).length

theorem dep_path {n m : Nat} {σ σ' : BState} (p : Path cell n m σ σ') : dep σ ≤ dep σ' + n := by
  induction p with
  | refl => exact Nat.le_add_right _ _
  | aux _ x ih =>
    cases x with
    | unfold f x s L k =>
      simp only [dep, vargs, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
    | known i s L k _ => simp only [dep, vargs, List.length_nil] at ih ⊢; omega
  | pull _ x ih =>
    cases x with
    | pull s L k _ =>
      simp only [dep, vargs, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
  | step _ x ih =>
    cases x with
    | step a b c r L k => simp only [dep, vargs, List.length_cons, List.length_nil] at ih ⊢; omega
  | read _ x ih =>
    cases x with
    | read j s L k _ => simpa [dep] using ih

/-- **Lemma DRAIN.** Let `σ` be an S-state (head `S`) of depth `δ = |σ.s|`, and let a run of `n`
    S-steps (pulls, unfoldings, known substitutions and read moves in between are allowed) lead
    to a state `σ'` at which a pull is taken.  Then `δ ≤ 2 + n`. -/
theorem drain {n m : Nat} {σ σ' σ'' : BState} (hS : σ.h = .S) (p : Path cell n m σ σ')
    (hp : Pull σ' σ'') : σ.s.length ≤ 2 + n := by
  have h := dep_path p
  obtain ⟨-, -, hS', hlen⟩ := hp.fields
  simp only [dep, hS, hS', vargs, List.length_nil] at h
  omega

/-! ## 6. Ω-BARE and PULL-BUDGET -/

/-- **Ω-BARE, head-inclusive form.** Along a run inside one segment (`σ'.k = σ.k`, i.e. no read
    move) from a state with `σ.k ≤ σ.L`, the number of open items (relative to `k`), counting
    the head as an item, grows by at least the number of pulls `σ'.L − σ.L`.  No step is
    excluded: the last S-step of a segment only moves an open item into the head. -/
theorem omega_path (hc : Cells cell) {n m : Nat} {σ σ' : BState} (p : Path cell n m σ σ') :
    σ'.k = σ.k → σ.k ≤ σ.L → wt (above σ.k) σ + (σ'.L - σ.L) ≤ wt (above σ.k) σ' := by
  induction p with
  | refl => intro _ _; omega
  | @aux n m σ τ υ p x ih =>
    intro hk hkL
    have := x.fields
    have := (path_mono p).1
    have h1 := ih (by omega) hkL
    have h2 : wt (above σ.k) τ ≤ wt (above σ.k) υ :=
      wt_aux hc x (fun i hi => decide_eq_false (by omega))
    omega
  | @pull n m σ τ υ p x ih =>
    intro hk hkL
    have hf := x.fields
    have := (path_mono p).1
    have h1 := ih (by omega) hkL
    have h2 : wt (above σ.k) υ = wt (above σ.k) τ + 1 := by
      have h2 := wt_pull (q := fun v => decide (σ.k < v)) x
      rw [decide_eq_true (by omega : σ.k < τ.L + 1)] at h2
      exact h2
    omega
  | @step n m σ τ υ p x ih =>
    intro hk hkL
    have := x.fields
    have h1 := ih (by omega) hkL
    have h2 : wt (above σ.k) τ ≤ wt (above σ.k) υ := wt_sstep x
    omega
  | @read n m σ τ υ p x ih =>
    intro hk _
    have := x.fields
    have := (path_mono p).2
    omega

/-- **Ω-BARE (corrected), the notes' form.** Between two S-states `σ, σ'` of one segment
    (`σ'.k = σ.k`), with `σ.k ≤ σ.L`, the number `ω` of stack items containing an unknown
    position (`> k`) grows by at least the number of pulls: `ω(σ) + (σ'.L − σ.L) ≤ ω(σ')`.
    In particular no S-step from an S-state to the next S-state of the segment lowers `ω`; the
    last S-step of a segment ends at a read state, not an S-state, and is not covered. -/
theorem omega_bare (hc : Cells cell) {n m : Nat} {σ σ' : BState} (p : Path cell n m σ σ')
    (hk : σ'.k = σ.k) (hkL : σ.k ≤ σ.L) (hS : σ.h = .S) (hS' : σ'.h = .S) :
    cnt (above σ.k) σ.s + (σ'.L - σ.L) ≤ cnt (above σ.k) σ'.s := by
  have h := omega_path hc p hk hkL
  rw [wt_of_S rfl hS, wt_of_S rfl hS'] at h
  exact h

/-- **Ω-BARE, pulls.** A pull adds exactly one open item: `ω'` (head-inclusive) rises by 1. -/
theorem omega_pull {σ τ : BState} (x : Pull σ τ) (hkL : σ.k ≤ σ.L) :
    wt (above σ.k) τ = wt (above σ.k) σ + 1 := by
  have h := wt_pull (q := fun v => decide (σ.k < v)) x
  rw [decide_eq_true (by omega : σ.k < σ.L + 1)] at h
  exact h

/-- **Lemma PULL-BUDGET.** A run inside one segment (`σ.k = σ₀.k`) from `σ₀` with
    `σ₀.k ≤ σ₀.L` makes at most `max(0, 3 − ω₀)` pulls, where `ω₀ = wt (above σ₀.k) σ₀` (at a
    segment start `⟨x_j, s, L, j⟩` this is the number of entries containing a position `> j`;
    at a closed reader's start it is `0`).  In `ℕ`, `max(0, 3 − ω₀) = 3 − ω₀`. -/
theorem pull_budget (hc : Cells cell) {n m : Nat} {σ₀ σ : BState} (p : Path cell n m σ₀ σ)
    (hk : σ.k = σ₀.k) (hkL : σ₀.k ≤ σ₀.L) : σ.L - σ₀.L ≤ 3 - wt (above σ₀.k) σ₀ := by
  suffices h : σ.L = σ₀.L ∨ wt (above σ₀.k) σ₀ + (σ.L - σ₀.L) ≤ 3 by
    have := (path_mono p).1
    omega
  induction p with
  | refl => exact .inl rfl
  | @aux n m σ₀ τ υ p x ih =>
    have := x.fields
    have := (path_mono p).2
    have := ih (by omega) hkL
    omega
  | @pull n m σ₀ τ υ p x ih =>
    obtain ⟨hL, hk', hS, hlen⟩ := x.fields
    have := (path_mono p).1
    have h1 := omega_path hc p (by omega) hkL
    rw [wt_of_S rfl hS] at h1
    have := cnt_le_length (above σ₀.k) τ.s
    omega
  | @step n m σ₀ τ υ p x ih =>
    have := x.fields
    have := ih (by omega) hkL
    omega
  | @read n m σ₀ τ υ p x ih =>
    have := x.fields
    have := (path_mono p).2
    omega

/-! ## 7. COPY -/

/-- **Lemma COPY.** Fix a position `x`.  Along any run (steps, pulls, unfoldings, known
    substitutions, and read moves of other positions) that ends with `x` still unknown
    (`σ'.k < x`), the number of items containing `x`, counting the head as an item, does not
    decrease.  At S-states, and at read states of a position `≠ x`, the head does not contain
    `x`, so there it is the stack count `c_x` of the notes. -/
theorem copy (hc : Cells cell) {n m x : Nat} {σ σ' : BState} (p : Path cell n m σ σ')
    (hx : σ'.k < x) : wt (hasVar x) σ ≤ wt (hasVar x) σ' :=
  wt_path hc p (fun _ hi => decide_eq_false (by omega))

/-! ## 8. The invariant -/

/-- FIRST-TOUCH, strong form, as a state property: if the last pulled position `x_L` is unknown,
    then either at least two items (head included) contain it, or it is the bare bottom item of
    an S-state of depth `≤ 3` (it has just been pulled and no step has followed), or the state is
    the `R = none` start `⟨x_L, []⟩`. -/
def FT (σ : BState) : Prop :=
  σ.k < σ.L →
    2 ≤ wt (hasVar σ.L) σ ∨
    (σ.h = .S ∧ σ.s.length ≤ 3 ∧ σ.s.getLast? = some (.var σ.L)) ∨
    (σ.h = .var σ.L ∧ σ.s = [])

/-- The invariant: every variable is `≤ L`; `k ≤ L`; the budget `L − k ≤ ω'` (open items
    relative to `k`, head included); the window `L − k ≤ 3`; and `FT`. -/
def Inv (σ : BState) : Prop :=
  Below (σ.L + 1) σ.h ∧ (∀ w ∈ σ.s, Below (σ.L + 1) w) ∧ σ.k ≤ σ.L ∧
    σ.L - σ.k ≤ wt (above σ.k) σ ∧ σ.L - σ.k ≤ 3 ∧ FT σ

theorem inv_init {σ : BState} (h : Init σ) : Inv σ := by
  cases h with
  | reader R hR =>
    refine ⟨below_of_closed hR, (fun _ hw => by cases hw), Nat.le_refl _, (by simp),
      (by simp), (fun h => absurd h (Nat.lt_irrefl _))⟩
  | none =>
    refine ⟨(by decide : 1 < 2), (fun _ hw => by cases hw), (by decide), ?_, (by decide),
      (fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    simp [wt, occ, cnt]

/-- The S-step that touches `x_L` when it is the bare bottom item leaves it in two items. -/
theorem ft_step {σ τ : BState} (hft : FT σ) (x : SStep σ τ) (hkL : σ.k < σ.L) :
    2 ≤ wt (hasVar σ.L) τ := by
  rcases hft hkL with h2 | ⟨-, hlen, hlast⟩ | ⟨hv, -⟩
  · exact Nat.le_trans h2 (wt_sstep x)
  · cases x with
    | step a b c r L k =>
      simp only [List.length_cons] at hlen
      obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [wt, cnt, occ, decide_true, Bool.or_true, Bool.toNat_true]
      omega
  · have := x.fields.2.2
    rw [hv] at this
    cases this

/-- The invariant at an explicit state, with its fields stated on the components. -/
theorem Inv.dest {h : VTerm} {s : List VTerm} {L k : Nat} (H : Inv ⟨h, s, L, k⟩) :
    Below (L + 1) h ∧ (∀ w ∈ s, Below (L + 1) w) ∧ k ≤ L ∧
    L - k ≤ (above k h).toNat + cnt (above k) s ∧ L - k ≤ 3 ∧
    (k < L → 2 ≤ (hasVar L h).toNat + cnt (hasVar L) s ∨
      (h = .S ∧ s.length ≤ 3 ∧ s.getLast? = some (.var L)) ∨ (h = .var L ∧ s = [])) := H

theorem Inv.mk' {h : VTerm} {s : List VTerm} {L k : Nat} (hB : Below (L + 1) h)
    (hs : ∀ w ∈ s, Below (L + 1) w) (hkL : k ≤ L)
    (h4 : L - k ≤ (above k h).toNat + cnt (above k) s) (h5 : L - k ≤ 3)
    (hft : k < L → 2 ≤ (hasVar L h).toNat + cnt (hasVar L) s ∨
      (h = .S ∧ s.length ≤ 3 ∧ s.getLast? = some (.var L)) ∨ (h = .var L ∧ s = [])) :
    Inv ⟨h, s, L, k⟩ := ⟨hB, hs, hkL, h4, h5, hft⟩

theorem inv_aux (hc : Cells cell) {σ τ : BState} (x : Aux cell σ τ) (h : Inv σ) : Inv τ := by
  cases x with
  | unfold f x s L k =>
    obtain ⟨hB, hs, hkL, h4, h5, hft⟩ := Inv.dest h
    have hof := fun (q : Nat → Bool) => toNat_or_le (occ q f) (occ q x)
    refine Inv.mk' hB.1 ?_ hkL ?_ h5 ?_
    · intro w hw'
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact hB.2
      · exact hs w hw'
    · have := hof (fun v => decide (k < v))
      simp only [above, occ, cnt] at h4 this ⊢
      omega
    · intro hkl
      rcases hft hkl with h2 | ⟨hS, -⟩ | ⟨hv, -⟩
      · left
        have := hof (fun v => decide (v = L))
        simp only [hasVar, occ, cnt] at h2 this ⊢
        omega
      · cases hS
      · cases hv
  | known i s L k hi =>
    obtain ⟨-, hs, hkL, h4, h5, hft⟩ := Inv.dest h
    have e1 : above k (.var i) = false := decide_eq_false (by omega)
    rw [e1] at h4
    refine Inv.mk' (below_of_closed (hc i)) hs hkL ?_ h5 ?_
    · simp only [Bool.toNat_false, Nat.zero_add] at h4
      omega
    · intro hkl
      rcases hft hkl with h2 | ⟨hS, -⟩ | ⟨hv, -⟩
      · left
        have e2 : hasVar L (.var i) = false := decide_eq_false (by omega)
        rw [e2] at h2
        simp only [Bool.toNat_false, Nat.zero_add] at h2
        omega
      · cases hS
      · have := VTerm.var.inj hv
        omega

theorem inv_pull {σ τ : BState} (x : Pull σ τ) (h : Inv σ) : Inv τ := by
  cases x with
  | pull s L k hlen =>
    obtain ⟨-, hs, hkL, h4, h5, -⟩ := Inv.dest h
    have hcl := cnt_le_length (above k) s
    have e1 : above k (.var (L + 1)) = true := decide_eq_true (by omega)
    simp only [occ, Bool.toNat_false, Nat.zero_add] at h4
    refine Inv.mk' trivial ?_ (by omega) ?_ ?_ ?_
    · intro w hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact below_mono (by omega) (hs w hw')
      · rcases List.mem_singleton.mp hw' with rfl
        show L + 1 < L + 1 + 1
        omega
    · rw [cnt_append]
      simp only [cnt, e1, occ, Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
      omega
    · omega
    · intro _
      refine .inr (.inl ⟨rfl, ?_, ?_⟩)
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp

theorem inv_step {σ τ : BState} (x : SStep σ τ) (h : Inv σ) : Inv τ := by
  have hft' := ft_step h.2.2.2.2.2 x
  cases x with
  | step a b c r L k =>
    obtain ⟨-, hs, hkL, h4, h5, -⟩ := Inv.dest h
    have hor := toNat_or_left (above k b) (above k c)
    refine Inv.mk' (hs a (by simp)) ?_ hkL ?_ h5 (fun hkl => .inl (hft' hkl))
    · intro w hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | rfl | hw'
      · exact hs _ (by simp)
      · exact ⟨hs b (by simp), hs c (by simp)⟩
      · exact hs w (by simp [hw'])
    · simp only [above, occ, cnt, Bool.toNat_false, Nat.zero_add] at h4 hor ⊢
      omega

theorem ar_window {L j k : Nat} (h5 : L - k ≤ 3) (hkj : k < j) : L - j ≤ 2 := by omega

theorem ar_budget {L j a b : Nat} (h5 : L - j ≤ 2) (h7 : 2 ≤ a) (h6 : a ≤ b) : L - j ≤ b := by
  omega

theorem ar_zero {L j b : Nat} (h : L ≤ j) : L - j ≤ b := by omega

theorem inv_read {σ τ : BState} (x : Read σ τ) (h : Inv σ) : Inv τ := by
  cases x with
  | read j s L k hkj =>
    obtain ⟨hB, hs, -, -, h5, hft⟩ := Inv.dest h
    have hjL : j < L + 1 := hB
    have h5' : L - j ≤ 2 := ar_window h5 hkj
    -- if `j < L`, the last pulled position lies in two stack items
    have key : j < L → 2 ≤ cnt (hasVar L) s := by
      intro hjl
      rcases hft (Nat.lt_trans hkj hjl) with h2 | ⟨hS, -⟩ | ⟨hv, -⟩
      · have e : hasVar L (.var j) = false := decide_eq_false (Nat.ne_of_lt hjl)
        rw [e] at h2
        simp only [Bool.toNat_false, Nat.zero_add] at h2
        exact h2
      · cases hS
      · exact absurd (VTerm.var.inj hv ▸ hjl) (Nat.lt_irrefl _)
    have e : above j (.var j) = false := decide_eq_false (Nat.lt_irrefl _)
    refine Inv.mk' hB hs (Nat.le_of_lt_succ hjL) ?_ (Nat.le_trans h5' (by decide)) ?_
    · rw [e]
      simp only [Bool.toNat_false, Nat.zero_add]
      rcases Nat.lt_or_ge j L with hjl | hjl
      · exact ar_budget h5' (key hjl) (cnt_mono (hasVar_above hjl) s)
      · exact ar_zero hjl
    · intro hjl
      left
      have e' : hasVar L (.var j) = false := decide_eq_false (Nat.ne_of_lt hjl)
      rw [e']
      simp only [Bool.toNat_false, Nat.zero_add]
      exact key hjl

/-- **The invariant is preserved by every move.** -/
theorem inv_path (hc : Cells cell) {n m : Nat} {σ σ' : BState} (p : Path cell n m σ σ')
    (h : Inv σ) : Inv σ' := by
  induction p with
  | refl => exact h
  | aux _ x ih => exact inv_aux hc x (ih h)
  | pull _ x ih => exact inv_pull x (ih h)
  | step _ x ih => exact inv_step x (ih h)
  | read _ x ih => exact inv_read x (ih h)

/-- **The invariant holds at every reachable state.** -/
theorem inv_reach (hc : Cells cell) {σ : BState} (h : Reach cell σ) : Inv σ := by
  obtain ⟨σ₀, n, m, hi, p⟩ := h
  exact inv_path hc p (inv_init hi)

/-! ## 9. FIRST-TOUCH, SPLIT, `ω₀ ≠ 1`, LOOKAHEAD -/

/-- **Lemma FIRST-TOUCH (strong form), as an invariant.** At every reachable state at which the
    last pulled position `x_L` is unknown (`k < L`): at least two items (head included) contain
    `x_L`; or the state is an S-state of depth `≤ 3` whose bottom item is the bare `x_L`; or it
    is the `R = none` start `⟨x_L, []⟩`. -/
theorem first_touch (hc : Cells cell) {σ : BState} (h : Reach cell σ) : FT σ :=
  (inv_reach hc h).2.2.2.2.2

/-- **FIRST-TOUCH, strong form: `x_L` is `a₃` at the step right after its pull.** At a reachable
    S-step from `σ` at which the unknown last pulled position `x_L` lies in fewer than two items,
    the stack is exactly `[a₁, a₂, x_L]`: depth 3, and `x_L` is the bare third argument. -/
theorem first_touch_step (hc : Cells cell) {σ σ' : BState} (h : Reach cell σ) (x : SStep σ σ')
    (hkL : σ.k < σ.L) (hlt : wt (hasVar σ.L) σ < 2) : ∃ a b, σ.s = [a, b, .var σ.L] := by
  rcases first_touch hc h hkL with h2 | ⟨-, hlen, hlast⟩ | ⟨hv, -⟩
  · exact absurd h2 (Nat.not_le_of_lt hlt)
  · cases x with
    | step a b c r L k =>
      simp only [List.length_cons] at hlen
      obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      exact ⟨a, b, by rw [hlast]⟩
  · have := x.fields.2.2
    rw [hv] at this
    cases this

/-- **FIRST-TOUCH, consequence.** After any reachable S-step at which the last pulled position
    `x_L` is unknown, at least two items (head included) contain `x_L`; by COPY this persists
    until `x_L` is read or a further pull happens. -/
theorem touched (hc : Cells cell) {σ σ' : BState} (h : Reach cell σ) (x : SStep σ σ')
    (hkL : σ.k < σ.L) : 2 ≤ wt (hasVar σ'.L) σ' := by
  rw [x.fields.1]
  exact ft_step (first_touch hc h) x hkL

/-- **Lemma SPLIT (simplified by the strong FIRST-TOUCH).** At a reachable read event (head
    `x_j`, `j > k`) with `V = L − j ≥ 1`, at least two stack entries contain the position
    `L > j`; hence `ω₀ = cnt (above j) s ≥ 2`. -/
theorem split (hc : Cells cell) {σ : BState} {j : Nat} (h : Reach cell σ) (hh : σ.h = .var j)
    (hk : σ.k < j) (hjL : j < σ.L) :
    2 ≤ cnt (hasVar σ.L) σ.s ∧ 2 ≤ cnt (above j) σ.s := by
  have h2 : 2 ≤ cnt (hasVar σ.L) σ.s := by
    rcases first_touch hc h (by omega) with h2 | ⟨hS, -⟩ | ⟨hv, -⟩
    · have e : hasVar σ.L σ.h = false := by rw [hh]; exact decide_eq_false (by omega)
      simp only [wt, e, Bool.toNat_false, Nat.zero_add] at h2
      exact h2
    · rw [hh] at hS; cases hS
    · rw [hh] at hv; cases hv; omega
  exact ⟨h2, Nat.le_trans h2 (cnt_mono (hasVar_above hjL) _)⟩

/-- **`ω₀ ≠ 1`.** At every reachable read event (head `x_j`, `j > k`), the number `ω₀` of stack
    entries containing a position `> j` is not `1`: it is `0` when `L ≤ j` and `≥ 2` when
    `j < L`. -/
theorem omega0_ne_one (hc : Cells cell) {σ : BState} {j : Nat} (h : Reach cell σ)
    (hh : σ.h = .var j) (hk : σ.k < j) : cnt (above j) σ.s ≠ 1 := by
  rcases Nat.lt_or_ge j σ.L with hjL | hjL
  · have := (split hc h hh hk hjL).2
    omega
  · have hs := (inv_reach hc h).2.1
    rw [cnt_eq_zero (fun w hw => occ_below (fun v hv => decide_eq_false (by omega)) (hs w hw))]
    decide

/-- **Theorem LOOKAHEAD.** At every reachable read event of the lazy bare machine (head `x_j`
    with `j > k`; any closed reader or `R = none`, any closed cells, i.e. any word, live or
    not): `j ≤ L`; `V = L − j ≤ 2`; the window `W = L − |w| ≤ 3`; and the offset
    `ρ = j − |w| ≤ 3`, where `|w| = k` is the number of known positions (the length of the
    shortest word whose node is this read event).  (The skip offsets `j − |w'|` of the words `w'` with
    `k < |w'| < j` are below `ρ`; that remark is not a separate conclusion here.) -/
theorem lookahead (hc : Cells cell) {σ : BState} {j : Nat} (h : Reach cell σ)
    (hh : σ.h = .var j) (hk : σ.k < j) :
    j ≤ σ.L ∧ σ.L - j ≤ 2 ∧ σ.L - σ.k ≤ 3 ∧ j - σ.k ≤ 3 := by
  obtain ⟨hB, -, -, -, h5, -⟩ := inv_reach hc h
  rw [hh] at hB
  have hjL : j < σ.L + 1 := hB
  clear hB hh h
  exact ⟨Nat.le_of_lt_succ hjL, by omega, h5, by omega⟩

/-- The window bound holds at every reachable state, not only at read events. -/
theorem window (hc : Cells cell) {σ : BState} (h : Reach cell σ) : σ.L - σ.k ≤ 3 :=
  (inv_reach hc h).2.2.2.2.1

/-! ## 10. PULL-SOON and FRESH -/

/-- **Corollary FRESH (corrected).** Let `τ` be a reachable state (in the intended use, read event
    `s + 1`, so `τ.L = L_{s+1}` and a position `l ≤ τ.L` was pulled in segment `s` or earlier),
    and let a run from `τ` with `m` read moves reach `σ'` at which `l` is still unknown
    (`σ'.k < l`).  Then `m ≤ 2`.  If `σ'` is read event `r = s + 1 + m`, this says `r − s ≤ 3`:
    a position that is unknown at read `r` and was pulled in segment `s` (segment `−1` being the
    reader's initial run) has `s ≥ r − 3`.  Only this lower bound is proved.  The upper bound
    `s ≤ r − 1` is the hypothesis that the position was already pulled at read `r` (`l ≤ L_r`);
    it is not derived here. -/
theorem fresh (hc : Cells cell) {n m l : Nat} {τ σ' : BState} (h : Reach cell τ)
    (p : Path cell n m τ σ') (hl : σ'.k < l) (hlL : l ≤ τ.L) : m ≤ 2 := by
  have := window hc h
  have := (path_mono p).2
  omega

/-- **Corollary PULL-SOON.** A run from a reachable state `σ` to a read event `σ'` (head `x_{j'}`,
    `j' > k`) with no pull in between (`σ'.L = σ.L`) contains at most 2 read moves.  From read
    event `r`: if segments `r, …, r + q − 1` make no pull and the run reaches read event `r + q`,
    then `q ≤ 2`; so one of segments `r, r + 1, r + 2` pulls if the run reaches read event
    `r + 3` (`pull_soon'`).  The bound uses `W ≤ 3`; the notes' sharper `q ≤ V_r = L_r − j_r` is
    not formalized. -/
theorem pull_soon (hc : Cells cell) {n m j' : Nat} {σ σ' : BState} (h : Reach cell σ)
    (p : Path cell n m σ σ') (hh' : σ'.h = .var j') (hk' : σ'.k < j') (hL : σ'.L = σ.L) :
    m ≤ 2 := by
  have := (lookahead hc (h.path p) hh' hk').1
  have := window hc h
  have := (path_mono p).2
  omega

/-- **PULL-SOON, contrapositive.** A run from a reachable state to a read event that contains at
    least 3 read moves makes a pull. -/
theorem pull_soon' (hc : Cells cell) {n m j' : Nat} {σ σ' : BState} (h : Reach cell σ)
    (p : Path cell n m σ σ') (hh' : σ'.h = .var j') (hk' : σ'.k < j') (hm : 3 ≤ m) :
    σ.L < σ'.L := by
  have := (path_mono p).1
  rcases Nat.lt_or_ge σ.L σ'.L with hL | hL
  · exact hL
  · have := pull_soon hc h p hh' hk' (by omega)
    omega

end BareLookahead
