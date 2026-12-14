import Ski.ReturnBase
open Term HnfS

/-!
# Branch and return, with the number kept, in every round (UNIV-P4-FEEDBACK §127)

Notes: `notes/UNIV-P4-FEEDBACK.md` §127; `notes/checks/univ/fb155_both.py`.  Parts written as variables are arbitrary terms unless said otherwise.  `T n` is the number of `EvenOdd`, a tower of `n` letters `S` on `vh`.

* **The joint**: `A = S (S S) (S S)`, 5 leaves.  `A_rule`: `A x y` goes to `y (b y) (x y (b y))` in 5 steps, `b = x (S S x)`.
* **A branch that keeps the program and the number** (`both_odd`, `both_even`): from the state with the tape `A h (T n)`, `h` itself is at the head at step `n + 34`, for every `h`:
  on `S S h` and `T n` for odd `n`, on `T n` and `h (S S h) (T n)` for even `n`, `0` included.
* **The same on a number that came back** (`keep_odd`, `keep_even`, §128): with `A h` on `T m` under `n + 1` layers on a base `z` (`ReturnBase.go_back`), odd `m` calls `h` on `S S h` and the whole number; even `m`, `0` included,
  calls `z` with the word `h (S S h) A₀` as data, `A₀` the whole number.
* **A loop that decides again in every round**: with `x 0 = A`, `x (j + 1) = S S (x j)`.  **`round`: `A (x j) (T n)` goes to `A (x (j + 1)) (T n)` in `rt n j` steps, with `T n` literal, whatever lies below**:
  `rt n j = n + 21 + j (n + 20)` for odd `n` and `n + 26 + j (2 n + 43) + j² (n + 18)` for even `n` (`rt_odd`, `rt_even`).  `loop`, `loop_closed`: the closed start `A A (T n)`, `n + 23` leaves, pure S, endless.
* **The two parities do different things in every round**, with a label on the copy of `A` that is called (`L`, `Run`): when the label comes to the head on an argument, this argument is logged and the label is replaced by `A`,
  which takes no step.  `lround`: the log of round `j` is `x j`, and for even `n` then `j + 1` times `T n`.  `log_only`: the closed run has no other calls.  So **for odd `n`, `A` is never called on the number
  (`odd_never`); for even `n` it is called on it `j + 1` times in round `j`**.  The number has no label and each `x j` has one, so the two cannot be confused (`lx_ne`).
  `Run.er`: without the labels this is the head run, step for step.  The choice itself is `lpick` and `choose`; `round` alone does not show it.  Calls of a copy of `A` without a label are not in the log.
* **What a choice leaves below is never read again** (`blind`): whether `K` comes to the head from `A (x j) (T n) ⋯` does not depend on what lies below.
* **A literal `S` and an unknown travel with the program** (`carry`): `A (x j) S N` goes to `A (x (j + 1)) S N` in `5 j + 6` steps.
* **A number of letters `S S` is a fold** (`fold`): `xs Z (j + 1) p q` goes to `p q (xs Z j p q)` in 2 steps.
* **The only letter that changes sides is `S`** (`only_S`).  The marks: `I` for the first side, `K` for the second, so `Hits` says that the second side is called first.  Let `W` and `b` be without `K`, and `W ≠ S`.  Then for
  `W (W (⋯ b)) I K c ⋯` with at least two letters `W` the verdict is the same for every number of letters, and for all `c ⋯`.  For `W` no tower the second side is never called first (`no_second`, by `Travel.two_hits`);
  for the towers see `only_S_tower`.  `S` does change sides: `T_sides`.
  `second_blind`: if the outermost letter `W`, the rest `V` of the word and the first side `u` are no towers, then in `W V u w ⋯` neither `w` nor anything below matters; here `V` is any word of letters and `u` may be run.

**What this is not.**  This is a loop with a conditional in every round.  It is not a round whose result depends on the parity: the number is given at the start and does not change, so the decision is the same in every round, both
parities end the round in the same way, and what they leave behind is never read (`blind`).  They differ in what is called on the way and in the time.  For even `n` the extra calls are a detour that comes back to the same
continuation; `TwoSides` has the loop with two different programs.  `A` and the number come back literally, but the program `x j` gets one letter `S S` in each round, and the entries below grow.  No number is made, halved or
tested for zero, and nothing stops.  `only_S` is about one fixed letter `W` without `K`, used as `W (W (⋯ b))`, and two inert sides; it does not speak of letters whose data change from one to the next, of letters with the rest of the word in another
place (`S N c`, `S (S S) (S N)`), of words of different letters, or of sides that are run.  Nothing is said about universality.
-/

namespace BranchReturn
open S10 ParityStack SteeredLoop RaceRound OpenLetter Travel Register
open ParityReader (hdS hdK)
open EvenOdd (T Pt y)
open HeadTypes (Hits)
open ReturnBase (no_K hdK_eq hdS_eq built rb through_two kS_rb on_app)
open SlotToll (Tower)

/-! ## The joint -/

def A : Term := S ⬝ cc ⬝ cc

theorem A_rule (x y : Term) : Hd 5 (A ⬝ x ⬝ y) (y ⬝ (x ⬝ (cc ⬝ x) ⬝ y) ⬝ (x ⬝ y ⬝ (x ⬝ (cc ⬝ x) ⬝ y))) := .of_runH rfl

/-- The state with the tape `A h (T n)` runs the word that the number writes. -/
theorem both_run (h : Term) (n : Nat) (t : Term) (r : List Term) : ∃ X r',
    Hd (n + 34) (on (g ⬝ (J cc ⬝ (A ⬝ h ⬝ T n)) ⬝ t) r) (on (y (h ⬝ (cc ⬝ h) ⬝ T n) (h ⬝ T n ⬝ (h ⬝ (cc ⬝ h) ⬝ T n)) n ⬝ X) r') :=
  let ⟨r₁, h1⟩ := runs (A ⬝ h ⬝ T n) t r
  let ⟨t₂, r₂, h2⟩ := EvenOdd.tower_run n (h ⬝ (cc ⬝ h) ⬝ T n) (h ⬝ T n ⬝ (h ⬝ (cc ⬝ h) ⬝ T n)) (_ :: _ :: r₁)
  let ⟨_, h3⟩ := runs (y (h ⬝ (cc ⬝ h) ⬝ T n) (h ⬝ T n ⬝ (h ⬝ (cc ⬝ h) ⬝ T n)) n) t₂ r₂
  ⟨_, _ :: _, (((h1.trans ((A_rule h (T n)).apps (_ :: _ :: r₁))).trans h2).trans h3).cast (by omega)⟩

/-- **Odd: `h` on `S S h` and the number.** -/
theorem both_odd (h : Term) (k : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (2 * k + 1 + 34) (on (g ⬝ (J cc ⬝ (A ⬝ h ⬝ T (2 * k + 1))) ⬝ t) r) (on (h ⬝ (cc ⬝ h) ⬝ T (2 * k + 1)) r') := by
  obtain ⟨X, r₁, h1⟩ := both_run h (2 * k + 1) t r
  obtain ⟨l, hl⟩ := EvenOdd.y_odd (h ⬝ (cc ⬝ h) ⬝ T (2 * k + 1)) (h ⬝ T (2 * k + 1) ⬝ (h ⬝ (cc ⬝ h) ⬝ T (2 * k + 1))) k
  rw [hl, EvenOdd.on_on] at h1
  exact ⟨_ :: _, h1⟩

/-- **Even, zero included: `h` on the number and `h (S S h) (T n)`.** -/
theorem both_even (h : Term) (k : Nat) (t : Term) (r : List Term) : ∃ r',
    Hd (2 * k + 34) (on (g ⬝ (J cc ⬝ (A ⬝ h ⬝ T (2 * k))) ⬝ t) r) (on (h ⬝ T (2 * k) ⬝ (h ⬝ (cc ⬝ h) ⬝ T (2 * k))) r') := by
  obtain ⟨X, r₁, h1⟩ := both_run h (2 * k) t r
  obtain ⟨l, hl⟩ := EvenOdd.y_front (h ⬝ (cc ⬝ h) ⬝ T (2 * k)) (h ⬝ T (2 * k) ⬝ (h ⬝ (cc ⬝ h) ⬝ T (2 * k))) 0 k
  rw [Nat.zero_add] at hl
  rw [hl, EvenOdd.on_on] at h1
  exact ⟨_, h1⟩

/-! ### On a number that came back

`built cc z (n + 1) (T m)` is the number `T m` as `ReturnBase.go_back` returns it, under `n + 1` layers on the base `z`. -/

theorem keep (z h : Term) (n m : Nat) (r : List Term) : ∃ r', Hd (m + 2 * n + 23) (on (A ⬝ h ⬝ built cc z (n + 1) (T m)) r)
    (on (y (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T m))
      (S ⬝ rb cc z n ⬝ T m ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T m))) m) r') := by
  obtain ⟨l, _, h2⟩ := through_two z n (T m) (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T m)) (_ :: r)
  obtain ⟨t, s, h3⟩ := EvenOdd.tower_run m _ _ (l ++ _ :: r)
  obtain ⟨r', h4⟩ := runs _ t s
  exact ⟨_ :: _ :: r', (((((A_rule h (built cc z (n + 1) (T m))).apps r).trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **Odd: `h` is called with itself and the number that came back.** -/
theorem keep_odd (z h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 1 + 2 * n + 23) (on (A ⬝ h ⬝ built cc z (n + 1) (T (2 * k + 1))) r)
      (on (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k + 1))) r') := by
  obtain ⟨r', h1⟩ := keep z h n (2 * k + 1) r
  obtain ⟨l, e⟩ := EvenOdd.y_odd (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k + 1)))
    (S ⬝ rb cc z n ⬝ T (2 * k + 1) ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k + 1)))) k
  rw [e, on_app] at h1
  exact ⟨_ :: (l ++ r'), h1⟩

/-- **Even, zero included: the base `z` is called**, with the same call of `h` as data, under `n` layers. -/
theorem keep_even (z h : Term) (n k : Nat) (r : List Term) : ∃ r',
    Hd (2 * k + 5 * n + 24) (on (A ⬝ h ⬝ built cc z (n + 1) (T (2 * k))) r)
      (on (z ⬝ built cc z n (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k)))) r') := by
  obtain ⟨r', h1⟩ := keep z h n (2 * k) r
  obtain ⟨l, e⟩ := EvenOdd.y_front (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k)))
    (S ⬝ rb cc z n ⬝ T (2 * k) ⬝ (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k)))) 0 k
  rw [Nat.zero_add] at e
  rw [e, on_app] at h1
  obtain ⟨s, h2⟩ := kS_rb z (T (2 * k)) (h ⬝ (cc ⬝ h) ⬝ built cc z (n + 1) (T (2 * k))) n (l ++ r')
  exact ⟨s, (h1.trans h2).cast (by omega)⟩

/-! ## Words of letters `S S` -/

/-- `j` letters `S S` on `Z`. -/
def xs (Z : Term) : Nat → Term
  | 0 => Z
  | j + 1 => cc ⬝ xs Z j
/-- The programs of the loop. -/
def x : Nat → Term := xs A

/-- **Such a word is a fold.** -/
theorem fold (Z p q : Term) (j : Nat) : Hd 2 (xs Z (j + 1) ⬝ p ⬝ q) (p ⬝ q ⬝ (xs Z j ⬝ p ⬝ q)) := ReturnBase.layer (xs Z j) p q

/-! ## `S` and an unknown travel with the program -/

theorem carry_down (z N : Term) : ∀ (i : Nat) (r : List Term), ∃ r', Hd (5 * i) (on (x i ⬝ (cc ⬝ z) ⬝ S ⬝ N) r) (on (A ⬝ (cc ⬝ z) ⬝ S ⬝ N) r')
  | 0, r => ⟨r, .refl _⟩
  | i + 1, r =>
    have h : ∃ a, Hd 5 (x (i + 1) ⬝ (cc ⬝ z) ⬝ S ⬝ N) (x i ⬝ (cc ⬝ z) ⬝ S ⬝ N ⬝ a) := ⟨_, .of_runH rfl⟩
    let ⟨a, h⟩ := h
    let ⟨r', h'⟩ := carry_down z N i (a :: r)
    ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-- **`S` and `N` are carried along**, for every `N`. -/
theorem carry (N : Term) (j : Nat) (r : List Term) : ∃ r', Hd (5 * j + 6) (on (A ⬝ x j ⬝ S ⬝ N) r) (on (A ⬝ x (j + 1) ⬝ S ⬝ N) r') :=
  have h : ∃ a, Hd 6 (A ⬝ x j ⬝ S ⬝ N) (x j ⬝ (cc ⬝ x j) ⬝ S ⬝ N ⬝ a) := ⟨_, .of_runH rfl⟩
  let ⟨a, h⟩ := h
  let ⟨r', h'⟩ := carry_down (x j) N j (a :: r)
  ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-! ## Terms with a label on `A` -/

/-- Terms over `S`, a labelled copy `aa` of `A`, and inert terms `c t`. -/
inductive L | s | aa | c (t : Term) | ap (f z : L)
local infixl:70 " ∙ " => L.ap
/-- A pure S term without labels. -/
def em : Term → L | .app f z => em f ∙ em z | _ => .s
/-- The labels erased. -/
def er : L → Term | .s => S | .aa => A | .c t => t | f ∙ z => er f ⬝ er z

/-- The S-rule at the head. -/
def sH : L → Option L
  | .s ∙ a ∙ b ∙ z => some (a ∙ z ∙ (b ∙ z))
  | .ap f z => (sH f).map (· ∙ z)
  | _ => none
/-- The label at the head of an application: its first argument is logged and it is replaced by `A`. -/
def dH : L → Option (L × L)
  | .aa ∙ z => some (z, em A ∙ z)
  | .ap f z => (dH f).map fun q => (q.1, q.2 ∙ z)
  | _ => none

/-- `Run w n t u`: a run with `n` S-steps; `w` lists the first arguments of the calls of `aa`. -/
inductive Run : List L → Nat → L → L → Prop
  | refl (t : L) : Run [] 0 t t
  | st {w n t t₁ u} : sH t = some t₁ → Run w n t₁ u → Run w (n + 1) t u
  | rd {w n a t t₁ u} : dH t = some (a, t₁) → Run w n t₁ u → Run (a :: w) n t u

theorem dH_app {t : L} {q : L × L} (h : dH t = some q) (z : L) : dH (t ∙ z) = some (q.1, q.2 ∙ z) := by
  cases t with
  | s => cases h
  | aa => cases h
  | c => cases h
  | ap f w => show (dH (f ∙ w)).map _ = _; rw [h]; rfl

theorem dH_inv {f z : L} {q : L × L} (h : dH (f ∙ z) = some q) : (f = .aa ∧ q = (z, em A ∙ z)) ∨ ∃ p, dH f = some p ∧ q = (p.1, p.2 ∙ z) := by
  cases f with
  | s => cases h
  | aa => cases h; exact .inl ⟨rfl, rfl⟩
  | c => cases h
  | ap f w =>
    have h : (dH (f ∙ w)).map (fun q => (q.1, q.2 ∙ z)) = some q := h
    cases hd : dH (f ∙ w) with
    | none => rw [hd] at h; cases h
    | some p => rw [hd] at h; cases h; exact .inr ⟨p, rfl, rfl⟩

theorem sH_app {t u : L} (h : sH t = some u) (z : L) : sH (t ∙ z) = some (u ∙ z) := by
  unfold sH
  split
  · rename_i e; cases e; simp [sH] at h
  · rename_i e; cases e; rw [h]; rfl
  · rename_i h1 h2; exact (h2 _ _ rfl).elim

theorem sH_inv {f z u : L} (h : sH (f ∙ z) = some u) : (∃ a b, f = .s ∙ a ∙ b ∧ u = a ∙ z ∙ (b ∙ z)) ∨ ∃ f', sH f = some f' ∧ u = f' ∙ z := by
  unfold sH at h
  split at h
  · rename_i e; cases e; cases h; exact .inl ⟨_, _, rfl, rfl⟩
  · rename_i e; cases e
    cases hs : sH f with
    | none => rw [hs] at h; cases h
    | some f' => rw [hs] at h; cases h; exact .inr ⟨f', rfl, rfl⟩
  · cases h

/-- The two kinds of step exclude each other. -/
theorem excl : ∀ {t u : L} {q : L × L}, sH t = some u → dH t = some q → False := by
  intro t
  induction t with
  | s => intro _ _ h; cases h
  | aa => intro _ _ h; cases h
  | c => intro _ _ h; cases h
  | ap f z ih _ =>
    intro u q h1 h2
    rcases sH_inv h1 with ⟨a, b, rfl, _⟩ | ⟨f', hs, _⟩
    · cases h2
    · rcases dH_inv h2 with ⟨rfl, _⟩ | ⟨p, hd, _⟩
      · cases hs
      · exact ih hs hd

theorem Run.trans {w w' n m t u v} (h : Run w n t u) (h' : Run w' m u v) : Run (w ++ w') (n + m) t v := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | st h1 _ ih => rw [Nat.succ_add]; exact .st h1 (ih h')
  | rd h1 _ ih => exact .rd h1 (ih h')
theorem Run.cast {w w' n m t u} (h : Run w n t u) (e : w = w') (e' : n = m) : Run w' m t u := e ▸ e' ▸ h

/-- Determinism: of two runs from one term, one extends the other. -/
theorem Run.det {w n t u} (h : Run w n t u) : ∀ {w' n' u'}, Run w' n' t u' → w <+: w' ∨ (w' <+: w ∧ n' ≤ n) := by
  induction h with
  | refl => exact fun _ => .inl (List.nil_prefix)
  | st h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl h
      · exact .inr ⟨h, Nat.succ_le_succ e⟩
    | rd h2 _ => exact (excl h1 h2).elim
  | rd h1 _ ih =>
    intro w' n' T' h'
    cases h' with
    | refl => exact .inr ⟨List.nil_prefix, Nat.zero_le _⟩
    | st h2 _ => exact (excl h2 h1).elim
    | rd h2 h' =>
      rw [h1] at h2; cases h2
      rcases ih h' with h | ⟨h, e⟩
      · exact .inl ((let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩))
      · exact .inr ⟨(let ⟨x, hx⟩ := h; ⟨x, congrArg (List.cons _) hx⟩), e⟩

def ons (t : L) (r : List L) : L := r.foldl L.ap t

theorem Run.app {w n t u} (h : Run w n t u) (z : L) : Run w n (t ∙ z) (u ∙ z) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact .st (sH_app h1 z) ih
  | rd h1 _ ih => exact .rd (dH_app h1 z) ih
theorem Run.apps {w n t u} (h : Run w n t u) : ∀ r, Run w n (ons t r) (ons u r)
  | [] => h
  | z :: r => (h.app z).apps r

theorem er_em : ∀ {t : Term}, PureS t → er (em t) = t := by
  intro t h
  induction h with
  | S => rfl
  | app _ _ a b => show _ ⬝ _ = _; rw [a, b]

theorem er_s : ∀ {t u}, sH t = some u → Hd 1 (er t) (er u) := by
  intro t
  induction t with
  | s => intro _ h; cases h
  | aa => intro _ h; cases h
  | c => intro _ h; cases h
  | ap f z ih _ =>
    intro u h
    rcases sH_inv h with ⟨a, b, rfl, rfl⟩ | ⟨f', hs, rfl⟩
    · exact .of_runH rfl
    · exact (ih hs).apps [er z]

theorem er_d : ∀ {t : L} {q : L × L}, dH t = some q → er q.2 = er t := by
  intro t
  induction t with
  | s => intro _ h; cases h
  | aa => intro _ h; cases h
  | c => intro _ h; cases h
  | ap f z ih _ =>
    intro q h
    rcases dH_inv h with ⟨rfl, rfl⟩ | ⟨p, hd, rfl⟩
    · rfl
    · show er p.2 ⬝ _ = er f ⬝ _; rw [ih hd]

/-- **Erasing the labels gives the head run, step for step.** -/
theorem Run.er {w n t u} (h : Run w n t u) : Hd n (er t) (er u) := by
  induction h with
  | refl => exact .refl _
  | st h1 _ ih => exact ((er_s h1).trans ih).cast (by omega)
  | rd h1 _ ih => rw [← er_d h1]; exact ih

theorem er_ons : ∀ (r : List L) (t : L), er (ons t r) = on (er t) (r.map er)
  | [], _ => rfl
  | z :: r, t => er_ons r (t ∙ z)

/-! ## The round -/

/-- Is `n` odd? -/
def od : Nat → Bool
  | 0 => false
  | n + 1 => !od n
theorem od_iff : ∀ n, od n = true ↔ n % 2 = 1
  | 0 => by constructor <;> intro h <;> cases h
  | n + 1 => by
    have h := od_iff n
    show (!od n) = true ↔ _
    cases e : od n with
    | false =>
      rw [e] at h
      have h1 : ¬ n % 2 = 1 := fun x => nomatch h.2 x
      constructor
      · intro _; omega
      · intro _; rfl
    | true =>
      rw [e] at h
      have h1 := h.1 rfl
      constructor
      · intro x; cases x
      · intro x; omega

/-- The number, without labels. -/
def lE (n : Nat) : L := em (T n)
/-- The programs, with a label in the base. -/
def lx : Nat → L
  | 0 => .aa
  | j + 1 => em cc ∙ lx j

theorem lO (u w : L) : ∃ a b c d e f g h, Run [] 16 (em vh ∙ u ∙ w) (w ∙ a ∙ b ∙ c ∙ d ∙ e ∙ f ∙ g ∙ h) :=
  ⟨_, _, _, _, _, _, _, _, .st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.refl _))))))))))))))))⟩

/-- **The number runs its first argument if it is odd, its second if it is even.** -/
theorem lpick : ∀ (n : Nat) (u w : L) (r : List L), ∃ r', Run [] (n + 16) (ons (lE n ∙ u ∙ w) r) (ons (bif od n then u else w) r')
  | 0, u, w, r => let ⟨a, b, c, d, e, f, g, h, k⟩ := lO u w; ⟨a :: b :: c :: d :: e :: f :: g :: h :: r, (k.apps r).cast rfl rfl⟩
  | n + 1, u, w, r => by
    obtain ⟨r', h⟩ := lpick n w (u ∙ w) r
    have h1 : Run [] 1 (lE (n + 1) ∙ u ∙ w) (lE n ∙ w ∙ (u ∙ w)) := .st rfl (.refl _)
    have h2 := ((h1.apps r).trans h).cast rfl (show 1 + (n + 16) = n + 1 + 16 by omega)
    show ∃ r', Run [] _ _ (ons (bif !od n then u else w) r')
    cases e : od n with
    | true => rw [e] at h2; exact ⟨r', h2⟩
    | false => rw [e] at h2; exact ⟨w :: r', h2⟩

theorem lA_rule (a b : L) : Run [a] 5 (.aa ∙ a ∙ b) (b ∙ (a ∙ (em cc ∙ a) ∙ b) ∙ (a ∙ b ∙ (a ∙ (em cc ∙ a) ∙ b))) :=
  .rd rfl (.st rfl (.st rfl (.st rfl (.st rfl (.st rfl (.refl _))))))

theorem lfold (j : Nat) (p q : L) : Run [] 2 (lx (j + 1) ∙ p ∙ q) (p ∙ q ∙ (lx j ∙ p ∙ q)) := .st rfl (.st rfl (.refl _))

/-- Even: `x i E t` comes to `t`, with one call of `A` on the number. -/
theorem even_side {n : Nat} (hn : od n = false) (t : L) : ∀ (i : Nat) (r : List L), ∃ r', Run [lE n] (i * (n + 18) + 5) (ons (lx i ∙ lE n ∙ t) r) (ons t r')
  | 0, r => ⟨_ :: _ :: r, ((lA_rule (lE n) t).apps r).cast rfl (by omega)⟩
  | i + 1, r => by
    obtain ⟨r₁, h1⟩ := lpick n t (lx i ∙ lE n ∙ t) r
    rw [hn] at h1
    obtain ⟨r', h2⟩ := even_side hn t i r₁
    exact ⟨r', ((((lfold i (lE n) t).apps r).trans h1).trans h2).cast rfl (by rw [Nat.succ_mul]; omega)⟩

/-- What lies between a choice and the next: the log and the steps. -/
def cl (n : Nat) : List L := bif od n then [] else [lE n]
def ct (n j : Nat) : Nat := bif od n then n + 16 else n + 16 + (j * (n + 18) + 5)

/-- The number on `t` and `x j E t` comes to `t`, for both parities. -/
theorem choose (n j : Nat) (t : L) (r : List L) : ∃ r', Run (cl n) (ct n j) (ons (lE n ∙ t ∙ (lx j ∙ lE n ∙ t)) r) (ons t r') := by
  obtain ⟨r₁, h1⟩ := lpick n t (lx j ∙ lE n ∙ t) r
  unfold cl ct
  cases e : od n with
  | true => rw [e] at h1; exact ⟨r₁, h1⟩
  | false =>
    rw [e] at h1
    obtain ⟨r', h2⟩ := even_side e t j r₁
    exact ⟨r', h1.trans h2⟩

def rep (w : List L) : Nat → List L
  | 0 => []
  | i + 1 => w ++ rep w i

theorem down (n j : Nat) : ∀ (i : Nat) (r : List L), ∃ r', Run (rep (cl n) i) (i * (ct n j + 4)) (ons (lx i ∙ lx (j + 1) ∙ lE n) r) (ons (.aa ∙ lx (j + 1) ∙ lE n) r')
  | 0, r => ⟨r, (Run.refl _).cast rfl (by omega)⟩
  | i + 1, r =>
    have h0 := (lfold i (lx (j + 1)) (lE n)).trans (lfold j (lE n) (lx i ∙ lx (j + 1) ∙ lE n))
    let ⟨r₁, h1⟩ := choose n j (lx i ∙ lx (j + 1) ∙ lE n) r
    let ⟨r', h2⟩ := down n j i r₁
    ⟨r', (((h0.apps r).trans h1).trans h2).cast rfl (by rw [Nat.succ_mul]; omega)⟩

/-- The steps of round `j`. -/
def rt (n j : Nat) : Nat := 5 + ct n j + j * (ct n j + 4)
/-- The calls in round `j`: on the program, and for an even number `j + 1` times on the number. -/
def lg (n j : Nat) : List L := lx j :: (bif od n then [] else List.replicate (j + 1) (lE n))

theorem rep_one (a : L) : ∀ i, rep [a] i = List.replicate i a
  | 0 => rfl
  | i + 1 => congrArg (List.cons a) (rep_one a i)
theorem rep_nil : ∀ i, rep [] i = []
  | 0 => rfl
  | i + 1 => rep_nil i

theorem rt_odd {n : Nat} (h : n % 2 = 1) (j : Nat) : rt n j = n + 21 + j * (n + 20) := by
  unfold rt ct; rw [(od_iff n).2 h]; show 5 + (n + 16) + j * (n + 20) = _; rw [← Nat.add_assoc, Nat.add_comm 5 n]
theorem od_even {n : Nat} (h : n % 2 = 0) : od n = false := by
  cases e : od n with
  | false => rfl
  | true => have := (od_iff n).1 e; omega
theorem rt_even {n : Nat} (h : n % 2 = 0) (j : Nat) : rt n j = n + 26 + j * (2 * n + 43) + j * j * (n + 18) := by
  unfold rt ct; rw [od_even h]
  show 5 + (n + 16 + (j * (n + 18) + 5)) + j * (n + 16 + (j * (n + 18) + 5) + 4) = _
  have e1 : n + 16 + (j * (n + 18) + 5) + 4 = (n + 25) + j * (n + 18) := by omega
  have e2 : j * (2 * n + 43) = j * (n + 18) + j * (n + 25) := by rw [← Nat.mul_add]; congr 1; omega
  have e3 : j * (n + 25 + j * (n + 18)) = j * (n + 25) + j * j * (n + 18) := by rw [Nat.mul_add, Nat.mul_assoc]
  rw [e1, e3, e2]; omega

/-- **One round, with all its calls.** -/
theorem lround (n j : Nat) (r : List L) : ∃ r', Run (lg n j) (rt n j) (ons (.aa ∙ lx j ∙ lE n) r) (ons (.aa ∙ lx (j + 1) ∙ lE n) r') := by
  obtain ⟨r₁, h1⟩ := choose n j (lx j ∙ lx (j + 1) ∙ lE n) r
  obtain ⟨r', h2⟩ := down n j j r₁
  refine ⟨r', ((((lA_rule (lx j) (lE n)).apps r).trans h1).trans h2).cast ?_ rfl⟩
  unfold lg cl
  cases od n with
  | true => show lx j :: rep [] j = _; rw [rep_nil]; rfl
  | false => show lx j :: lE n :: rep [lE n] j = _; rw [rep_one]; rfl

theorem er_E (n : Nat) : er (lE n) = T n := er_em (EvenOdd.pure_T n)
theorem er_x : ∀ j, er (lx j) = x j
  | 0 => rfl
  | j + 1 => congrArg (cc ⬝ ·) (er_x j)
theorem er_c : ∀ r : List Term, (r.map L.c).map er = r
  | [] => rfl
  | t :: r => congrArg (t :: ·) (er_c r)

/-- **One round**: the program gets one letter, the number comes back literally. -/
theorem round (n j : Nat) (r : List Term) : ∃ r', Hd (rt n j) (on (A ⬝ x j ⬝ T n) r) (on (A ⬝ x (j + 1) ⬝ T n) r') := by
  obtain ⟨r', h⟩ := lround n j (r.map .c)
  have h := h.er
  rw [er_ons, er_ons, er_c] at h
  refine ⟨r'.map er, ?_⟩
  have e : ∀ i, er (.aa ∙ lx i ∙ lE n) = A ⬝ x i ⬝ T n := fun i => by show A ⬝ er (lx i) ⬝ er (lE n) = _; rw [er_x, er_E]
  rw [e, e] at h; exact h

/-! ## The closed loop -/

/-- The steps before round `j`. -/
def tt (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => tt n j + rt n j
/-- The calls before round `j`. -/
def lw (n : Nat) : Nat → List L
  | 0 => []
  | j + 1 => lw n j ++ lg n j

theorem tt_long (n : Nat) : ∀ j, j ≤ tt n j
  | 0 => Nat.le_refl _
  | j + 1 => by have := tt_long n j; show _ ≤ tt n j + (5 + _ + _); omega

theorem loop (n : Nat) : ∀ j, ∃ r, Hd (tt n j) (A ⬝ A ⬝ T n) (on (A ⬝ x j ⬝ T n) r)
  | 0 => ⟨[], .refl _⟩
  | j + 1 => let ⟨r, h⟩ := loop n j; let ⟨r', h'⟩ := round n j r; ⟨r', h.trans h'⟩

theorem loop_closed (n : Nat) : PureS (A ⬝ A ⬝ T n) ∧ TransferLoop.sz (A ⬝ A ⬝ T n) = n + 23 ∧ Race.Endless (A ⬝ A ⬝ T n) := by
  have hc : PureS cc := .app .S .S
  have h : PureS A := .app (.app .S hc) hc
  refine ⟨.app (.app h h) (EvenOdd.pure_T n), ?_, fun j => ?_⟩
  · have := EvenOdd.sz_T n
    show 5 + 5 + TransferLoop.sz (T n) = _; omega
  · obtain ⟨r, e⟩ := loop n (j + 1)
    exact e.iter.2 j (tt_long n (j + 1))

theorem lloop (n : Nat) : ∀ j, ∃ r, Run (lw n j) (tt n j) (.aa ∙ .aa ∙ lE n) (ons (.aa ∙ lx j ∙ lE n) r)
  | 0 => ⟨[], .refl _⟩
  | j + 1 => let ⟨r, h⟩ := lloop n j; let ⟨r', h'⟩ := lround n j r; ⟨r', h.trans h'⟩

theorem er_start (n : Nat) : er (.aa ∙ .aa ∙ lE n) = A ⬝ A ⬝ T n := by show A ⬝ A ⬝ er (lE n) = _; rw [er_E]

/-- **The closed run has no other calls.** -/
theorem log_only {n w m u} (h : Run w m (.aa ∙ .aa ∙ lE n) u) : ∃ j, w <+: lw n j := by
  obtain ⟨_, h'⟩ := lloop n (m + 1)
  rcases h.det h' with h | ⟨_, e⟩
  · exact ⟨_, h⟩
  · exact absurd e (by have := tt_long n (m + 1); omega)

/-! ## What a round leaves below is never read -/

theorem nt_A : ¬ Tower A := fun h => nomatch h
theorem nt_x : ∀ j, ¬ Tower (x j)
  | 0 => nt_A
  | _ + 1 => fun h => nomatch h
theorem nt_T : ∀ n, ¬ Tower (T n)
  | 0 => fun h => by cases h with | app h => exact nomatch h
  | n + 1 => fun h => by cases h with | app h => exact nt_T n h

/-- **The outcome of a choice is lost for every later round**: what lies below `A (x j) (T n)` does not matter for the verdict. -/
theorem blind (n j : Nat) (r r' : List Term) : Hits (on (A ⬝ x j ⬝ T n) r) ↔ Hits (on (A ⬝ x j ⬝ T n) r') := two_hits nt_A (nt_x j) (nt_T n) r r'

/-- Does the label occur? -/
def hasA : L → Bool | .aa => true | f ∙ z => hasA f || hasA z | _ => false
theorem hasA_em : ∀ t, hasA (em t) = false
  | .app f z => by show (_ || _) = false; rw [hasA_em f, hasA_em z]; rfl
  | .S => rfl
  | .K => rfl
  | .I => rfl
theorem hasA_x : ∀ j, hasA (lx j) = true
  | 0 => rfl
  | j + 1 => by show (_ || _) = true; rw [hasA_x j, Bool.or_true]
/-- The number is none of the programs. -/
theorem lx_ne (n j : Nat) : lE n ≠ lx j := fun h => by
  have := hasA_x j
  rw [← h, lE, hasA_em] at this; cases this

theorem lw_odd {n : Nat} (h : n % 2 = 1) : ∀ j, lE n ∉ lw n j
  | 0 => fun h => nomatch h
  | j + 1 => by
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact lw_odd h j hm
    · rw [lg, (od_iff n).2 h] at hm
      exact lx_ne n j (List.mem_singleton.1 hm)

/-- **Odd: `A` is never called on the number.** -/
theorem odd_never {n : Nat} (hn : n % 2 = 1) {w m u} (h : Run w m (.aa ∙ .aa ∙ lE n) u) : lE n ∉ w := by
  obtain ⟨j, p⟩ := log_only h
  exact fun hm => lw_odd hn j (p.subset hm)

/-- **Even: in round `j` it is called on the number `j + 1` times.** -/
theorem even_calls {n : Nat} (hn : n % 2 = 0) (j : Nat) : lg n j = lx j :: List.replicate (j + 1) (lE n) := by rw [lg, od_even hn]; rfl

/-! ## The only letter that changes sides is `S` -/

/-- `n` letters `W` on `b`. -/
def itr (W b : Term) : Nat → Term
  | 0 => b
  | n + 1 => W ⬝ itr W b n

theorem nK_itr {W b : Term} (hW : Race.nK W = 0) (hb : Race.nK b = 0) : ∀ n, Race.nK (itr W b n) = 0
  | 0 => hb
  | n + 1 => by have := nK_itr hW hb n; show Race.nK W + Race.nK (itr W b n) = 0; omega

theorem nt_app {W V : Term} (h : ¬ Tower W) : ¬ Tower (W ⬝ V) := fun h' => by cases h' with | app _ => exact h .S
theorem nt_I : ¬ Tower I := fun h => nomatch h
theorem nt_K : ¬ Tower K := fun h => nomatch h

/-- **A letter that is no tower never calls the second side first**, from two letters on. -/
theorem no_second {W b : Term} (hW : ¬ Tower W) (h : Race.nK W = 0) (hb : Race.nK b = 0) (n : Nat) (r : List Term) : ¬ Hits (on (itr W b (n + 2) ⬝ I ⬝ K) r) := fun h' => by
  have hV : ¬ Tower (itr W b (n + 1)) := nt_app hW
  refine no_K (t := W ⬝ itr W b (n + 1) ⬝ I) ?_ ((two_hits hW hV nt_I (K :: r) []).1 h')
  have := nK_itr h hb (n + 1)
  show Race.nK W + Race.nK (itr W b (n + 1)) + 0 = 0; omega

/-- **If the outermost letter, the rest of the word and the first side are no towers, the second side does not matter.**  `V` is any word, and `u` may be run. -/
theorem second_blind {W V u : Term} (hW : ¬ Tower W) (hV : ¬ Tower V) (hu : ¬ Tower u) (w w' : Term) (r r' : List Term) :
    Hits (on (W ⬝ V ⬝ u ⬝ w) r) ↔ Hits (on (W ⬝ V ⬝ u ⬝ w') r') := two_hits hW hV hu (w :: r) (w' :: r')

theorem tower_Pt {W : Term} (h : Tower W) : ∃ k, W = Pt k := by
  induction h with
  | S => exact ⟨0, rfl⟩
  | app _ ih => obtain ⟨k, rfl⟩ := ih; exact ⟨k + 1, rfl⟩

/-- A tower on two inert sides: what lies below does not matter, if there is something. -/
theorem tower_tail {W : Term} (hW : Tower W) : ∀ {u w : Term}, hdS u = false → hdS w = false → ∀ c c' r r', Hits (on (W ⬝ u ⬝ w ⬝ c) r) ↔ Hits (on (W ⬝ u ⬝ w ⬝ c') r') := by
  have inert : ∀ {u : Term}, hdS u = false → ∀ a b r, Hits (on (u ⬝ a ⬝ b) r) ↔ hdK u = true := by
    intro u h a b r
    cases e : hdK u with
    | true => exact ⟨fun _ => rfl, fun _ => ⟨0, _, .refl _, (hdK_eq (a :: b :: r) u).trans e⟩⟩
    | false => exact ⟨fun h' => absurd h' (Forget.not_hits (.refl _) ((hdK_eq (a :: b :: r) u).trans e) ((hdS_eq (a :: b :: r) u).trans h)), fun h => nomatch h⟩
  induction hW with
  | S =>
    intro u w h1 _ c c' r r'
    exact ((Forget.hits_hd ((half_rule u w c).apps r)).trans (inert h1 _ _ r)).trans ((Forget.hits_hd ((half_rule u w c').apps r')).trans (inert h1 _ _ r')).symm
  | @app W _ ih =>
    intro u w h1 h2 c c' r r'
    exact ((Forget.hits_hd ((half_rule W u w).apps (c :: r))).trans (ih (w := u ⬝ w) h2 h1 c c' r r')).trans (Forget.hits_hd ((half_rule W u w).apps (c' :: r'))).symm

theorem sides_tail (b c c' : Term) (r r' : List Term) : Hits (on (b ⬝ I ⬝ K ⬝ c) r) ↔ Hits (on (b ⬝ I ⬝ K ⬝ c') r') := by
  rcases ReturnBase.tower_em b with h | h
  · exact tower_tail h rfl rfl c c' r r'
  · exact two_hits h nt_I nt_K (c :: r) (c' :: r')

/-- The letter `S (S S)` passes both sides on. -/
theorem pass (b : Term) : ∀ (n : Nat) (c : Term) (r : List Term), ∃ c' r', Hits (on (itr (Pt 2) b n ⬝ I ⬝ K ⬝ c) r) ↔ Hits (on (b ⬝ I ⬝ K ⬝ c') r')
  | 0, c, r => ⟨c, r, Iff.rfl⟩
  | n + 1, c, r =>
    have h : ∃ a, Hd 3 (Pt 2 ⬝ itr (Pt 2) b n ⬝ I ⬝ K) (itr (Pt 2) b n ⬝ I ⬝ K ⬝ a) := ⟨_, .of_runH rfl⟩
    let ⟨a, h⟩ := h
    let ⟨c', r', e⟩ := pass b n a (c :: r)
    ⟨c', r', (Forget.hits_hd (h.apps (c :: r))).trans e⟩

/-- Longer towers with an odd number of letters above `S S` give both places to the first side. -/
theorem both_first {b : Term} (hb : Race.nK b = 0) (k : Nat) : ∀ (n : Nat) (q : Term) (r : List Term), hdS q = false → hdK q = false → Race.nK q = 0 →
    ¬ Hits (on (itr (Pt (2 * k + 4)) b n ⬝ I ⬝ q) r)
  | 0, q, r, h1, h2, h3 => by
    rcases ReturnBase.tower_em b with h | h
    · exact ReturnBase.tower_waits h rfl rfl h1 h2 r
    · have hq : ¬ Tower q := fun h => by cases h with | S => cases h1 | app _ => cases h1
      exact fun h' => no_K (t := b ⬝ I ⬝ q) (by show Race.nK b + 0 + Race.nK q = 0; omega) ((two_hits h nt_I hq r []).1 h')
  | n + 1, q, r, h1, h2, h3 => by
    obtain ⟨a, e⟩ := EvenOdd.plain (2 * k + 3) (itr (Pt (2 * k + 4)) b n) I q
    obtain ⟨l, hl⟩ := EvenOdd.y_odd_two (itr (Pt (2 * k + 4)) b n) I k
    rw [hl] at e
    intro h'
    have h4 := (Forget.hits_hd (e.apps r)).1 h'
    have h5 : on (on (itr (Pt (2 * k + 4)) b n ⬝ I ⬝ (I ⬝ (itr (Pt (2 * k + 4)) b n ⬝ I))) l ⬝ q ⬝ a) r
        = on (itr (Pt (2 * k + 4)) b n ⬝ I ⬝ (I ⬝ (itr (Pt (2 * k + 4)) b n ⬝ I))) (l ++ q :: a :: r) := EvenOdd.on_on _ l q (a :: r)
    rw [show List.foldl Term.app _ r = _ from h5] at h4
    have nP : ∀ j, Race.nK (Pt j) = 0 := fun j => by induction j with | zero => rfl | succ j ih => show 0 + Race.nK (Pt j) = 0; omega
    have := nK_itr (nP (2 * k + 4)) hb n
    exact both_first hb k n _ _ rfl rfl (by show 0 + (Race.nK (itr (Pt (2 * k + 4)) b n) + 0) = 0; omega) h4

/-- **A tower that is not `S`**: `S S`, `S (S (S S))`, … call the first side; `S (S S)` passes both on; the others give both places to the first side. -/
theorem only_S_tower {b : Term} (hb : Race.nK b = 0) (k n m : Nat) (c c' : Term) (r r' : List Term) :
    Hits (on (itr (Pt (k + 1)) b (n + 1) ⬝ I ⬝ K ⬝ c) r) ↔ Hits (on (itr (Pt (k + 1)) b (m + 1) ⬝ I ⬝ K ⬝ c') r') := by
  rcases (by omega : k = 0 + 2 * (k / 2) ∨ k = 1 ∨ k = 2 * ((k - 3) / 2) + 3) with e | e | e
  · have key : ∀ n c r, ¬ Hits (on (itr (Pt (k + 1)) b (n + 1) ⬝ I ⬝ K ⬝ c) r) := fun n c r => by
      obtain ⟨a, h⟩ := EvenOdd.plain k (itr (Pt (k + 1)) b n) I K
      obtain ⟨l, hl⟩ := EvenOdd.y_front (itr (Pt (k + 1)) b n) I 0 (k / 2)
      rw [← e] at hl
      rw [hl] at h
      exact Forget.not_hits (h.apps (c :: r)) ((hdK_eq (K :: a :: c :: r) _).trans ((hdK_eq l I))) ((hdS_eq (K :: a :: c :: r) _).trans (hdS_eq l I))
    exact ⟨fun h => absurd h (key n c r), fun h => absurd h (key m c' r')⟩
  · subst e
    obtain ⟨a, q, h1⟩ := pass b (n + 1) c r
    obtain ⟨a', q', h2⟩ := pass b (m + 1) c' r'
    exact (h1.trans (sides_tail b a a' q q')).trans h2.symm
  · have key : ∀ n c r, ¬ Hits (on (itr (Pt (k + 1)) b (n + 1) ⬝ I ⬝ K ⬝ c) r) := fun n c r h' => by
      generalize (k - 3) / 2 = i at e; subst e
      obtain ⟨a, h⟩ := EvenOdd.plain (2 * i + 3) (itr (Pt (2 * i + 4)) b n) I K
      obtain ⟨l, hl⟩ := EvenOdd.y_odd_two (itr (Pt (2 * i + 4)) b n) I i
      rw [hl] at h
      have h4 := (Forget.hits_hd (h.apps (c :: r))).1 h'
      have h5 : on (on (itr (Pt (2 * i + 4)) b n ⬝ I ⬝ (I ⬝ (itr (Pt (2 * i + 4)) b n ⬝ I))) l ⬝ K ⬝ a) (c :: r)
          = on (itr (Pt (2 * i + 4)) b n ⬝ I ⬝ (I ⬝ (itr (Pt (2 * i + 4)) b n ⬝ I))) (l ++ K :: a :: c :: r) := EvenOdd.on_on _ l K (a :: c :: r)
      rw [show List.foldl Term.app _ (c :: r) = _ from h5] at h4
      have nP : ∀ j, Race.nK (Pt j) = 0 := fun j => by induction j with | zero => rfl | succ j ih => show 0 + Race.nK (Pt j) = 0; omega
      have := nK_itr (nP (2 * i + 4)) hb n
      exact both_first hb i n _ _ rfl rfl (by show 0 + (Race.nK (itr (Pt (2 * i + 4)) b n) + 0) = 0; omega) h4
    exact ⟨fun h => absurd h (key n c r), fun h => absurd h (key m c' r')⟩

/-- **No letter but `S` changes sides.** -/
theorem only_S {W b : Term} (hS : W ≠ S) (h : Race.nK W = 0) (hb : Race.nK b = 0) (n m : Nat) (c c' : Term) (r r' : List Term) :
    Hits (on (itr W b (n + 2) ⬝ I ⬝ K ⬝ c) r) ↔ Hits (on (itr W b (m + 2) ⬝ I ⬝ K ⬝ c') r') := by
  rcases ReturnBase.tower_em W with hW | hW
  · obtain ⟨k, rfl⟩ := tower_Pt hW
    cases k with
    | zero => exact absurd rfl hS
    | succ k => exact only_S_tower hb k (n + 1) (m + 1) c c' r r'
  · exact ⟨fun h' => absurd h' (no_second hW h hb n (c :: r)), fun h' => absurd h' (no_second hW h hb m (c' :: r'))⟩

theorem T_itr : ∀ n, T n = itr S vh n
  | 0 => rfl
  | n + 1 => congrArg (S ⬝ ·) (T_itr n)

/-- **`S` does**: on `vh` the second side is called first if and only if the number is even. -/
theorem T_sides (n : Nat) (r : List Term) : Hits (on (itr S vh n ⬝ I ⬝ K) r) ↔ n % 2 = 0 := by
  obtain ⟨q, h⟩ := lpick n (.c I) (.c K) (r.map .c)
  have h := h.er
  rw [er_ons, er_ons, er_c, show er (lE n ∙ .c I ∙ .c K) = itr S vh n ⬝ I ⬝ K from by show er (lE n) ⬝ I ⬝ K = _; rw [er_E, T_itr]] at h
  cases e : od n with
  | true =>
    have := (od_iff n).1 e
    rw [e] at h
    exact ⟨fun h' => absurd h' (Forget.not_hits h (hdK_eq _ I) (hdS_eq _ I)), fun h' => absurd h' (by omega)⟩
  | false =>
    rw [e] at h
    refine ⟨fun _ => ?_, fun _ => ⟨_, _, h, hdK_eq _ K⟩⟩
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h
    · rw [(od_iff n).2 h] at e; cases e

end BranchReturn
