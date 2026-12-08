import Ski.ReturnBase
open Term

/-!
# The right-S rank never grows, and each `S` put on an inert number costs the program one unit of it (UNIV-P4-FEEDBACK §128)

Notes: `notes/UNIV-P4-FEEDBACK.md` §128; `notes/checks/univ/fb156_rank.py`.

* **The rank** `rk`: 0 for a combinator, `rk (t S) = rk t + 1`, and `rk (t c) = max (rk t) (rk c)` for `c ≠ S`.  It counts the arguments `S` of one spine, and takes the largest count in the term.
  `St` is one contraction of an `S`-redex at any place.  **`rk_st`: such a step never raises the rank**; so a head run does not either (`rk_hd`).  A head step of `K` or `I` does not raise it (`rk_step`), but a step of `I` or `K`
  inside an argument can: `inner_I`, `inner_K`.  `rk_sub`: subterms have at most the rank of the whole, `rk_on`: so the head part and every entry of a state.
* **The price of `S`.**  `N` is a mark, `K` or `I`, which a run through `S`-heads (`Hd`) leaves alone; `tw N k = S^k(N)`.  `Cap N R t` says: wherever some `f` is applied to `S^k(N)` in `t`, `rk f + k ≤ R`.
  **`Cap.st`: no `S`-step, at any place, destroys this.**  `price`: let `p` and the entries `r` be free of `N`.  If `p N r ⋯` runs to `v`, then `rk f + k ≤ rk p` for every part `f (S^k(N))` of `v`.
  `first_arg`: so `S^k(N)` as an argument of the head, first or later, has `k ≤ rk p`.  The entries `r` may be any terms without `N`: for an inert number a program or a supply of `S` to its right is of no use.
* **No endless successor** (`inc_pays`, `no_inc`): if `p N r ⋯` runs to `p' (S N) r' ⋯`, then `rk p' + 1 ≤ rk p`.  So there is no sequence of terms `p₀, p₁, …` without `N` with `p_j N ⇒ p_{j+1} (S N)` for every `j`.
  `no_inc` speaks of separate runs, each with entries free of `N`; in one continuing run the leftovers do hold `N` (see `up_one`).  For a single run cite `price` or `first_arg`, or `bounded`.
* **Any start** (`bounded`): for every term `t`, with `N` anywhere and any number of times, there is an `R` such that every argument `S^k(N)` in the run of `t` has `k ≤ R`.  `NoGrowth` has this for numbers that are run, in the machine of `EvenOdd`.
* **The bound is sharp** (`up_run`, `rk_up`, `up_pure`): for every `p ≠ S` and `k` the term `up p k`, with `3 k` leaves more than `p`, takes `N` to `p (S^k(N)) ⋯` in `2 k` steps and has rank `rk p + k`.
* **Why GO BACK is not covered.**  In `ReturnBase` the number has the main program in its base, and the base is run.  There the code that puts the next `S` on the number comes out of the number, which is not a mark.

**What this is not.**  It is about a number that stays inert.  Nothing is said about numbers whose base holds code, nor about numbers that are read, nor about successors that only act like `S N` and do not have this form; so nothing
about a program to the right of a number that runs.  A pure S term is free of the marks (`not_part_pure`), so the theorems hold for every closed pure S program.  The mark is an atom; a statement for an arbitrary term in the place of `N` is not made.  Nothing is said about universality.
-/

namespace RightRank
open ParityStack SteeredLoop
open ParityReader (hdS)

/-! ## The rank -/

/-- The largest number of arguments `S` on one spine. -/
def rk : Term → Nat
  | .app f .S => rk f + 1
  | .app f c => max (rk f) (rk c)
  | _ => 0

theorem rk_S (f : Term) : rk (f ⬝ S) = rk f + 1 := rfl
theorem rk_app (f : Term) {c : Term} (h : c ≠ S) : rk (f ⬝ c) = max (rk f) (rk c) := by
  cases c with
  | S => exact absurd rfl h
  | K => rfl
  | I => rfl
  | app => rfl

theorem rk_fun (f c : Term) : rk f ≤ rk (f ⬝ c) := by
  cases c with
  | S => exact Nat.le_succ _
  | K => exact Nat.le_max_left _ _
  | I => exact Nat.le_max_left _ _
  | app => exact Nat.le_max_left _ _
theorem rk_arg (f c : Term) : rk c ≤ rk (f ⬝ c) := by
  cases c with
  | S => exact Nat.zero_le _
  | K => exact Nat.zero_le _
  | I => exact Nat.zero_le _
  | app => exact Nat.le_max_right _ _

theorem rk_mono {f f' : Term} (h : rk f' ≤ rk f) (c : Term) : rk (f' ⬝ c) ≤ rk (f ⬝ c) := by
  cases c with
  | S => exact Nat.succ_le_succ h
  | K => exact Nat.max_le.2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | I => exact Nat.max_le.2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | app => exact Nat.max_le.2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- The contraction of an `S`-redex. -/
theorem rk_S3 (a b c : Term) : rk (a ⬝ c ⬝ (b ⬝ c)) ≤ rk (S ⬝ a ⬝ b ⬝ c) := by
  have ha : rk a ≤ rk (S ⬝ a ⬝ b) := Nat.le_trans (rk_arg S a) (rk_fun _ _)
  have hb : rk b ≤ rk (S ⬝ a ⬝ b) := rk_arg _ _
  rw [rk_app (a ⬝ c) (c := b ⬝ c) (fun h => nomatch h)]
  exact Nat.max_le.2 ⟨rk_mono ha c, rk_mono hb c⟩

/-- One contraction of an `S`-redex, at any place. -/
inductive St : Term → Term → Prop
  | red (a b c : Term) : St (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | left {f f' : Term} (c : Term) : St f f' → St (f ⬝ c) (f' ⬝ c)
  | right (f : Term) {c c' : Term} : St c c' → St (f ⬝ c) (f ⬝ c')

theorem St.app {t u : Term} (h : St t u) : ∃ x y, u = x ⬝ y := by
  cases h <;> exact ⟨_, _, rfl⟩
theorem St.from_app {t u : Term} (h : St t u) : ∃ x y, t = x ⬝ y := by
  cases h <;> exact ⟨_, _, rfl⟩
theorem St.ne_S {t u : Term} (h : St t u) : u ≠ S := by
  obtain ⟨_, _, rfl⟩ := h.app; exact fun h => nomatch h
theorem St.ne_S' {t u : Term} (h : St t u) : t ≠ S := by
  obtain ⟨_, _, rfl⟩ := h.from_app; exact fun h => nomatch h

/-- **An `S`-step at any place never raises the rank.** -/
theorem rk_st {t u : Term} (h : St t u) : rk u ≤ rk t := by
  induction h with
  | red a b c => exact rk_S3 a b c
  | left c _ ih => exact rk_mono ih c
  | right f h ih =>
    rw [rk_app _ h.ne_S, rk_app _ h.ne_S']
    exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

/-- A head step of any combinator does not raise it. -/
theorem rk_step {t u : Term} (h : Step t u) : rk u ≤ rk t := by
  induction h with
  | S a b c => exact rk_S3 a b c
  | K x y => exact Nat.le_trans (rk_arg K x) (rk_fun _ _)
  | I x => exact rk_arg I x
  | left c _ ih => exact rk_mono ih c

/-- Inside an argument a step of `I` can raise it: from `S S (I S)`, rank 1, to `S S S`, rank 2. -/
theorem inner_I : Step (I ⬝ S) S ∧ rk (S ⬝ S ⬝ (I ⬝ S)) = 1 ∧ rk (S ⬝ S ⬝ S) = 2 := ⟨.I S, rfl, rfl⟩
/-- The same with `K S K`. -/
theorem inner_K : Step (K ⬝ S ⬝ K) S ∧ rk (S ⬝ S ⬝ (K ⬝ S ⬝ K)) = 1 ∧ rk (S ⬝ S ⬝ S) = 2 := ⟨.K S K, rfl, rfl⟩

/-- A step of a head run is an `S`-step. -/
theorem St.of_step {t u : Term} (h : Step t u) : hdS t = true → St t u := by
  induction h with
  | S a b c => exact fun _ => .red a b c
  | K x y => exact fun h => nomatch h
  | I x => exact fun h => nomatch h
  | left c _ ih => exact fun h => .left c (ih h)

/-- **A head run never raises the rank.** -/
theorem rk_hd {n : Nat} {t v : Term} (h : Hd n t v) : rk v ≤ rk t := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step h1 _ _ ih => exact Nat.le_trans ih (rk_step (step?_sound h1))

/-- `u` is a part of `t`. -/
inductive Part (u : Term) : Term → Prop
  | refl : Part u u
  | left {f : Term} (c : Term) : Part u f → Part u (f ⬝ c)
  | right (f : Term) {c : Term} : Part u c → Part u (f ⬝ c)

/-- **Parts have at most the rank of the whole.** -/
theorem rk_sub {u t : Term} (h : Part u t) : rk u ≤ rk t := by
  induction h with
  | refl => exact Nat.le_refl _
  | left c _ ih => exact Nat.le_trans ih (rk_fun _ _)
  | right f _ ih => exact Nat.le_trans ih (rk_arg _ _)

theorem Part.on {u : Term} : ∀ (r : List Term) {t : Term}, Part u t → Part u (on t r)
  | [], _, h => h
  | c :: r, _, h => Part.on r (.left c h)
theorem Part.entry {q : Term} : ∀ {r : List Term} (t : Term), q ∈ r → Part q (SteeredLoop.on t r)
  | c :: r, t, h => by
    cases h with
    | head => exact Part.on r (.right t .refl)
    | tail _ h => exact Part.entry (t ⬝ c) h

/-- The head part and every entry of a state. -/
theorem rk_on (t : Term) (r : List Term) : rk t ≤ rk (on t r) ∧ ∀ q ∈ r, rk q ≤ rk (on t r) :=
  ⟨rk_sub (Part.on r .refl), fun _ h => rk_sub (Part.entry t h)⟩

/-! ## The price of `S` -/

/-- `S^k(N)`. -/
def tw (N : Term) : Nat → Term
  | 0 => N
  | k + 1 => S ⬝ tw N k

/-- The marks: a run through `S`-heads does not contract them. -/
def Mark (N : Term) : Prop := N = K ∨ N = I

theorem tw_ne_S {N : Term} (hN : Mark N) : ∀ k, tw N k ≠ S
  | 0 => by rcases hN with rfl | rfl <;> exact fun h => nomatch h
  | _ + 1 => fun h => nomatch h
theorem rk_tw {N : Term} (hN : Mark N) : ∀ k, rk (tw N k) = 0
  | 0 => by rcases hN with rfl | rfl <;> rfl
  | k + 1 => by
    show rk (S ⬝ tw N k) = 0
    rw [rk_app _ (tw_ne_S hN k), rk_tw hN k]; rfl
theorem tw_app {N b c : Term} (hN : Mark N) : ∀ {k : Nat}, b ⬝ c = tw N k → ∃ j, k = j + 1 ∧ b = S ∧ c = tw N j
  | 0, h => by rcases hN with rfl | rfl <;> exact nomatch h
  | j + 1, h => by
    have h : b ⬝ c = S ⬝ tw N j := h
    injection h with h1 h2
    exact ⟨j, rfl, h1, h2⟩

/-- Wherever some `f` is applied to `S^k(N)`, `rk f + k ≤ R`. -/
def Cap (N : Term) (R : Nat) : Term → Prop
  | .app f c => Cap N R f ∧ Cap N R c ∧ ∀ k, c = tw N k → rk f + k ≤ R
  | _ => True

/-- The contraction of an `S`-redex keeps the bound: a new `S^(k+1)(N)` needs an argument `S` in front of `S^k(N)`. -/
theorem Cap.red {N : Term} (hN : Mark N) {R : Nat} {a b c : Term} (h : Cap N R (S ⬝ a ⬝ b ⬝ c)) : Cap N R (a ⬝ c ⬝ (b ⬝ c)) := by
  obtain ⟨⟨⟨_, ca, _⟩, cb, _⟩, cc, hc⟩ := h
  have ha : rk a ≤ rk (S ⬝ a) := rk_arg S a
  have ha' : rk a ≤ rk (S ⬝ a ⬝ b) := Nat.le_trans ha (rk_fun _ _)
  have hb : rk b ≤ rk (S ⬝ a ⬝ b) := rk_arg _ _
  refine ⟨⟨ca, cc, fun k e => ?_⟩, ⟨cb, cc, fun k e => ?_⟩, fun k e => ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_right ha' k) (hc k e)
  · exact Nat.le_trans (Nat.add_le_add_right hb k) (hc k e)
  · obtain ⟨j, rfl, rfl, rfl⟩ := tw_app hN e
    have h1 := hc j rfl
    rw [rk_S] at h1
    rw [rk_app _ (tw_ne_S hN j), rk_tw hN j, Nat.max_eq_left (Nat.zero_le _)]
    omega

/-- A contraction does not make a term `S^k(N)`. -/
theorem no_tw {N : Term} (hN : Mark N) {t u : Term} (h : St t u) : ∀ {k : Nat}, u = tw N k → False := by
  induction h with
  | red a b c =>
    intro k e
    obtain ⟨_, _, h, _⟩ := tw_app hN e
    exact nomatch h
  | left c h _ =>
    intro k e
    obtain ⟨_, _, h', _⟩ := tw_app hN e
    exact h.ne_S h'
  | right f _ ih =>
    intro k e
    obtain ⟨_, _, _, h'⟩ := tw_app hN e
    exact ih h'

/-- **No `S`-step, at any place, destroys the bound.** -/
theorem Cap.st {N : Term} (hN : Mark N) {R : Nat} {t u : Term} (h : St t u) : Cap N R t → Cap N R u := by
  induction h with
  | red a b c => exact Cap.red hN
  | left c h ih => exact fun ⟨h1, h2, h3⟩ => ⟨ih h1, h2, fun k e => Nat.le_trans (Nat.add_le_add_right (rk_st h) k) (h3 k e)⟩
  | right f h ih =>
    refine fun ⟨h1, h2, _⟩ => ⟨h1, ih h2, fun k e => ?_⟩
    exact (no_tw hN h e).elim

theorem Cap.hd {N : Term} (hN : Mark N) {R n : Nat} {t v : Term} (h : Hd n t v) : Cap N R t → Cap N R v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun c => ih (Cap.st hN (St.of_step (step?_sound h1) h2) c)

theorem Cap.part {N : Term} {R : Nat} {f t : Term} {k : Nat} (h : Part (f ⬝ tw N k) t) : Cap N R t → rk f + k ≤ R := by
  induction h with
  | refl => exact fun h => h.2.2 k rfl
  | left c _ ih => exact fun h => ih h.1
  | right f _ ih => exact fun h => ih h.2.1

theorem part_tw (N : Term) : ∀ k, Part N (tw N k)
  | 0 => .refl
  | k + 1 => .right S (part_tw N k)

/-- A term without `N` has every bound. -/
theorem Cap.free {N : Term} {R : Nat} : ∀ {t : Term}, ¬ Part N t → Cap N R t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f _, h => ⟨Cap.free fun p => h (.left _ p), Cap.free fun p => h (.right f p), fun k e => (h (.right f (e ▸ part_tw N k))).elim⟩

theorem Cap.on {N : Term} {R : Nat} : ∀ {r : List Term} {t : Term}, Cap N R t → (∀ q ∈ r, ¬ Part N q) → Cap N R (SteeredLoop.on t r)
  | [], _, h, _ => h
  | c :: r, t, h, hr =>
    have hc : ¬ Part N c := hr c (List.mem_cons_self ..)
    Cap.on (r := r) (t := t ⬝ c) ⟨h, .free hc, fun k e => (hc (e ▸ part_tw N k)).elim⟩ fun q hq => hr q (List.mem_cons_of_mem _ hq)

theorem tw_zero {N : Term} (hN : Mark N) {k : Nat} (h : N = tw N k) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rcases hN with rfl | rfl <;> exact nomatch h

theorem cap_start {N : Term} (hN : Mark N) {p : Term} (hp : ¬ Part N p) {r : List Term} (hr : ∀ q ∈ r, ¬ Part N q) : Cap N (rk p) (on (p ⬝ N) r) := by
  refine Cap.on (t := p ⬝ N) ⟨.free hp, ?_, fun k e => ?_⟩ hr
  · rcases hN with rfl | rfl <;> exact trivial
  · rw [tw_zero hN e]; exact Nat.le_refl _

/-- **The price of `S`**: `p` and the entries `r` are free of the mark `N`.  Wherever in the run of `p N r ⋯` some `f` is applied to `S^k(N)`, `f` has lost `k` units of rank. -/
theorem price {N : Term} (hN : Mark N) {p : Term} (hp : ¬ Part N p) {r : List Term} (hr : ∀ q ∈ r, ¬ Part N q) {n : Nat} {v f : Term} {k : Nat}
    (h : Hd n (on (p ⬝ N) r) v) (hv : Part (f ⬝ tw N k) v) : rk f + k ≤ rk p :=
  Cap.part hv (Cap.hd hN h (cap_start hN hp hr))

/-- An argument `S^k(N)` of the head has `k ≤ rk p`; `s` are the arguments before it, none if it is the first. -/
theorem first_arg {N : Term} (hN : Mark N) {p : Term} (hp : ¬ Part N p) {r : List Term} (hr : ∀ q ∈ r, ¬ Part N q) {n : Nat} {a : Term} {s s' : List Term} {k : Nat}
    (h : Hd n (on (p ⬝ N) r) (on (on a s ⬝ tw N k) s')) : k ≤ rk p :=
  Nat.le_trans (Nat.le_add_left _ _) (price hN hp hr h (Part.on s' .refl))

/-! ## No endless successor -/

/-- **One successor costs one unit of rank.** -/
theorem inc_pays {N : Term} (hN : Mark N) {p p' : Term} (hp : ¬ Part N p) {r r' : List Term} (hr : ∀ q ∈ r, ¬ Part N q) {n : Nat}
    (h : Hd n (on (p ⬝ N) r) (on (p' ⬝ (S ⬝ N)) r')) : rk p' + 1 ≤ rk p :=
  price (k := 1) hN hp hr h (Part.on r' .refl)

/-- **There are no terms `p₀, p₁, …` without `N` with `p_j N ⇒ p_{j+1} (S N)` for every `j`**, whatever stands to the right of `N`, as long as it does not hold `N`. -/
theorem no_inc {N : Term} (hN : Mark N) (p : Nat → Term) (hp : ∀ j, ¬ Part N (p j)) :
    ¬ ∀ j, ∃ n r r', (∀ q ∈ r, ¬ Part N q) ∧ Hd n (on (p j ⬝ N) r) (on (p (j + 1) ⬝ (S ⬝ N)) r') := by
  intro h
  have down : ∀ j, rk (p j) + j ≤ rk (p 0) := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      obtain ⟨n, r, r', hr, hd⟩ := h j
      have := inc_pays hN (hp j) hr hd
      omega
  have := down (rk (p 0) + 1)
  omega

theorem not_part_pure {N t : Term} (hN : Mark N) (h : HnfS.PureS t) : ¬ Part N t := by
  intro p
  induction p with
  | refl => rcases hN with rfl | rfl <;> exact nomatch h
  | left c _ ih => exact ih h.app_inv.1
  | right f _ ih => exact ih h.app_inv.2

/-! ## Any start -/

theorem Cap.mono {N : Term} {R R' : Nat} (h : R ≤ R') : ∀ {t : Term}, Cap N R t → Cap N R' t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app _ _, ⟨a, b, c⟩ => ⟨Cap.mono h a, Cap.mono h b, fun k e => Nat.le_trans (c k e) h⟩

theorem tw_sz {N : Term} (hN : Mark N) : ∀ k, TransferLoop.sz (tw N k) = k + 1
  | 0 => by rcases hN with rfl | rfl <;> rfl
  | k + 1 => by show 1 + TransferLoop.sz (tw N k) = _; rw [tw_sz hN k]; omega

/-- Every term has some bound, wherever and however often it holds `N`. -/
theorem Cap.ex {N : Term} (hN : Mark N) : ∀ t : Term, ∃ R, Cap N R t
  | .S => ⟨0, trivial⟩
  | .K => ⟨0, trivial⟩
  | .I => ⟨0, trivial⟩
  | .app f c =>
    let ⟨R₁, h₁⟩ := Cap.ex hN f
    let ⟨R₂, h₂⟩ := Cap.ex hN c
    ⟨R₁ + R₂ + rk f + TransferLoop.sz c, Cap.mono (by omega) h₁, Cap.mono (by omega) h₂, fun k e => by
      have := tw_sz hN k; rw [← e] at this; omega⟩

/-- **From any start term, with `N` anywhere and any number of times, the arguments `S^k(N)` stay bounded**, while `N` is inert. -/
theorem bounded {N : Term} (hN : Mark N) (t : Term) : ∃ R, ∀ n v f k, Hd n t v → Part (f ⬝ tw N k) v → k ≤ R :=
  let ⟨R, h⟩ := Cap.ex hN t
  ⟨R, fun _ _ _ _ hd p => Nat.le_trans (Nat.le_add_left _ _) (Cap.part p (Cap.hd hN hd h))⟩

/-! ## The bound is sharp -/

/-- `k` successors in front of `p`: each is `S (S p) S`, 3 leaves more. -/
def up (p : Term) : Nat → Term
  | 0 => p
  | k + 1 => S ⬝ (S ⬝ up p k) ⬝ S

theorem up_one (p N : Term) : Hd 2 (S ⬝ (S ⬝ p) ⬝ S ⬝ N) (p ⬝ (S ⬝ N) ⬝ (N ⬝ (S ⬝ N))) := .of_runH rfl

theorem tw_S (N : Term) : ∀ k, tw (S ⬝ N) k = tw N (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (S ⬝ ·) (tw_S N k)

/-- **`up p k N` goes to `p (S^k(N)) ⋯` in `2 k` steps**, for every term `N`. -/
theorem up_run (p : Term) : ∀ (k : Nat) (N : Term) (r : List Term), ∃ r', Hd (2 * k) (on (up p k ⬝ N) r) (on (p ⬝ tw N k) r')
  | 0, _, r => ⟨r, .refl _⟩
  | k + 1, N, r => by
    obtain ⟨r', h⟩ := up_run p k (S ⬝ N) (N ⬝ (S ⬝ N) :: r)
    rw [tw_S] at h
    exact ⟨r', (((up_one (up p k) N).apps r).trans h).cast (by omega)⟩

theorem up_ne_S {p : Term} (hp : p ≠ S) : ∀ k, up p k ≠ S
  | 0 => hp
  | _ + 1 => fun h => nomatch h

/-- and its rank is exactly `rk p + k`. -/
theorem rk_up {p : Term} (hp : p ≠ S) : ∀ k, rk (up p k) = rk p + k
  | 0 => rfl
  | k + 1 => by
    show rk (S ⬝ (S ⬝ up p k) ⬝ S) = rk p + (k + 1)
    rw [rk_S, rk_app S (c := S ⬝ up p k) (fun h => nomatch h), rk_app _ (up_ne_S hp k), rk_up hp k]
    have : rk S = 0 := rfl
    omega

theorem up_pure {p : Term} (hp : HnfS.PureS p) : ∀ k, HnfS.PureS (up p k)
  | 0 => hp
  | k + 1 => .app (.app .S (.app .S (up_pure hp k))) .S

end RightRank
