import Ski.SI3Decidability
import Ski.HelperComplete

/-!
# The Church floor of `{S, B, W, I}` is sharp

`SI3Decidability.sbwi_church_lower_bound` says that a term over `{S, B, W, I}` applied to an
`n`-iterator returns at least `n` iterations.  Here: with `C` the bound fails.  The term
`one_sbci = B B (C I I)` over `{S, B, C, I}` sends every positive Church numeral to the first:
`one_sbci c_n f x ↠ c_n I (f x) ↠ f x` (`one_sbci_spec`).
-/

namespace ChurchFloor
open WeakBases SI3Decidability HelperComplete

def one_sbci : BTerm := cB ⋄ cB ⋄ absorb_sbci

theorem one_sbci_inBasis : InBasis basisSBCI one_sbci := ⟨⟨rfl, rfl⟩, absorb_sbci_inBasis⟩

theorem sub_SBI_SBCI : Sub basisSBI basisSBCI := by
  intro c h
  cases c <;> first | rfl | cases h

/-- `one_sbci c f x ↠ c I (f x)` for every term `c`. -/
theorem one_sbci_steps (c f x : BTerm) :
    BSteps basisSBCI (one_sbci ⋄ c ⋄ f ⋄ x) (c ⋄ cI ⋄ (f ⋄ x)) :=
  .step (.appL x (.appL f (.B cB absorb_sbci c rfl)))
    (.step (.B (absorb_sbci ⋄ c) f x rfl) (absorb_sbci_spec c (f ⋄ x)))

/-- Over `{S, B, C, I}` every positive Church numeral is sent to the first. -/
theorem one_sbci_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBCI (one_sbci ⋄ churchSBI n ⋄ f ⋄ x) (f ⋄ x) :=
  (one_sbci_steps (churchSBI n) f x).trans
    (bsteps_mono sub_SBI_SBCI (church_absorb_spec n (f ⋄ x)))

/-! ## The floor for the numerals as terms

`SI3Decidability.sbwi_church_lower_bound` is stated for an iterator atom.  Here the same bound is
proved for the numeral terms `churchSBI n` themselves, over the ordinary steps of `{S, B, W, I}`:
`F ⋄ churchSBI n ⋄ f ⋄ x ↠ f^k x` forces `n + 1 ≤ k` (`floor_terms`; `churchSBI n` is the
numeral `n + 1`).

Proof.  Mark the displayed numeral: a marked term `M` has a leaf `num m` standing for
`churchSBI (m + 1)`.  Numerals are normal (`num_normal`), so every step of the erased term is a
step of the marked term (`lift`), where a marked numeral steps only by
`num (m+1) g → B g (num m g)` and `num 0 g → B g (I g)`.  Weights: a variable weighs 1, `num m`
weighs `m + 1`, a combinator 0.  Property `P`: in every subterm `p q` with a mark in `p`, `q` has
weight at least 1.  Steps preserve `P` (`P_step`) and, under `P`, never lower the weight
(`wt_mono`).  The weight starts at `n + 2` and ends at `k + 1`.
-/

/-- Terms with marked numerals: `num m` stands for the term `churchSBI (m + 1)`. -/
inductive M | comb (c : Comb) | var (n : Nat) | num (m : Nat) | app (f a : M)
open M
def er : M → BTerm
  | .comb c => .comb c | .var n => .var n | .num m => churchSBI (m+1) | .app f a => .app (er f) (er a)
def wt : M → Nat
  | .comb _ => 0 | .var _ => 1 | .num m => m+1 | .app f a => wt f + wt a
def mk : M → Prop
  | .comb _ => False | .var _ => False | .num _ => True | .app f a => mk f ∨ mk a
def P : M → Prop
  | .app p q => P p ∧ P q ∧ (mk p → 1 ≤ wt q) | _ => True
theorem wt_mk : ∀ {t}, mk t → 1 ≤ wt t
  | .num _, _ => by simp [wt]
  | .app _ _, h => by rcases h with h | h <;> have := wt_mk h <;> simp only [wt] <;> omega
inductive St : M → M → Prop
  | S (x y z) : St (app (app (app (comb .S) x) y) z) (app (app x z) (app y z))
  | B (x y z) : St (app (app (app (comb .B) x) y) z) (app x (app y z))
  | W (x y) : St (app (app (comb .W) x) y) (app (app x y) y)
  | I (x) : St (app (comb .I) x) x
  | c0 (g) : St (app (num 0) g) (app (app (comb .B) g) (app (comb .I) g))
  | cs (m g) : St (app (num (m+1)) g) (app (app (comb .B) g) (app (num m) g))
  | l {f f'} (a) : St f f' → St (app f a) (app f' a)
  | r (f) {a a'} : St a a' → St (app f a) (app f a')
theorem mk_back {t u} (h : St t u) : mk u → mk t := by
  induction h with
  | l a _ ih => intro h; rcases h with h | h; exact .inl (ih h); exact .inr h
  | r a _ ih => intro h; rcases h with h | h; exact .inl h; exact .inr (ih h)
  | c0 | cs => intro _; exact .inl trivial
  | S x y z => exact fun h => h.elim (fun h => h.elim (fun h => .inl (.inl (.inr h))) .inr) (fun h => h.elim (fun h => .inl (.inr h)) .inr)
  | B x y z => exact fun h => h.elim (fun h => .inl (.inl (.inr h))) (fun h => h.elim (fun h => .inl (.inr h)) .inr)
  | W x y => exact fun h => h.elim (fun h => h.elim (fun h => .inl (.inr h)) .inr) .inr
  | I x => exact .inr
theorem wt_mono {t u} (h : St t u) : P t → wt t ≤ wt u := by
  induction h with
  | l a _ ih => intro h; have := ih h.1; simp only [wt]; omega
  | r a _ ih => intro h; have := ih h.2.1; simp only [wt]; omega
  | c0 g => intro h; have := h.2.2 trivial; simp only [wt]; omega
  | cs m g => intro h; have := h.2.2 trivial; simp only [wt]; omega
  | _ => intro _; simp only [wt]; omega
theorem P_step {t u} (h : St t u) : P t → P u := by
  induction h with
  | l a s ih => exact fun h => ⟨ih h.1, h.2.1, fun k => h.2.2 (mk_back s k)⟩
  | r a s ih => exact fun h => ⟨h.1, ih h.2.1, fun k => Nat.le_trans (h.2.2 k) (wt_mono s h.2.1)⟩
  | c0 g => exact fun h => ⟨⟨trivial, h.2.1, False.elim⟩, ⟨trivial, h.2.1, False.elim⟩,
      fun _ => by have := h.2.2 trivial; simp only [wt]; omega⟩
  | cs m g => exact fun h => ⟨⟨trivial, h.2.1, False.elim⟩, ⟨trivial, h.2.1, h.2.2⟩,
      fun _ => by have := h.2.2 trivial; simp only [wt]; omega⟩
  | I x => exact fun h => h.2.1
  | W a b =>
    rintro ⟨⟨_, ha, _⟩, hb, hab⟩
    exact ⟨⟨ha, hb, fun k => hab (.inr k)⟩, hb, fun k => k.elim (fun k => hab (.inr k)) wt_mk⟩
  | B a b d =>
    rintro ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hd, habd⟩
    exact ⟨ha, ⟨hb, hd, fun k => habd (.inr k)⟩,
      fun k => by have := hab (.inr k); simp only [wt]; omega⟩
  | S a b d =>
    rintro ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hd, habd⟩
    refine ⟨⟨ha, hd, fun k => habd (.inl (.inr k))⟩, ⟨hb, hd, fun k => habd (.inr k)⟩, fun k => ?_⟩
    have : 1 ≤ wt d := k.elim (fun k => habd (.inl (.inr k))) wt_mk
    simp only [wt]; omega
theorem num_normal : ∀ m {u}, ¬ BStep basisSBWI (churchSBI m) u
  | 0, _, h => by cases h
  | m+1, _, h => by
    cases h with
    | appL _ h => cases h with
      | appL _ h => cases h
      | appR _ h => cases h
    | appR _ h => exact num_normal m h
theorem er_comb {t c} (h : er t = .comb c) : t = .comb c := by
  cases t <;> simp [er, churchSBI] at h; exact congrArg _ h
theorem lift : ∀ t {u}, BStep basisSBWI (er t) u → ∃ t', St t t' ∧ er t' = u
  | .comb _, _, h => by simp only [er] at h; cases h
  | .var _, _, h => by simp only [er] at h; cases h
  | .num m, _, h => (num_normal _ h).elim
  | .app p q, u, h => by
    have ihp := @lift p
    have ihq := @lift q
    simp only [er] at h
    generalize hp : er p = p' at h
    cases h with
    | appL _ s => obtain ⟨t', a, b⟩ := ihp (hp ▸ s); exact ⟨_, .l q a, by simp [er, b]⟩
    | appR _ s => obtain ⟨t', a, b⟩ := ihq s; exact ⟨_, .r p a, by simp [er, b, hp]⟩
    | I _ _ => cases er_comb hp; exact ⟨_, .I q, rfl⟩
    | C _ _ _ h => cases h
    | T _ _ h => cases h
    | J _ _ _ _ h => cases h
    | W x _ _ =>
      cases p with
      | app p a => simp only [er] at hp; injection hp with h1 h2; cases er_comb h1
                   exact ⟨_, .W a q, by simp [er, h2]⟩
      | _ => simp [er, churchSBI] at hp
    | B x y _ _ =>
      cases p with
      | app p a =>
        simp only [er] at hp; injection hp with h1 h2
        cases p with
        | app p b => simp only [er] at h1; injection h1 with h3 h4; cases er_comb h3
                     exact ⟨_, .B b a q, by simp [er, h2, h4]⟩
        | _ => simp [er, churchSBI] at h1
      | _ => simp [er, churchSBI] at hp
    | S x y _ _ =>
      cases p with
      | num m =>
        simp only [er, churchSBI] at hp; injection hp with h1 h2; injection h1 with _ h3
        subst h2; subst h3
        cases m with
        | zero => exact ⟨_, .c0 q, rfl⟩
        | succ m => exact ⟨_, .cs m q, rfl⟩
      | app p a =>
        simp only [er] at hp; injection hp with h1 h2
        cases p with
        | app p b => simp only [er] at h1; injection h1 with h3 h4; cases er_comb h3
                     exact ⟨_, .S b a q, by simp [er, h2, h4]⟩
        | _ => simp [er, churchSBI] at h1
      | _ => simp [er] at hp
/-- embed unmarked -/
def em : BTerm → M | .comb c => .comb c | .var n => .var n | .app f a => .app (em f) (em a)
theorem er_em : ∀ t, er (em t) = t
  | .comb _ => rfl | .var _ => rfl | .app f a => by simp [em, er, er_em f, er_em a]
theorem em_nm : ∀ t, ¬ mk (em t)
  | .comb _ => id | .var _ => id | .app f a => fun h => h.elim (em_nm f) (em_nm a)
theorem em_P : ∀ t, P (em t)
  | .comb _ => trivial | .var _ => trivial | .app f a => ⟨em_P f, em_P a, fun h => (em_nm f h).elim⟩
def vs : BTerm → Nat | .comb _ => 0 | .var _ => 1 | .app f a => vs f + vs a
theorem em_wt : ∀ t, wt (em t) = vs t
  | .comb _ => rfl | .var _ => rfl | .app f a => by simp [em, wt, vs, em_wt f, em_wt a]
theorem vs_closed {bs} : ∀ {t}, InBasis bs t → vs t = 0
  | .comb _, _ => rfl | .var _, h => h.elim | .app _ _, ⟨a, b⟩ => by simp [vs, vs_closed a, vs_closed b]
/-- a marked term erasing to a term f^k x has weight k+1 (it has no marks) -/
theorem wt_final : ∀ k t, er t = iterApp k vx vy → wt t = k+1
  | 0, t, h => by cases t <;> simp [er, iterApp, churchSBI] at h; rfl
  | k+1, t, h => by
    cases t with
    | app p q =>
      simp only [er, iterApp] at h; injection h with h1 h2
      cases p <;> simp [er, churchSBI] at h1
      have := wt_final k q h2; simp only [wt]; omega
    | num m => cases k <;> simp [er, iterApp, churchSBI] at h
    | _ => simp [er, iterApp] at h
theorem run {a b} (h : BSteps basisSBWI a b) : ∀ t, er t = a → P t → ∃ t', er t' = b ∧ wt t ≤ wt t' := by
  induction h with
  | refl _ => exact fun t h _ => ⟨t, h, Nat.le_refl _⟩
  | step s _ ih =>
    intro t ht hP; subst ht
    obtain ⟨t', hs, he⟩ := lift t s
    obtain ⟨v, h1, h2⟩ := ih t' he (P_step hs hP)
    exact ⟨v, h1, Nat.le_trans (wt_mono hs hP) h2⟩
/-- The floor for the numeral TERMS (paper's numeral n = churchSBI (n-1)). -/
theorem floor_terms (F : BTerm) (hF : InBasis basisSBWI F) (n k : Nat)
    (h : BSteps basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)) : n + 1 ≤ k := by
  cases n with
  | zero =>
    have := varCount_mono 0 h
    rw [varCount_iterApp_0] at this; simp only [varCount] at this; omega
  | succ m =>
    obtain ⟨t', h1, h2⟩ := run h (.app (.app (.app (em F) (.num m)) (.var 0)) (.var 1))
      (by simp [er, er_em])
      ⟨⟨⟨em_P F, trivial, fun h => (em_nm F h).elim⟩, trivial, fun _ => Nat.le_refl _⟩, trivial, fun _ => Nat.le_refl _⟩
    have h3 := wt_final k t' h1
    simp only [wt, em_wt, vs_closed hF] at h2
    omega

/-- No predecessor on the numeral terms: no `F` over `{S, B, W, I}` sends the numeral `n + 2`
to the numeral `n + 1`, for any `n`. -/
theorem no_pred_terms (F : BTerm) (hF : InBasis basisSBWI F) (n : Nat) :
    ¬ BSteps basisSBWI (F ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy) := by
  intro h
  have := floor_terms F hF (n + 1) (n + 1) h
  omega

/-- No bounded test on the numeral terms: no `F` over `{S, B, W, I}` sends every numeral to
some `f^k x` with `k ≤ b`. -/
theorem no_bounded_test_terms (F : BTerm) (hF : InBasis basisSBWI F) (b : Nat) :
    ¬ ∀ n, ∃ k, k ≤ b ∧ BSteps basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) := by
  intro hall
  rcases hall b with ⟨k, hk, hrun⟩
  have := floor_terms F hF b k hrun
  omega

end ChurchFloor
