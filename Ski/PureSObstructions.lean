import Ski.LazyHolder

open Term HnfS
open S10 (step?_foldl)
open ParityReader (hdS hdK hdK_of_hdS)
open ParityStack (Hd runH)
open SteeredLoop (on)
open LazyHolder (hdI hdI_on hdI_of_hdK Ok split Dead dead_zero dead_step dead_K dead_K_on dead_S dead_in after_R)

/-!
# Pure-S Obstruction Theorems

Formalization of four pure-S obstruction theorems under normal-order `S`-only head reduction (`Hd`):

1. **Theorem 1 (`sat_B_preserved`, `sat_B_no_bare_arg`, `sat_B_no_apply_V`)**:
   No `B`-preserving visitor pass. For `X0` with `Ok X0` and `SatP B P X0` (in particular any `PureS X0`),
   inert `B` (`hdK B = true`), inert `p` (`hdI p = true`, `SatP B P p`), and `l` with `∀ x ∈ l, SatP B P x`:
   if `Hd n (on (X0 ⬝ B ⬝ p) l) s` and `hdI s = true`, then `SatP B P s`.
   Corollaries: no spine argument of `s` equals `B`, and no spine argument of `s` can reduce on a fresh
   inert `V` (`hdI V = true`, `V ≠ p`) to `on (B ⬝ V) tail`.

2. **Theorem A (`tag_first_S`, `tag_first_SS`, `tag_first_unique_a`, `tag_first_unique_b`, `tag_first_unique`)**:
   Uniqueness of `S` and `S ⬝ S` as tag-first selectors. For closed pure-S `M` and inert `a, b, B`
   (`hdK a = true`, `hdK b = true`, `hasI a = false`, `hasI b = false`, incomparable prefixes `a, b`, `hdI B = true`):
   - `Hd n (M ⬝ a ⬝ b ⬝ B) (on (a ⬝ B') l)` with `hasI B' = true` implies `M = S`.
   - `Hd n (M ⬝ a ⬝ b ⬝ B) (on (b ⬝ B'') l)` with `hasI B'' = true` implies `M = S ⬝ S`.

3. **Theorem B (`inert_pair_classification`, `no_distinct_inert_pair`)**:
   Exact classification of inert `S`-pairs. For `G` with `hasI G = false` (built from `S` and origin-0
   inert atoms) and inert `B` (`hdI B = true`): if `Hd (n + 1) (G ⬝ B) (S ⬝ P ⬝ Q)`, then
   `∃ q, Q = q ⬝ P ∧ (P = B ∨ ∃ q', P = q' ⬝ q)` (and `EndB B P ∧ EndB B Q`).
   Corollary: `S ⬝ (F0 ⬝ B) ⬝ (F1 ⬝ B)` is unreachable for any `F0, F1`.

4. **Theorem C (`no_two_ignorer_app`)**:
   No 2-ignorer from `X ⬝ T0`. For `X` built from `S` and inert `F0`, any closed `PureS T0`, and inert `v, B`
   (`hdK F0 = true`, `hdK v = true`, `hasI F0 = false`, `hasI v = false`, incomparable prefixes `F0, v`, `hdI B = true`):
   there is no head run `Hd n (X ⬝ T0 ⬝ v ⬝ B) (on (F0 ⬝ B') l)` with `hasI B' = true`.
-/

namespace PureSObstructions

/-! ## Shared helpers -/

/-- Structural size of a `Term`. -/
def tsize : Term → Nat
  | .S | .K | .I => 1
  | .app f x => tsize f + tsize x + 1

theorem tsize_on : ∀ (l : List Term) (t : Term), tsize t ≤ tsize (on t l)
  | [], _ => Nat.le_refl _
  | x :: l, t => Nat.le_trans (by simp only [tsize]; omega) (tsize_on l (t ⬝ x))

/-- Whether the leaf `I` occurs anywhere in a term. -/
def hasI : Term → Bool
  | .I => true
  | .app f x => hasI f || hasI x
  | _ => false

theorem hasI_of_pure : ∀ {t : Term}, PureS t → hasI t = false
  | _, .S => rfl
  | _, .app hf hx => by
    show (hasI _ || hasI _) = false
    rw [hasI_of_pure hf, hasI_of_pure hx]; rfl

theorem hasI_of_hdI : ∀ {t : Term}, hdI t = true → hasI t = true
  | .I, _ => rfl
  | .app f _, h => by
    show (hasI f || hasI _) = true
    rw [hasI_of_hdI (t := f) h]; rfl

theorem hasI_on : ∀ (l : List Term) (t : Term),
    hasI t = false → (∀ x ∈ l, hasI x = false) → hasI (on t l) = false
  | [], _, ht, _ => ht
  | x :: l, t, ht, hl =>
    hasI_on l (t ⬝ x)
      (by show (hasI t || hasI x) = false; rw [ht, hl x (List.mem_cons_self ..)]; rfl)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem hasI_on_inv : ∀ (l : List Term) (t : Term),
    hasI (on t l) = false → hasI t = false ∧ ∀ x ∈ l, hasI x = false
  | [], _, h => ⟨h, fun _ hx => nomatch hx⟩
  | x :: l, t, h => by
    have ⟨h1, h2⟩ := hasI_on_inv l (t ⬝ x) h
    have htx : (hasI t || hasI x) = false := h1
    rw [Bool.or_eq_false_iff] at htx
    refine ⟨htx.1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact htx.2
    · exact h2 y hy'

theorem hasI_step : ∀ {t t' : Term}, hasI t = false → step? t = some t' → hasI t' = false := by
  intro t
  induction t with
  | S | K | I => intro _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hs
    have h' : (hasI f || hasI x) = false := h
    rw [Bool.or_eq_false_iff] at h'
    simp only [step?] at hs
    split at hs
    · rename_i f' hf'
      cases hs
      show (hasI f' || hasI x) = false
      rw [ihf h'.1 hf', h'.2]; rfl
    · cases f with
      | S | K => simp at hs
      | I => cases h'.1
      | app f1 f2 =>
        cases f1 with
        | S | I => simp at hs
        | K =>
          cases hs
          have h1 : (hasI K || hasI t') = false := h'.1
          rw [Bool.or_eq_false_iff] at h1
          exact h1.2
        | app f11 f12 =>
          cases f11 with
          | S =>
            cases hs
            have hf1 : (hasI (Term.S ⬝ f12) || hasI f2) = false := h'.1
            rw [Bool.or_eq_false_iff] at hf1
            have hf12 : (hasI Term.S || hasI f12) = false := hf1.1
            rw [Bool.or_eq_false_iff] at hf12
            show ((hasI f12 || hasI x) || (hasI f2 || hasI x)) = false
            rw [hf12.2, hf1.2, h'.2]; rfl
          | K | I | app _ _ => simp at hs

theorem on_append (t : Term) (l1 l2 : List Term) : on t (l1 ++ l2) = on (on t l1) l2 := by
  simp only [on, List.foldl_append]

theorem on_snoc (t : Term) (l : List Term) (x : Term) : on t (l ++ [x]) = on t l ⬝ x := by
  simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hdS_on (l : List Term) (t : Term) : hdS (on t l) = hdS t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => exact ih (t ⬝ x)

theorem hdK_on (l : List Term) (t : Term) : hdK (on t l) = hdK t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => exact ih (t ⬝ x)

theorem hdS_of_hdI : ∀ {t : Term}, hdI t = true → hdS t = false
  | .I, _ => rfl
  | .app f _, h => hdS_of_hdI (t := f) h

theorem hdK_of_hdI : ∀ {t : Term}, hdI t = true → hdK t = false
  | .I, _ => rfl
  | .app f _, h => hdK_of_hdI (t := f) h

theorem hdS_of_hdK : ∀ {t : Term}, hdK t = true → hdS t = false
  | .K, _ => rfl
  | .app f _, h => hdS_of_hdK (t := f) h

/-- Left-spine decomposition of `on t l`: injectivity in the argument list. -/
theorem on_cancel_left : ∀ {t : Term} {l1 l2 : List Term}, on t l1 = on t l2 → l1 = l2 := by
  intro t l1 l2 h
  have e := congrArg (AddrStack.spine · []) h
  simp only [AddrStack.spine_on, List.append_nil] at e
  rw [LazyHolder.spine_append t l1, LazyHolder.spine_append t l2] at e
  exact List.append_cancel_left e

/-- Constructive reverse case split on lists (avoids `Classical.choice` from `List.eq_nil_or_concat`). -/
theorem list_nil_or_snoc {α : Type} : ∀ (l : List α), l = [] ∨ ∃ xs x, l = xs ++ [x]
  | [] => .inl rfl
  | a :: l =>
    match list_nil_or_snoc l with
    | .inl rfl => .inr ⟨[], a, rfl⟩
    | .inr ⟨xs, x, h⟩ => .inr ⟨a :: xs, x, by rw [h]; rfl⟩

/-- Last element of `l1 ++ [x] = l2 ++ [y]`. -/
theorem snoc_inj_last {α : Type} {l1 l2 : List α} {x y : α} (h : l1 ++ [x] = l2 ++ [y]) : x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at hr
  exact hr.1

/-- If `on a l1 = on b l2`, then one of `a, b` is a left-spine prefix of the other. -/
theorem on_eq_prefix_aux : ∀ (n : Nat) {a b : Term} {l1 l2 : List Term},
    l1.length = n → on a l1 = on b l2 → (∃ r, on a r = b) ∨ (∃ r, on b r = a) := by
  intro n
  induction n with
  | zero =>
    intro a b l1 l2 hlen h
    cases l1 with
    | nil => exact .inr ⟨l2, h.symm⟩
    | cons _ _ => cases hlen
  | succ n ih =>
    intro a b l1 l2 hlen h
    rcases list_nil_or_snoc l1 with rfl | ⟨xs, x, rfl⟩
    · cases hlen
    · rcases list_nil_or_snoc l2 with rfl | ⟨ys, y, rfl⟩
      · exact .inl ⟨xs ++ [x], h⟩
      · rw [on_snoc, on_snoc] at h
        rw [List.length_append] at hlen
        exact ih (Nat.succ.inj hlen) (Term.app.inj h).1

theorem on_eq_prefix {a b : Term} {l1 l2 : List Term}
    (h : on a l1 = on b l2) : (∃ r, on a r = b) ∨ (∃ r, on b r = a) :=
  on_eq_prefix_aux l1.length rfl h

/-- Incomparable prefixes cannot share a common extension `on a l1 = on b l2`. -/
theorem on_ne_of_incomp {a b : Term} (hab : ∀ r, on a r ≠ b) (hba : ∀ r, on b r ≠ a)
    {l1 l2 : List Term} : on a l1 ≠ on b l2 := by
  intro h
  rcases on_eq_prefix h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact hab r hr
  · exact hba r hr

/-- Every `S`-headed term is `on S l` for its spine list `l`. -/
theorem eq_on_S_of_hdS : ∀ {t : Term}, hdS t = true → ∃ l, t = on S l
  | .S, _ => ⟨[], rfl⟩
  | .app f x, h => by
    obtain ⟨l, hl⟩ := eq_on_S_of_hdS (t := f) h
    exact ⟨l ++ [x], by rw [on_snoc, hl]⟩

/-- Every `PureS` term is `on S l` with all arguments `PureS`. -/
theorem pure_decomp : ∀ {t : Term}, PureS t → ∃ l, t = on S l ∧ ∀ x ∈ l, PureS x
  | _, .S => ⟨[], rfl, fun _ h => nomatch h⟩
  | _, .app hf hx => by
    obtain ⟨l, hl, hpl⟩ := pure_decomp hf
    refine ⟨l ++ [_], by rw [on_snoc, hl], fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h1
    · exact hpl y h1
    · rw [List.mem_singleton.mp h1]; exact hx

/-- `step?` on `on S (x :: y :: z :: r)`. -/
theorem step?_on_S (x y z : Term) (r : List Term) :
    step? (on S (x :: y :: z :: r)) = some (on (x ⬝ z ⬝ (y ⬝ z)) r) :=
  step?_foldl (h := S ⬝ x ⬝ y ⬝ z) (h' := x ⬝ z ⬝ (y ⬝ z)) rfl r

/-- Inversion of `Hd 0`. -/
theorem hd_zero_inv {a b : Term} (h : Hd 0 a b) : a = b := by
  cases h; rfl

/-- Inversion of `Hd (n + 1)`. -/
theorem hd_succ_inv {n : Nat} {a b : Term} (h : Hd (n + 1) a b) :
    ∃ a1, step? a = some a1 ∧ hdS a = true ∧ Hd n a1 b := by
  cases h with
  | step hs hS h1 => exact ⟨_, hs, hS, h1⟩

/-- Inversion of a single `S`-headed `step?`: `t = on S (x :: y :: z :: r)` and `t' = on (x ⬝ z ⬝ (y ⬝ z)) r`. -/
theorem step?_S_inv {t t' : Term} (hs : hdS t = true) (h : step? t = some t') :
    ∃ x y z r, t = on S (x :: y :: z :: r) ∧ t' = on (x ⬝ z ⬝ (y ⬝ z)) r := by
  obtain ⟨l, rfl⟩ := eq_on_S_of_hdS hs
  match l with
  | [] => cases h
  | [_] => cases h
  | [_, _] => cases h
  | x :: y :: z :: r =>
    rw [step?_on_S] at h
    cases h
    exact ⟨x, y, z, r, rfl, rfl⟩

/-- `Hd` on a term with `hdS t = false` must take 0 steps. -/
theorem hd_inert {n : Nat} {t s : Term} (ht : hdS t = false) (h : Hd n t s) : n = 0 ∧ s = t := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ hs _ => rw [ht] at hs; cases hs

/-- Last step extraction for `Hd (n + 1)`. -/
theorem hd_snoc_inv : ∀ {n : Nat} {a c : Term}, Hd (n + 1) a c →
    ∃ b, Hd n a b ∧ hdS b = true ∧ step? b = some c
  | 0, a, c, h => by
    cases h with
    | step hs hS h0 =>
      cases h0 with
      | refl => exact ⟨a, .refl a, hS, hs⟩
  | n + 1, a, c, h => by
    cases h with
    | step hs hS h1 =>
      obtain ⟨b, hb, hbS, hst⟩ := hd_snoc_inv h1
      exact ⟨b, .step hs hS hb, hbS, hst⟩

/-- Prefix of a head run: splitting `Hd n (on a l) s` at the first point where `a` reaches a Whnf (or `n` ends). -/
theorem hd_split_head : ∀ (n : Nat) {a s : Term} (l : List Term),
    Hd n (on a l) s →
    (∃ a', Hd n a a' ∧ s = on a' l) ∨
    (∃ k m a', k + m = n ∧ Hd k a a' ∧ step? a' = none ∧ Hd m (on a' l) s)
  | 0, a, s, l, h => by
    cases h
    exact .inl ⟨a, .refl a, rfl⟩
  | n + 1, a, s, l, h => by
    cases hst : step? a with
    | none => exact .inr ⟨0, n + 1, a, Nat.zero_add _, .refl a, hst, h⟩
    | some a1 =>
      cases h with
      | step hs hS h1 =>
        have hSa : hdS a = true := by rw [← hdS_on l a]; exact hS
        have hstep_on : step? (on a l) = some (on a1 l) := step?_foldl hst l
        rw [hstep_on] at hs
        cases hs
        rcases hd_split_head n l h1 with ⟨a', ha', rfl⟩ | ⟨k, m, a', hkm, ha', hnf, hm⟩
        · exact .inl ⟨a', .step hst hSa ha', rfl⟩
        · exact .inr ⟨k + 1, m, a', by omega, .step hst hSa ha', hnf, hm⟩

/-! ## Theorem 1: No `B`-preserving visitor pass (`sat_B_preserved`) -/

/-- `SatP B P t`: `t` is built from `S`, `I`, and applications `B ⬝ u` with `P u`
(so no bare `B` or prefix of `B` appears outside a `B ⬝ u` application). -/
inductive SatP (B : Term) (P : Term → Prop) : Term → Prop
  | cS : SatP B P Term.S
  | cI : SatP B P Term.I
  | appB {u : Term} : P u → SatP B P (B ⬝ u)
  | app {f x : Term} : SatP B P f → SatP B P x → SatP B P (f ⬝ x)

/-- `Sat B t`: every occurrence of `B` is applied to an argument (no bare `B`). -/
abbrev Sat (B : Term) : Term → Prop := SatP B (fun _ => True)

theorem SatP.pure {B : Term} {P : Term → Prop} {t : Term} (h : PureS t) : SatP B P t := by
  induction h with
  | S => exact .cS
  | app _ _ ihf ihx => exact .app ihf ihx

theorem SatP.on_list {B : Term} {P : Term → Prop} : ∀ (l : List Term) {t : Term},
    SatP B P t → (∀ x ∈ l, SatP B P x) → SatP B P (on t l)
  | [], _, ht, _ => ht
  | x :: l, _, ht, hl =>
    SatP.on_list l (.app ht (hl x (List.mem_cons_self ..))) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- No term satisfying `SatP B P` is a left-spine prefix of `B` (in particular, `t ≠ B`). -/
theorem SatP.not_prefix {B : Term} {P : Term → Prop} (hB : hdK B = true) :
    ∀ {t : Term}, SatP B P t → ∀ r, on t r ≠ B := by
  intro t ht
  induction ht with
  | cS => intro r h; have := congrArg hdK h; rw [hdK_on] at this; simp [hdK, hB] at this
  | cI => intro r h; have := congrArg hdK h; rw [hdK_on] at this; simp [hdK, hB] at this
  | @appB u _ =>
    intro r h
    have hsz := tsize_on r (B ⬝ u)
    rw [h] at hsz
    simp only [tsize] at hsz
    omega
  | @app f x _ _ ihf _ =>
    intro r h
    exact ihf (x :: r) h

theorem SatP.ne_B {B : Term} {P : Term → Prop} (hB : hdK B = true) {t : Term} (ht : SatP B P t) : t ≠ B :=
  ht.not_prefix hB []

/-- Inversion of `SatP B P (f ⬝ x)` when `f ≠ B`. -/
theorem SatP.app_inv_ne {B : Term} {P : Term → Prop} {f x : Term}
    (h : SatP B P (f ⬝ x)) (hne : f ≠ B) : SatP B P f ∧ SatP B P x := by
  cases h with
  | appB _ => exact absurd rfl hne
  | app hf hx => exact ⟨hf, hx⟩

/-- `SatP B P` is preserved by every `S`-headed step. -/
theorem SatP.step {B : Term} {P : Term → Prop} (hB : hdK B = true) :
    ∀ {t t' : Term}, SatP B P t → hdS t = true → step? t = some t' → SatP B P t' := by
  intro t
  induction t with
  | S | K | I => intro _ _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hS hs
    have hfS : hdS f = true := hS
    have hne : f ≠ B := fun e => by subst e; rw [hdS_of_hdK hB] at hfS; cases hfS
    obtain ⟨hf, hx⟩ := h.app_inv_ne hne
    simp only [step?] at hs
    split at hs
    · rename_i f' hf'
      cases hs
      exact .app (ihf hf hfS hf') hx
    · cases f with
      | S => simp at hs
      | K => cases hfS
      | I => cases hfS
      | app f1 f2 =>
        cases f1 with
        | S => simp at hs
        | K => cases hfS
        | I => cases hfS
        | app f11 f12 =>
          cases f11 with
          | S =>
            cases hs
            have hne1 : Term.S ⬝ f12 ≠ B := fun e => by
              have := congrArg hdK e; rw [hB] at this; cases this
            have hne2 : Term.S ≠ B := fun e => by
              have := congrArg hdK e; rw [hB] at this; cases this
            obtain ⟨hf1, hf2⟩ := hf.app_inv_ne hne1
            obtain ⟨_, hf12⟩ := hf1.app_inv_ne hne2
            exact .app (.app hf12 hx) (.app hf2 hx)
          | K | I | app _ _ => simp at hs

/-- `SatP B P` is preserved along any `Hd` run. -/
theorem SatP.hd {B : Term} {P : Term → Prop} (hB : hdK B = true) :
    ∀ {n : Nat} {t s : Term}, SatP B P t → Hd n t s → SatP B P s
  | _, _, _, ht, .refl _ => ht
  | _, _, _, ht, .step hs hS h1 => SatP.hd hB (ht.step hB hS hs) h1

/-- **Theorem 1 (`sat_B_preserved_P`)**: Any `Hd` run from `on (X0 ⬝ B ⬝ p) l` that brings
an `I`-headed term to the head preserves `SatP B P`. -/
theorem sat_B_preserved_P {B p : Term} {P : Term → Prop}
    (hB : hdK B = true) (hp_P : P p) (hp_sat : SatP B P p)
    (hOk_P : ∀ b : Term, Ok b → P (b ⬝ B)) :
    ∀ (n : Nat) {X0 s : Term} {l : List Term},
      Ok X0 → SatP B P X0 → (∀ x ∈ l, SatP B P x) →
      Hd n (on (X0 ⬝ B ⬝ p) l) s → hdI s = true → SatP B P s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X0 s l hOk hSatX hl hrun hIs
    cases n with
    | zero =>
      cases hrun
      rw [hdI_on] at hIs
      have : hdI (X0 ⬝ B ⬝ p) = hdI X0 := rfl
      rw [this, hOk.hdI] at hIs
      cases hIs
    | succ n =>
      rcases split hOk with rfl | ⟨q, rfl, hq⟩ | ⟨a, b, rfl, ha, hb⟩ | hK | ⟨X0', hst, hOk', _⟩
      · -- X0 = S
        cases l with
        | nil =>
          cases hrun with
          | step hs _ _ => simp [on, step?] at hs
        | cons z l' =>
          cases hrun with
          | step hs _ h1 =>
            have hst : step? (on (S ⬝ B ⬝ p) (z :: l')) = some (on (B ⬝ z ⬝ (p ⬝ z)) l') :=
              step?_foldl (h := S ⬝ B ⬝ p ⬝ z) (h' := B ⬝ z ⬝ (p ⬝ z)) rfl l'
            rw [hst] at hs; cases hs
            have hd := dead_K_on (n := n) (a := B) hB (z :: (p ⬝ z) :: l') s h1
            rw [hd] at hIs; cases hIs
      · -- X0 = S ⬝ q
        have hSatq : SatP B P q := (hSatX.app_inv_ne (fun e => by rw [← e] at hB; cases hB)).2
        cases hrun with
        | step hs _ h1 =>
          have hst : step? (on (S ⬝ q ⬝ B ⬝ p) l) = some (on (q ⬝ p ⬝ (B ⬝ p)) l) :=
            step?_foldl (h := S ⬝ q ⬝ B ⬝ p) (h' := q ⬝ p ⬝ (B ⬝ p)) rfl l
          rw [hst] at hs; cases hs
          have hSat1 : SatP B P (on (q ⬝ p ⬝ (B ⬝ p)) l) :=
            SatP.on_list l (.app (.app hSatq hp_sat) (.appB hp_P)) hl
          exact hSat1.hd hB h1
      · -- X0 = S ⬝ a ⬝ b
        have hne1 : S ⬝ a ≠ B := fun e => by rw [← e] at hB; cases hB
        have hSatb : SatP B P b := (hSatX.app_inv_ne hne1).2
        cases hrun with
        | step hs _ h1 =>
          have hst : step? (on (S ⬝ a ⬝ b ⬝ B ⬝ p) l) = some (on a (B :: (b ⬝ B) :: p :: l)) :=
            step?_foldl (h := S ⬝ a ⬝ b ⬝ B) (h' := a ⬝ B ⬝ (b ⬝ B)) rfl (p :: l)
          rw [hst] at hs; cases hs
          by_cases haSS : a = S ⬝ S
          · subst haSS
            cases n with
            | zero =>
              cases h1
              rw [hdI_on] at hIs; cases hIs
            | succ n' =>
              cases h1 with
              | step hs2 _ h2 =>
                have hst2 : step? (on (S ⬝ S) (B :: (b ⬝ B) :: p :: l)) =
                    some (on (S ⬝ (b ⬝ B) ⬝ (B ⬝ (b ⬝ B))) (p :: l)) :=
                  step?_foldl (h := S ⬝ S ⬝ B ⬝ (b ⬝ B)) (h' := S ⬝ (b ⬝ B) ⬝ (B ⬝ (b ⬝ B))) rfl (p :: l)
                rw [hst2] at hs2; cases hs2
                cases n' with
                | zero =>
                  cases h2
                  rw [hdI_on] at hIs; cases hIs
                | succ n'' =>
                  cases h2 with
                  | step hs3 _ h3 =>
                    have hst3 : step? (on (S ⬝ (b ⬝ B) ⬝ (B ⬝ (b ⬝ B))) (p :: l)) =
                        some (on (b ⬝ B ⬝ p) ((B ⬝ (b ⬝ B) ⬝ p) :: l)) :=
                      step?_foldl (h := S ⬝ (b ⬝ B) ⬝ (B ⬝ (b ⬝ B)) ⬝ p)
                        (h' := (b ⬝ B) ⬝ p ⬝ (B ⬝ (b ⬝ B) ⬝ p)) rfl l
                    rw [hst3] at hs3; cases hs3
                    refine ih n'' (by omega) hb hSatb ?_ h3 hIs
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact .app (.appB (hOk_P b hb)) hp_sat
                    · exact hl x hx'
          · have hd := after_R hB n ha hb haSS p l s h1
            rw [hd] at hIs; cases hIs
      · -- hdK X0 = true
        have hd := dead_K_on (n := n + 1) (a := X0) hK (B :: p :: l) s hrun
        rw [hd] at hIs; cases hIs
      · -- step? X0 = some X0'
        cases hrun with
        | step hs hS h1 =>
          have hSX0 : hdS X0 = true := by
            have := hS
            rw [hdS_on] at this
            exact this
          have hst_on : step? (on (X0 ⬝ B ⬝ p) l) = some (on (X0' ⬝ B ⬝ p) l) :=
            step?_foldl hst (B :: p :: l)
          rw [hst_on] at hs; cases hs
          exact ih n (by omega) hOk' (hSatX.step hB hSX0 hst) hl h1 hIs

/-- **Theorem 1 (`sat_B_preserved`)**: Specialization to `Sat B` (`P := fun _ => True`). -/
theorem sat_B_preserved {B p X0 s : Term} {l : List Term} {n : Nat}
    (hB : hdK B = true) (hOk : Ok X0) (hSatX : Sat B X0) (hp_sat : Sat B p)
    (hl : ∀ x ∈ l, Sat B x) (hrun : Hd n (on (X0 ⬝ B ⬝ p) l) s) (hIs : hdI s = true) :
    Sat B s :=
  sat_B_preserved_P hB trivial hp_sat (fun _ _ => trivial) n hOk hSatX hl hrun hIs

/-- Every spine argument of an `I`-headed `SatP B P` term satisfies `SatP B P`. -/
theorem SatP.spine_args {B : Term} {P : Term → Prop} (hB : hdK B = true) :
    ∀ {t : Term}, SatP B P t → hdI t = true → ∀ x ∈ AddrStack.spine t [], SatP B P x := by
  intro t
  induction t with
  | S | K | I => intro _ _ x hx; cases hx
  | app f a ihf _ =>
    intro ht hI x hx
    have hne : f ≠ B := fun e => by
      subst e; have := hdI_of_hdK hB; change hdI f = true at hI; rw [this] at hI; cases hI
    obtain ⟨hf, ha⟩ := ht.app_inv_ne hne
    have hx' : x ∈ AddrStack.spine f [] ++ [a] := by
      have := LazyHolder.spine_append f [a]
      simpa only [AddrStack.spine] using this ▸ hx
    rcases List.mem_append.mp hx' with h1 | h1
    · exact ihf hf hI x h1
    · rw [List.mem_singleton.mp h1]; exact ha

/-- Corollary 1a: No spine argument of `s` equals `B`. -/
theorem sat_B_no_bare_arg {B p X0 s : Term} {l : List Term} {n : Nat}
    (hB : hdK B = true) (hX0 : PureS X0) (hp_sat : Sat B p)
    (hl : ∀ x ∈ l, Sat B x) (hrun : Hd n (on (X0 ⬝ B ⬝ p) l) s) (hIs : hdI s = true) :
    ∀ x ∈ AddrStack.spine s [], x ≠ B := by
  have hs := sat_B_preserved hB (.pure hX0) (.pure hX0) hp_sat hl hrun hIs
  intro x hx
  exact (hs.spine_args hB hIs x hx).ne_B hB

/-- `SatP B (· ≠ V)` rules out `on (B ⬝ V) tail` for every `tail`. -/
theorem SatP.not_on_BV_aux {B V : Term} (hB : hdK B = true) :
    ∀ (k : Nat) (tail : List Term), tail.length = k → ¬ SatP B (· ≠ V) (on (B ⬝ V) tail) := by
  intro k
  induction k with
  | zero =>
    intro tail hlen h
    cases tail with
    | nil =>
      cases h with
      | appB hne => exact hne rfl
      | app hf _ => exact hf.ne_B hB rfl
    | cons _ _ => cases hlen
  | succ k ih =>
    intro tail hlen h
    rcases list_nil_or_snoc tail with rfl | ⟨xs, x, rfl⟩
    · cases hlen
    · rw [on_snoc] at h
      have hne : on (B ⬝ V) xs ≠ B := by
        intro e
        have hsz := tsize_on xs (B ⬝ V)
        rw [e] at hsz; simp only [tsize] at hsz; omega
      rw [List.length_append] at hlen
      exact ih xs (Nat.succ.inj hlen) (h.app_inv_ne hne).1

theorem SatP.not_on_BV {B V : Term} (hB : hdK B = true) (tail : List Term) :
    ¬ SatP B (· ≠ V) (on (B ⬝ V) tail) :=
  SatP.not_on_BV_aux hB tail.length tail rfl

/-- Corollary 1b: No spine argument `x` of `s` can reduce on a fresh inert `V`
(`hdI V = true`, `V ≠ p`, `SatP B (· ≠ V) V`) to `on (B ⬝ V) tail`. -/
theorem sat_B_no_apply_V {B p V X0 s : Term} {l : List Term} {n : Nat}
    (hB : hdK B = true) (hV : hdI V = true) (hVp : p ≠ V)
    (hX0 : PureS X0) (hp_sat : SatP B (· ≠ V) p) (hV_sat : SatP B (· ≠ V) V)
    (hl : ∀ x ∈ l, SatP B (· ≠ V) x)
    (hrun : Hd n (on (X0 ⬝ B ⬝ p) l) s) (hIs : hdI s = true) :
    ∀ x ∈ AddrStack.spine s [], ∀ m tail, ¬ Hd m (x ⬝ V) (on (B ⬝ V) tail) := by
  have hOk_ne : ∀ b : Term, Ok b → b ⬝ B ≠ V := fun b hb e => by
    have : hdI (b ⬝ B) = false := hb.hdI
    rw [e, hV] at this; cases this
  have hs := sat_B_preserved_P (P := (· ≠ V)) hB hVp hp_sat hOk_ne n (.pure hX0) (.pure hX0) hl hrun hIs
  intro x hx m tail hred
  have hxSat : SatP B (· ≠ V) x := hs.spine_args hB hIs x hx
  have hres : SatP B (· ≠ V) (on (B ⬝ V) tail) := (SatP.app hxSat hV_sat).hd hB hred
  exact SatP.not_on_BV hB tail hres

/-! ## Theorem A: Uniqueness of `S` and `S ⬝ S` (`tag_first_unique`) -/

/-- Positive 1-step rule for `S`. -/
theorem tag_first_S (a b B : Term) : Hd 1 (S ⬝ a ⬝ b ⬝ B) (on (a ⬝ B) [b ⬝ B]) :=
  .of_runH rfl

/-- Positive 2-step rule for `S ⬝ S`. -/
theorem tag_first_SS (a b B : Term) : Hd 2 (S ⬝ S ⬝ a ⬝ b ⬝ B) (on (b ⬝ B) [a ⬝ b ⬝ B]) :=
  .of_runH rfl

/-- Right-nested `S`-chains: `S`, `S ⬝ S`, `S ⬝ (S ⬝ S)`, ... -/
def chainT : Term → Bool
  | .S => true
  | .app .S c => chainT c
  | _ => false

theorem chainT_not_app {q x : Term} (hx : chainT x = false) : chainT (q ⬝ x) = false := by
  cases q with
  | S => exact hx
  | K | I | app _ _ => rfl

theorem chainT_of_hdK : ∀ {t : Term}, hdK t = true → chainT t = false
  | .K, _ => rfl
  | .app .S _, h => by simp [hdK] at h
  | .app .K _, _ | .app .I _, _ | .app (.app _ _) _, _ => rfl

/-- Terms built from `S`, `a`, `b`. -/
inductive Ok2 (a b : Term) : Term → Prop
  | cS : Ok2 a b Term.S
  | a : Ok2 a b a
  | b : Ok2 a b b
  | app {f x : Term} : Ok2 a b f → Ok2 a b x → Ok2 a b (f ⬝ x)

theorem Ok2.pure {a b t : Term} (h : PureS t) : Ok2 a b t := by
  induction h with
  | S => exact .cS
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem Ok2.hasI_false {a b t : Term} (ha : hasI a = false) (hb : hasI b = false) (h : Ok2 a b t) :
    hasI t = false := by
  induction h with
  | cS => rfl
  | a => exact ha
  | b => exact hb
  | app _ _ ih1 ih2 =>
    show (hasI _ || hasI _) = false
    rw [ih1, ih2]; rfl

theorem Ok2.decomp {a b t : Term} (h : Ok2 a b t) :
    ∃ h0 l, (h0 = Term.S ∨ h0 = a ∨ h0 = b) ∧ t = on h0 l ∧ ∀ y ∈ l, Ok2 a b y := by
  induction h with
  | cS => exact ⟨Term.S, [], .inl rfl, rfl, fun _ h => nomatch h⟩
  | a => exact ⟨a, [], .inr (.inl rfl), rfl, fun _ h => nomatch h⟩
  | b => exact ⟨b, [], .inr (.inr rfl), rfl, fun _ h => nomatch h⟩
  | app _ hx ihf _ =>
    obtain ⟨h0, l, hh0, rfl, hl⟩ := ihf
    refine ⟨h0, l ++ [_], hh0, by rw [on_snoc], fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h1
    · exact hl y h1
    · rw [List.mem_singleton.mp h1]; exact hx

/-- Front-list condition (cf. `FifthArg.Front`). -/
def FrontT (F : List Term) : Prop :=
  (∃ p q, F = [p, q] ∧ chainT p = false) ∨
  (∃ pre L, F = pre ++ [L] ∧ 2 ≤ pre.length ∧ chainT L = false)

/-- `FifthArg`-style invariant on `Term` for `M ⬝ a ⬝ b ⬝ B` with `chainT M = false`. -/
def NonChainInv (a b B t : Term) : Prop :=
  ∃ h F N, (h = S ∨ h = a ∨ h = b) ∧ t = on h (F ++ [N, B]) ∧
    (∀ y ∈ F, Ok2 a b y) ∧ Ok2 a b N ∧ chainT N = false ∧ (h = S → FrontT F)

theorem frontT_of_S {p N : Term} {ps : List Term} (hp : p = on S ps) (hch : chainT p = false)
    (hN : chainT N = false) : FrontT (ps ++ [N]) := by
  match ps with
  | [] => rw [hp] at hch; cases hch
  | [u] =>
    refine .inl ⟨u, N, rfl, ?_⟩
    rw [hp] at hch; exact hch
  | u :: v :: ws =>
    exact .inr ⟨u :: v :: ws, N, rfl, by simp, hN⟩

theorem NonChainInv.step {a b B t t' : Term} (haK : hdK a = true) (hbK : hdK b = true)
    (hS : hdS t = true) (hst : step? t = some t') (hi : NonChainInv a b B t) :
    NonChainInv a b B t' := by
  obtain ⟨h, F, N, hh, rfl, hF, hN, hchN, hfr⟩ := hi
  have hhS : h = S := by
    rcases hh with rfl | rfl | rfl
    · rfl
    · rw [hdS_on, hdS_of_hdK haK] at hS; cases hS
    · rw [hdS_on, hdS_of_hdK hbK] at hS; cases hS
  subst hhS
  rcases hfr rfl with ⟨p, q, rfl, hchp⟩ | ⟨pre, L, rfl, hlen, hchL⟩
  · -- F = [p, q]
    have hst' : step? (on S ([p, q] ++ [N, B])) = some (on (p ⬝ N ⬝ (q ⬝ N)) [B]) :=
      step?_on_S p q N [B]
    rw [hst'] at hst; cases hst
    have hpOk : Ok2 a b p := hF p (List.mem_cons_self ..)
    have hqOk : Ok2 a b q := hF q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨hp, ps, hhp, hp_eq, hps⟩ := hpOk.decomp
    refine ⟨hp, ps ++ [N], q ⬝ N, hhp, ?_, ?_, .app hqOk hN, chainT_not_app hchN, ?_⟩
    · rw [hp_eq]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · intro y hy
      rcases List.mem_append.mp hy with h1 | h1
      · exact hps y h1
      · rw [List.mem_singleton.mp h1]; exact hN
    · intro e; subst e; exact frontT_of_S hp_eq hchp hchN
  · -- F = pre ++ [L], pre.length ≥ 2
    match pre, hlen with
    | p :: q :: [], _ =>
      have hst' : step? (on S ([p, q, L, N, B])) = some (on (p ⬝ L ⬝ (q ⬝ L)) [N, B]) :=
        step?_on_S p q L [N, B]
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      have hpOk : Ok2 a b p := hF p (by simp)
      have hqOk : Ok2 a b q := hF q (by simp)
      have hLOk : Ok2 a b L := hF L (by simp)
      obtain ⟨hp, ps, hhp, hp_eq, hps⟩ := hpOk.decomp
      refine ⟨hp, ps ++ [L, q ⬝ L], N, hhp, ?_, ?_, hN, hchN, ?_⟩
      · rw [hp_eq]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro y hy
        rcases List.mem_append.mp hy with h1 | h1
        · exact hps y h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact hLOk
          · exact .app hqOk hLOk
      · intro _
        match ps with
        | [] => exact .inl ⟨L, q ⬝ L, rfl, hchL⟩
        | u :: ps' =>
          refine .inr ⟨(u :: ps') ++ [L], q ⬝ L, by simp [List.append_assoc], ?_, chainT_not_app hchL⟩
          simp
    | p :: q :: r :: rest, _ =>
      have hst' : step? (on S (p :: q :: r :: (rest ++ [L, N, B]))) =
          some (on (p ⬝ r ⬝ (q ⬝ r)) (rest ++ [L, N, B])) :=
        step?_on_S p q r (rest ++ [L, N, B])
      simp only [List.cons_append, List.nil_append, List.append_assoc] at hst
      rw [hst'] at hst; cases hst
      have hpOk : Ok2 a b p := hF p (by simp)
      have hqOk : Ok2 a b q := hF q (by simp)
      have hrOk : Ok2 a b r := hF r (by simp)
      have hrestOk : ∀ y ∈ rest, Ok2 a b y := fun y hy => hF y (by simp [hy])
      have hLOk : Ok2 a b L := hF L (by simp)
      obtain ⟨hp, ps, hhp, hp_eq, hps⟩ := hpOk.decomp
      refine ⟨hp, (ps ++ [r, q ⬝ r] ++ rest) ++ [L], N, hhp, ?_, ?_, hN, hchN, ?_⟩
      · rw [hp_eq]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro y hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with ((h1 | rfl | rfl) | h1) | rfl
        · exact hps y h1
        · exact hrOk
        · exact .app hqOk hrOk
        · exact hrestOk y h1
        · exact hLOk
      · intro _
        refine .inr ⟨ps ++ [r, q ⬝ r] ++ rest, L, rfl, ?_, hchL⟩
        simp; omega

theorem NonChainInv.hd {a b B : Term} (haK : hdK a = true) (hbK : hdK b = true) :
    ∀ {n : Nat} {t s : Term}, NonChainInv a b B t → Hd n t s → NonChainInv a b B s
  | _, _, _, hi, .refl _ => hi
  | _, _, _, hi, .step hs hS h1 => NonChainInv.hd haK hbK (hi.step haK hbK hS hs) h1

/-- Non-chain `M` never puts a `B`-containing term as the first argument of `a` (or `b`). -/
theorem non_chain_no_first {M a b B B' : Term} {l : List Term} {n : Nat}
    (hM : PureS M) (hch : chainT M = false)
    (haK : hdK a = true) (hbK : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false)
    (hab : ∀ r, on a r ≠ b) (hba : ∀ r, on b r ≠ a)
    (hrun : Hd n (M ⬝ a ⬝ b ⬝ B) (on (a ⬝ B') l)) :
    hasI B' = false := by
  obtain ⟨ms, hMeq, hms⟩ := pure_decomp hM
  have hstart : NonChainInv a b B (M ⬝ a ⬝ b ⬝ B) := by
    refine ⟨S, ms ++ [a], b, .inl rfl, ?_, ?_, .b, chainT_of_hdK hbK, ?_⟩
    · rw [hMeq]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · intro y hy
      rcases List.mem_append.mp hy with h1 | h1
      · exact .pure (hms y h1)
      · rw [List.mem_singleton.mp h1]; exact .a
    · intro _; exact frontT_of_S hMeq hch (chainT_of_hdK haK)
  obtain ⟨h, F, N, hh, heq, hF, hN, _, _⟩ := hstart.hd haK hbK hrun
  rcases hh with hhS | hha | hhb
  · rw [hhS] at heq
    have := congrArg hdS heq
    rw [hdS_on, hdS_on] at this
    have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
    rw [h2] at this; cases this
  · rw [hha] at heq
    have hlist := on_cancel_left (t := a) (l1 := B' :: l) (l2 := F ++ [N, B]) heq
    cases F with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hlist
      rw [hlist.1]
      exact hN.hasI_false haI hbI
    | cons y F' =>
      simp only [List.cons_append, List.cons.injEq] at hlist
      rw [hlist.1]
      exact (hF y (List.mem_cons_self ..)).hasI_false haI hbI
  · rw [hhb] at heq
    exact absurd heq (on_ne_of_incomp (l1 := B' :: l) (l2 := F ++ [N, B]) hab hba)

/-- A chain `c` applied to two non-`S` compound terms `x, y` (each starting with `a ⬝ x0` or `b ⬝ y0`
with `hasI = false`) never produces `on (a ⬝ B') l` or `on (b ⬝ B') l` with `hasI B' = true`. -/
theorem chain_step_tail : ∀ {c : Term}, chainT c = true →
    ∀ {x y a b B B' : Term} {l : List Term} {n : Nat},
      hdK a = true → hdK b = true →
      (∃ u, (x = on a u ∨ x = on b u) ∧ ∃ x0 xs, u = x0 :: xs ∧ hasI x0 = false) →
      (∃ u, (y = on a u ∨ y = on b u) ∧ ∃ y0 ys, u = y0 :: ys ∧ hasI y0 = false) →
      (∀ r, on a r ≠ b) → (∀ r, on b r ≠ a) →
      Hd n (c ⬝ x ⬝ y ⬝ B) (on (a ⬝ B') l) → hasI B' = false
  | .S, _, x, y, a, b, B, B', l, n, haK, hbK, hx, _, hab, hba, hrun => by
    rcases hx with ⟨ux, hxab, x0, xs, rfl, hx0⟩
    cases n with
    | zero =>
      have heq := hd_zero_inv hrun
      have h1 := congrArg hdS heq
      rw [hdS_on] at h1
      have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
      rw [h2] at h1; cases h1
    | succ n =>
      cases hrun with
      | step hs _ h1 =>
        simp only [step?] at hs; cases hs
        have hxK : hdK x = true := by
          rcases hxab with rfl | rfl
          · rw [hdK_on]; exact haK
          · rw [hdK_on]; exact hbK
        obtain ⟨_, heq⟩ := hd_inert (hdS_of_hdK (t := x ⬝ B ⬝ (y ⬝ B)) hxK) h1
        rcases hxab with rfl | rfl
        · have heq' : on a (B' :: l) = on a ((x0 :: xs) ++ [B, y ⬝ B]) := by
            simpa only [on, List.foldl_append, List.foldl_cons, List.foldl_nil] using heq
          have hlist := on_cancel_left heq'
          simp only [List.cons_append, List.cons.injEq] at hlist
          rw [hlist.1]; exact hx0
        · have heq' : on a (B' :: l) = on b ((x0 :: xs) ++ [B, y ⬝ B]) := by
            simpa only [on, List.foldl_append, List.foldl_cons, List.foldl_nil] using heq
          exact absurd heq' (on_ne_of_incomp hab hba)
  | .app .S c', hc', x, y, a, b, B, B', l, n, haK, hbK, hx, hy, hab, hba, hrun => by
    cases n with
    | zero =>
      have heq := hd_zero_inv hrun
      have h1 := congrArg hdS heq
      rw [hdS_on] at h1
      have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
      rw [h2] at h1; cases h1
    | succ n =>
      cases hrun with
      | step hs _ h1 =>
        have hst : step? (S ⬝ c' ⬝ x ⬝ y ⬝ B) = some (c' ⬝ y ⬝ (x ⬝ y) ⬝ B) :=
          step?_on_S c' x y [B]
        rw [hst] at hs; cases hs
        obtain ⟨ux, hxab, x0, xs, rfl, hx0⟩ := hx
        have hxy : ∃ u, (x ⬝ y = on a u ∨ x ⬝ y = on b u) ∧ ∃ z0 zs, u = z0 :: zs ∧ hasI z0 = false := by
          refine ⟨(x0 :: xs) ++ [y], ?_, x0, xs ++ [y], rfl, hx0⟩
          rcases hxab with rfl | rfl
          · exact .inl (by rw [on_snoc])
          · exact .inr (by rw [on_snoc])
        exact chain_step_tail (c := c') hc' haK hbK hy hxy hab hba h1

/-- **Theorem A (Part 1, `tag_first_unique_a`)**: Only `M = S` routes `B` to the first argument of `a`. -/
theorem tag_first_unique_a {M a b B B' : Term} {l : List Term} {n : Nat}
    (hM : PureS M) (haK : hdK a = true) (hbK : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false)
    (hab : ∀ r, on a r ≠ b) (hba : ∀ r, on b r ≠ a)
    (hB' : hasI B' = true)
    (hrun : Hd n (M ⬝ a ⬝ b ⬝ B) (on (a ⬝ B') l)) :
    M = S := by
  cases hch : chainT M with
  | false =>
    have hf := non_chain_no_first hM hch haK hbK haI hbI hab hba hrun
    rw [hf] at hB'; cases hB'
  | true =>
    cases M with
    | S => rfl
    | K | I => cases hch
    | app f c =>
      cases f with
      | K | I | app _ _ => cases hch
      | S =>
        cases c with
        | S =>
          -- M = S ⬝ S: runs to `b ⬝ B ⬝ (a ⬝ b ⬝ B)`
          cases n with
          | zero =>
            have heq := hd_zero_inv hrun
            have h1 := congrArg hdS heq; rw [hdS_on] at h1
            have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
            rw [h2] at h1; cases h1
          | succ n =>
            cases hrun with
            | step hs1 _ h1 =>
              have hst1 : step? (S ⬝ S ⬝ a ⬝ b ⬝ B) = some (S ⬝ b ⬝ (a ⬝ b) ⬝ B) := rfl
              rw [hst1] at hs1; cases hs1
              cases n with
              | zero =>
                have heq := hd_zero_inv h1
                have h1' := congrArg hdS heq; rw [hdS_on] at h1'
                have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
                rw [h2] at h1'; cases h1'
              | succ n =>
                cases h1 with
                | step hs2 _ h2 =>
                  have hst2 : step? (S ⬝ b ⬝ (a ⬝ b) ⬝ B) = some (b ⬝ B ⬝ (a ⬝ b ⬝ B)) := rfl
                  rw [hst2] at hs2; cases hs2
                  obtain ⟨_, heq⟩ := hd_inert (hdS_of_hdK (t := b ⬝ B ⬝ (a ⬝ b ⬝ B)) hbK) h2
                  exact absurd heq (on_ne_of_incomp (l1 := B' :: l) (l2 := [B, a ⬝ b ⬝ B]) hab hba)
        | K | I => cases hch
        | app c1 c2 =>
          cases c1 with
          | K | I | app _ _ => cases hch
          | S =>
            -- M = S ⬝ (S ⬝ c2) with chainT c2 = true
            have hc2 : chainT c2 = true := hch
            cases n with
            | zero =>
              have heq := hd_zero_inv hrun
              have h1 := congrArg hdS heq; rw [hdS_on] at h1
              have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
              rw [h2] at h1; cases h1
            | succ n =>
              cases hrun with
              | step hs1 _ h1 =>
                have hst1 : step? (S ⬝ (S ⬝ c2) ⬝ a ⬝ b ⬝ B) = some (S ⬝ c2 ⬝ b ⬝ (a ⬝ b) ⬝ B) := rfl
                rw [hst1] at hs1; cases hs1
                cases n with
                | zero =>
                  have heq := hd_zero_inv h1
                  have h1' := congrArg hdS heq; rw [hdS_on] at h1'
                  have h2 : hdS (a ⬝ B') = false := hdS_of_hdK haK
                  rw [h2] at h1'; cases h1'
                | succ n =>
                  cases h1 with
                  | step hs2 _ h2 =>
                    have hst2 : step? (S ⬝ c2 ⬝ b ⬝ (a ⬝ b) ⬝ B) =
                        some (c2 ⬝ (a ⬝ b) ⬝ (b ⬝ (a ⬝ b)) ⬝ B) := rfl
                    rw [hst2] at hs2; cases hs2
                    have hx : ∃ u, (a ⬝ b = on a u ∨ a ⬝ b = on b u) ∧ ∃ x0 xs, u = x0 :: xs ∧ hasI x0 = false :=
                      ⟨[b], .inl rfl, b, [], rfl, hbI⟩
                    have hy : ∃ u, (b ⬝ (a ⬝ b) = on a u ∨ b ⬝ (a ⬝ b) = on b u) ∧
                        ∃ y0 ys, u = y0 :: ys ∧ hasI y0 = false :=
                      ⟨[a ⬝ b], .inr rfl, a ⬝ b, [], rfl, by show (hasI a || hasI b) = false; rw [haI, hbI]; rfl⟩
                    have hf := chain_step_tail hc2 haK hbK hx hy hab hba h2
                    rw [hf] at hB'; cases hB'

/-- **Theorem A (Part 2, `tag_first_unique_b`)**: Only `M = S ⬝ S` routes `B` to the first argument of `b`. -/
theorem tag_first_unique_b {M a b B B'' : Term} {l : List Term} {n : Nat}
    (hM : PureS M) (haK : hdK a = true) (hbK : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false)
    (hab : ∀ r, on a r ≠ b) (hba : ∀ r, on b r ≠ a)
    (hB'' : hasI B'' = true)
    (hrun : Hd n (M ⬝ a ⬝ b ⬝ B) (on (b ⬝ B'') l)) :
    M = S ⬝ S := by
  cases hch : chainT M with
  | false =>
    -- Same non-chain invariant: `b` cannot get a `B`-containing first argument either.
    obtain ⟨ms, hMeq, hms⟩ := pure_decomp hM
    have hstart : NonChainInv a b B (M ⬝ a ⬝ b ⬝ B) := by
      refine ⟨S, ms ++ [a], b, .inl rfl, ?_, ?_, .b, chainT_of_hdK hbK, ?_⟩
      · rw [hMeq]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · intro y hy
        rcases List.mem_append.mp hy with h1 | h1
        · exact .pure (hms y h1)
        · rw [List.mem_singleton.mp h1]; exact .a
      · intro _; exact frontT_of_S hMeq hch (chainT_of_hdK haK)
    obtain ⟨h, F, N, hh, heq, hF, hN, _, _⟩ := hstart.hd haK hbK hrun
    rcases hh with hhS | hha | hhb
    · rw [hhS] at heq
      have h2 : hdS (on (b ⬝ B'') l) = false := by rw [hdS_on]; exact hdS_of_hdK hbK
      rw [heq, hdS_on] at h2; cases h2
    · rw [hha] at heq
      exact absurd heq (on_ne_of_incomp (l1 := B'' :: l) (l2 := F ++ [N, B]) hba hab)
    · rw [hhb] at heq
      have hlist := on_cancel_left (t := b) (l1 := B'' :: l) (l2 := F ++ [N, B]) heq
      cases F with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hlist
        rw [hlist.1, hN.hasI_false haI hbI] at hB''; cases hB''
      | cons y F' =>
        simp only [List.cons_append, List.cons.injEq] at hlist
        rw [hlist.1, (hF y (List.mem_cons_self ..)).hasI_false haI hbI] at hB''; cases hB''
  | true =>
    cases M with
    | S =>
      cases n with
      | zero =>
        have heq := hd_zero_inv hrun
        have h1 := congrArg hdS heq; rw [hdS_on] at h1
        have h2 : hdS (b ⬝ B'') = false := hdS_of_hdK hbK
        rw [h2] at h1; cases h1
      | succ n =>
        cases hrun with
        | step hs1 _ h1 =>
          simp only [step?] at hs1; cases hs1
          obtain ⟨_, heq⟩ := hd_inert (hdS_of_hdK (t := a ⬝ B ⬝ (b ⬝ B)) haK) h1
          exact absurd heq (on_ne_of_incomp (l1 := B'' :: l) (l2 := [B, b ⬝ B]) hba hab)
    | K | I => cases hch
    | app f c =>
      cases f with
      | K | I | app _ _ => cases hch
      | S =>
        cases c with
        | S => rfl
        | K | I => cases hch
        | app c1 c2 =>
          cases c1 with
          | K | I | app _ _ => cases hch
          | S =>
            have hc2 : chainT c2 = true := hch
            cases n with
            | zero =>
              have heq := hd_zero_inv hrun
              have h1 := congrArg hdS heq; rw [hdS_on] at h1
              have h2 : hdS (b ⬝ B'') = false := hdS_of_hdK hbK
              rw [h2] at h1; cases h1
            | succ n =>
              cases hrun with
              | step hs1 _ h1 =>
                have hst1 : step? (S ⬝ (S ⬝ c2) ⬝ a ⬝ b ⬝ B) = some (S ⬝ c2 ⬝ b ⬝ (a ⬝ b) ⬝ B) := rfl
                rw [hst1] at hs1; cases hs1
                cases n with
                | zero =>
                  have heq := hd_zero_inv h1
                  have h1' := congrArg hdS heq; rw [hdS_on] at h1'
                  have h2 : hdS (b ⬝ B'') = false := hdS_of_hdK hbK
                  rw [h2] at h1'; cases h1'
                | succ n =>
                  cases h1 with
                  | step hs2 _ h2 =>
                    have hst2 : step? (S ⬝ c2 ⬝ b ⬝ (a ⬝ b) ⬝ B) =
                        some (c2 ⬝ (a ⬝ b) ⬝ (b ⬝ (a ⬝ b)) ⬝ B) := rfl
                    rw [hst2] at hs2; cases hs2
                    have hx : ∃ u, (a ⬝ b = on b u ∨ a ⬝ b = on a u) ∧ ∃ x0 xs, u = x0 :: xs ∧ hasI x0 = false :=
                      ⟨[b], .inr rfl, b, [], rfl, hbI⟩
                    have hy : ∃ u, (b ⬝ (a ⬝ b) = on b u ∨ b ⬝ (a ⬝ b) = on a u) ∧
                        ∃ y0 ys, u = y0 :: ys ∧ hasI y0 = false :=
                      ⟨[a ⬝ b], .inl rfl, a ⬝ b, [], rfl, by show (hasI a || hasI b) = false; rw [haI, hbI]; rfl⟩
                    have hf := chain_step_tail hc2 hbK haK hx hy hba hab h2
                    rw [hf] at hB''; cases hB''

/-- **Theorem A (`tag_first_unique`)**: Combined uniqueness of `S` and `S ⬝ S`. -/
theorem tag_first_unique {M a b B : Term}
    (hM : PureS M) (haK : hdK a = true) (hbK : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false)
    (hab : ∀ r, on a r ≠ b) (hba : ∀ r, on b r ≠ a) :
    (∀ n B' l, hasI B' = true → Hd n (M ⬝ a ⬝ b ⬝ B) (on (a ⬝ B') l) → M = S) ∧
    (∀ n B'' l, hasI B'' = true → Hd n (M ⬝ a ⬝ b ⬝ B) (on (b ⬝ B'') l) → M = S ⬝ S) :=
  ⟨fun _ _ _ hB' h => tag_first_unique_a hM haK hbK haI hbI hab hba hB' h,
   fun _ _ _ hB'' h => tag_first_unique_b hM haK hbK haI hbI hab hba hB'' h⟩

/-! ## Theorem B: Exact Classification of Inert `S`-Pairs (`inert_pair_classification`) -/

/-- `EndB B t`: the rightmost spine of `t` terminates at `B`. -/
inductive EndB (B : Term) : Term → Prop
  | base : EndB B B
  | app (f : Term) {x : Term} : EndB B x → EndB B (f ⬝ x)

theorem EndB.hasI_true {B : Term} (hB : hdI B = true) : ∀ {t : Term}, EndB B t → hasI t = true
  | _, .base => hasI_of_hdI hB
  | _, .app f hx => by
    show (hasI f || hasI _) = true
    rw [hx.hasI_true hB, Bool.or_true]

/-- If `EndB B (on S l)` with `hdI B = true`, then `l` is non-empty and its last element satisfies `EndB B`. -/
theorem EndB.on_S_last {B : Term} (hB : hdI B = true) {l : List Term} (h : EndB B (on S l)) :
    ∃ pre x, l = pre ++ [x] ∧ EndB B x := by
  rcases list_nil_or_snoc l with rfl | ⟨pre, x, rfl⟩
  · cases h with
    | base => simp [hdI] at hB
  · rw [on_snoc] at h
    cases h with
    | base =>
      have : hdS (on S pre ⬝ x) = true := by rw [← on_snoc, hdS_on]; rfl
      rw [hdS_of_hdI hB] at this; cases this
    | app _ hx => exact ⟨pre, x, rfl, hx⟩

/-- A single `S`-step producing `S ⬝ P ⬝ Q` (with 0 trailing args) must come from `S ⬝ S ⬝ q ⬝ P` with `Q = q ⬝ P`. -/
theorem step?_to_S2 {t P Q : Term} (hS : hdS t = true) (h : step? t = some (S ⬝ P ⬝ Q)) :
    ∃ q, t = S ⬝ S ⬝ q ⬝ P ∧ Q = q ⬝ P := by
  obtain ⟨x, y, z, r, rfl, heq⟩ := step?_S_inv hS h
  rcases list_nil_or_snoc r with rfl | ⟨rs, rlast, rfl⟩
  · simp only [on, List.foldl_nil] at heq
    have h1 := Term.app.inj heq
    have h2 := Term.app.inj h1.1
    rcases h2 with ⟨rfl, rfl⟩
    exact ⟨y, rfl, h1.2⟩
  · rw [on_snoc] at heq
    have h1 := (Term.app.inj heq).1
    have hlen := congrArg (fun u => (AddrStack.spine u []).length) h1
    simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
    rw [LazyHolder.spine_append x] at hlen
    simp only [List.length_append, List.length_cons] at hlen
    rw [Nat.add_succ, Nat.add_succ] at hlen
    cases hlen

/-- Invariant along any `Hd` run from `G ⬝ B` (origin-0 `G`, inert `B`). -/
def PairInv (B u : Term) : Prop :=
  hdS u = false ∨
  (∃ A, u = on S (A ++ [B]) ∧ ∀ a ∈ A, hasI a = false) ∨
  (∃ A q P, u = on S (A ++ [q, P]) ∧ (∀ a ∈ A, hasI a = false) ∧ EndB B q ∧ ∃ q', P = q' ⬝ q) ∨
  (∃ pre d1 d2 d3, u = on S (pre ++ [d1, d2, d3]) ∧ EndB B d1 ∧ EndB B d2 ∧ EndB B d3)

theorem PairInv.step {B u u' : Term} (hB : hdI B = true)
    (hS : hdS u = true) (hst : step? u = some u') (hi : PairInv B u) : PairInv B u' := by
  rcases hi with hdead | ⟨A, rfl, hA⟩ | ⟨A, q, P, rfl, hA, hq, q', rfl⟩ | ⟨pre, d1, d2, d3, rfl, h1, h2, h3⟩
  · rw [hdead] at hS; cases hS
  · -- u = on S (A ++ [B])
    match A with
    | [] => cases hst
    | [_] => cases hst
    | [a1, a2] =>
      have hst' : step? (on S [a1, a2, B]) = some (a1 ⬝ B ⬝ (a2 ⬝ B)) := step?_on_S a1 a2 B []
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        refine .inr (.inr (.inl ⟨A1, B, a2 ⬝ B, ?_, ?_, .base, a2, rfl⟩))
        · simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
        · exact (hasI_on_inv A1 S (hA _ (List.mem_cons_self ..))).2
    | a1 :: a2 :: a3 :: rest =>
      have hst' : step? (on S (a1 :: a2 :: a3 :: (rest ++ [B]))) =
          some (on (a1 ⬝ a3 ⬝ (a2 ⬝ a3)) (rest ++ [B])) := step?_on_S a1 a2 a3 (rest ++ [B])
      simp only [List.cons_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        have hA1 := (hasI_on_inv A1 S (hA _ (List.mem_cons_self ..))).2
        have ha2 := hA a2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ha3 := hA a3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hrest : ∀ y ∈ rest, hasI y = false :=
          fun y hy => hA y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
        refine .inr (.inl ⟨A1 ++ [a3, a2 ⬝ a3] ++ rest, ?_, ?_⟩)
        · simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (h1 | rfl | rfl) | h1
          · exact hA1 x h1
          · exact ha3
          · show (hasI a2 || hasI a3) = false; rw [ha2, ha3]; rfl
          · exact hrest x h1
  · -- u = on S (A ++ [q, q' ⬝ q])
    match A with
    | [] => cases hst
    | [a1] =>
      have hst' : step? (on S [a1, q, q' ⬝ q]) = some (a1 ⬝ (q' ⬝ q) ⬝ (q ⬝ (q' ⬝ q))) :=
        step?_on_S a1 q (q' ⬝ q) []
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl ha1S
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        refine .inr (.inr (.inl ⟨A1, q' ⬝ q, q ⬝ (q' ⬝ q), by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], ?_, .app q' hq, q, rfl⟩))
        exact (hasI_on_inv A1 S (hA _ (List.mem_cons_self ..))).2
    | [a1, a2] =>
      have hst' : step? (on S [a1, a2, q, q' ⬝ q]) = some (on (a1 ⬝ q ⬝ (a2 ⬝ q)) [q' ⬝ q]) :=
        step?_on_S a1 a2 q [q' ⬝ q]
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        exact .inr (.inr (.inr ⟨A1, q, a2 ⬝ q, q' ⬝ q, by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], hq, .app a2 hq, .app q' hq⟩))
    | a1 :: a2 :: a3 :: rest =>
      have hst' : step? (on S (a1 :: a2 :: a3 :: (rest ++ [q, q' ⬝ q]))) =
          some (on (a1 ⬝ a3 ⬝ (a2 ⬝ a3)) (rest ++ [q, q' ⬝ q])) :=
        step?_on_S a1 a2 a3 (rest ++ [q, q' ⬝ q])
      simp only [List.cons_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        have hA1 := (hasI_on_inv A1 S (hA _ (List.mem_cons_self ..))).2
        have ha2 := hA a2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ha3 := hA a3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hrest : ∀ y ∈ rest, hasI y = false :=
          fun y hy => hA y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
        refine .inr (.inr (.inl ⟨A1 ++ [a3, a2 ⬝ a3] ++ rest, q, q' ⬝ q, ?_, ?_, hq, q', rfl⟩))
        · simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (h1 | rfl | rfl) | h1
          · exact hA1 x h1
          · exact ha3
          · show (hasI a2 || hasI a3) = false; rw [ha2, ha3]; rfl
          · exact hrest x h1
  · -- u = on S (pre ++ [d1, d2, d3])
    match pre with
    | [] =>
      have hst' : step? (on S [d1, d2, d3]) = some (d1 ⬝ d3 ⬝ (d2 ⬝ d3)) := step?_on_S d1 d2 d3 []
      simp only [List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases hd1S : hdS d1 with
      | false => exact .inl hd1S
      | true =>
        obtain ⟨D1, rfl⟩ := eq_on_S_of_hdS hd1S
        obtain ⟨D1', x, rfl, hx⟩ := h1.on_S_last hB
        exact .inr (.inr (.inr ⟨D1', x, d3, d2 ⬝ d3, by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], hx, h3, .app d2 h3⟩))
    | [a1] =>
      have hst' : step? (on S [a1, d1, d2, d3]) = some (on (a1 ⬝ d2 ⬝ (d1 ⬝ d2)) [d3]) :=
        step?_on_S a1 d1 d2 [d3]
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        exact .inr (.inr (.inr ⟨A1, d2, d1 ⬝ d2, d3, by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], h2, .app d1 h2, h3⟩))
    | [a1, a2] =>
      have hst' : step? (on S [a1, a2, d1, d2, d3]) = some (on (a1 ⬝ d1 ⬝ (a2 ⬝ d1)) [d2, d3]) :=
        step?_on_S a1 a2 d1 [d2, d3]
      simp only [List.cons_append, List.nil_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        exact .inr (.inr (.inr ⟨A1 ++ [d1], a2 ⬝ d1, d2, d3, by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], .app a2 h1, h2, h3⟩))
    | a1 :: a2 :: a3 :: rest =>
      have hst' : step? (on S (a1 :: a2 :: a3 :: (rest ++ [d1, d2, d3]))) =
          some (on (a1 ⬝ a3 ⬝ (a2 ⬝ a3)) (rest ++ [d1, d2, d3])) :=
        step?_on_S a1 a2 a3 (rest ++ [d1, d2, d3])
      simp only [List.cons_append] at hst
      rw [hst'] at hst; cases hst
      cases ha1S : hdS a1 with
      | false => exact .inl (by rw [hdS_on]; exact ha1S)
      | true =>
        obtain ⟨A1, rfl⟩ := eq_on_S_of_hdS ha1S
        exact .inr (.inr (.inr ⟨A1 ++ [a3, a2 ⬝ a3] ++ rest, d1, d2, d3, by simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil], h1, h2, h3⟩))

theorem PairInv.hd {B : Term} (hB : hdI B = true) :
    ∀ {n : Nat} {u v : Term}, PairInv B u → Hd n u v → PairInv B v
  | _, _, _, hi, .refl _ => hi
  | _, _, _, hi, .step hs hS h1 => PairInv.hd hB (hi.step hB hS hs) h1

/-- **Theorem B (`inert_pair_classification`)**: Exact classification of inert `S`-pairs
reached in `n + 1` head steps from `G ⬝ B` (with origin-0 `G`, i.e., `hasI G = false`, and inert `B`). -/
theorem inert_pair_classification {G B P Q : Term} {n : Nat}
    (hG : hasI G = false) (hB : hdI B = true)
    (hrun : Hd (n + 1) (G ⬝ B) (S ⬝ P ⬝ Q)) :
    ∃ q, Q = q ⬝ P ∧ (P = B ∨ ∃ q', P = q' ⬝ q) := by
  obtain ⟨t, ht_run, htS, ht_step⟩ := hd_snoc_inv hrun
  obtain ⟨q, rfl, hQ⟩ := step?_to_S2 htS ht_step
  refine ⟨q, hQ, ?_⟩
  have hstart : PairInv B (G ⬝ B) := by
    cases hGS : hdS G with
    | false => exact .inl hGS
    | true =>
      obtain ⟨A, rfl⟩ := eq_on_S_of_hdS hGS
      exact .inr (.inl ⟨A, by rw [on_snoc], (hasI_on_inv A S hG).2⟩)
  have hinv := hstart.hd hB ht_run
  rcases hinv with hdead | ⟨A, heq, _⟩ | ⟨A, q0, P0, heq, _, _, q', rfl⟩ | ⟨pre, d1, d2, d3, heq, h1, _, _⟩
  · cases hdead
  · have hlist := on_cancel_left (t := S) (l1 := [S, q, P]) (l2 := A ++ [B]) heq
    exact .inl (snoc_inj_last (l1 := [S, q]) (l2 := A) hlist)
  · have hlist := on_cancel_left (t := S) (l1 := [S, q, P]) (l2 := A ++ [q0, q' ⬝ q0]) heq
    match A, hlist with
    | [S], hlist =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
      rcases hlist with ⟨_, rfl, hP, _⟩
      exact .inr ⟨q', hP⟩
    | [], hlist =>
      have := congrArg List.length hlist
      cases this
    | _ :: _ :: _, hlist =>
      have := congrArg List.length hlist
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_succ] at this
      cases this
  · have hlist := on_cancel_left (t := S) (l1 := [S, q, P]) (l2 := pre ++ [d1, d2, d3]) heq
    match pre, hlist with
    | [], hlist =>
      simp only [List.nil_append, List.cons.injEq] at hlist
      have hI1 := h1.hasI_true hB
      rw [← hlist.1] at hI1; cases hI1
    | _ :: _, hlist =>
      have := congrArg List.length hlist
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_succ] at this
      cases this

/-- Bonus corollary of Theorem B: `S ⬝ (F0 ⬝ B) ⬝ (F1 ⬝ B)` is unreachable from `G ⬝ B`
(for any `F0, F1`, and in particular for distinct inert `F0 ≠ F1`). -/
theorem no_distinct_inert_pair {G B F0 F1 : Term} {n : Nat}
    (hG : hasI G = false) (hB : hdI B = true) :
    ¬ Hd (n + 1) (G ⬝ B) (S ⬝ (F0 ⬝ B) ⬝ (F1 ⬝ B)) := by
  intro hrun
  obtain ⟨q, hQ, _⟩ := inert_pair_classification hG hB hrun
  have hB_eq : B = F0 ⬝ B := (Term.app.inj hQ).2
  have hsz := congrArg tsize hB_eq
  simp only [tsize] at hsz
  omega

/-! ## Theorem C: No 2-ignorer from `X ⬝ T0` (`no_two_ignorer_app`) -/

/-- Terms built from `S` and a single inert atom/term `F0`. -/
inductive OkF (F0 : Term) : Term → Prop
  | cS : OkF F0 Term.S
  | F0 : OkF F0 F0
  | app {f x : Term} : OkF F0 f → OkF F0 x → OkF F0 (f ⬝ x)

theorem OkF.pure {F0 t : Term} (h : PureS t) : OkF F0 t := by
  induction h with
  | S => exact .cS
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem OkF.ok {F0 t : Term} (hF0 : hdK F0 = true) (h : OkF F0 t) : Ok t := by
  induction h with
  | cS => exact .S
  | F0 => exact .inert hF0
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem OkF.hasI_false {F0 t : Term} (hF0 : hasI F0 = false) (h : OkF F0 t) : hasI t = false := by
  induction h with
  | cS => rfl
  | F0 => exact hF0
  | app _ _ ih1 ih2 => show (hasI _ || hasI _) = false; rw [ih1, ih2]; rfl

theorem OkF.app_inv_hdS {F0 f x : Term} (hF0 : hdK F0 = true) (h : OkF F0 (f ⬝ x))
    (hS : hdS (f ⬝ x) = true) : OkF F0 f ∧ OkF F0 x := by
  cases h with
  | F0 => rw [hdS_of_hdK hF0] at hS; cases hS
  | app hf hx => exact ⟨hf, hx⟩

theorem OkF.step {F0 : Term} (hF0 : hdK F0 = true) :
    ∀ {t t' : Term}, OkF F0 t → hdS t = true → step? t = some t' → OkF F0 t' := by
  intro t
  induction t with
  | S | K | I => intro _ _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hS hs
    obtain ⟨hf, hx⟩ := h.app_inv_hdS hF0 hS
    have hfS : hdS f = true := hS
    simp only [step?] at hs
    split at hs
    · rename_i f' hf'
      cases hs
      exact .app (ihf hf hfS hf') hx
    · cases f with
      | S => simp at hs
      | K => cases hfS
      | I => cases hfS
      | app f1 f2 =>
        cases f1 with
        | S => simp at hs
        | K => cases hfS
        | I => cases hfS
        | app f11 f12 =>
          cases f11 with
          | S =>
            cases hs
            obtain ⟨hf1, hf2⟩ := hf.app_inv_hdS hF0 rfl
            obtain ⟨_, hf12⟩ := hf1.app_inv_hdS hF0 rfl
            exact .app (.app hf12 hx) (.app hf2 hx)
          | K | I | app _ _ => simp at hs

theorem OkF.hd {F0 : Term} (hF0 : hdK F0 = true) :
    ∀ {n : Nat} {t s : Term}, OkF F0 t → Hd n t s → OkF F0 s
  | _, _, _, ht, .refl _ => ht
  | _, _, _, ht, .step hs hS h1 => OkF.hd hF0 (ht.step hF0 hS hs) h1

theorem OkF.decomp {F0 t : Term} (h : OkF F0 t) :
    ∃ h0 l, (h0 = Term.S ∨ h0 = F0) ∧ t = on h0 l ∧ ∀ y ∈ l, OkF F0 y := by
  induction h with
  | cS => exact ⟨Term.S, [], .inl rfl, rfl, fun _ h => nomatch h⟩
  | F0 => exact ⟨F0, [], .inr rfl, rfl, fun _ h => nomatch h⟩
  | app _ hx ihf _ =>
    obtain ⟨h0, l, hh0, rfl, hl⟩ := ihf
    refine ⟨h0, l ++ [_], hh0, by rw [on_snoc], fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h1
    · exact hl y h1
    · rw [List.mem_singleton.mp h1]; exact hx

/-- Terms with no `F0` at any reachable head: built from `S`, `I`, `hdI` terms, and `on v ws`. -/
inductive NoF0 (v : Term) : Term → Prop
  | cS : NoF0 v Term.S
  | hdI_inert {t : Term} : hdI t = true → NoF0 v t
  | onV (ws : List Term) : NoF0 v (on v ws)
  | app {f x : Term} : NoF0 v f → NoF0 v x → NoF0 v (f ⬝ x)

theorem NoF0.pure {v t : Term} (h : PureS t) : NoF0 v t := by
  induction h with
  | S => exact .cS
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem NoF0.on_list {v : Term} : ∀ (l : List Term) {t : Term},
    NoF0 v t → (∀ x ∈ l, NoF0 v x) → NoF0 v (on t l)
  | [], _, ht, _ => ht
  | x :: l, _, ht, hl =>
    NoF0.on_list l (.app ht (hl x (List.mem_cons_self ..))) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem NoF0.app_inv_hdS {v f x : Term} (hv : hdK v = true) (h : NoF0 v (f ⬝ x)) (hS : hdS (f ⬝ x) = true) :
    NoF0 v f ∧ NoF0 v x := by
  generalize ht : f ⬝ x = t at h hS
  cases h with
  | cS => cases ht
  | hdI_inert hI => rw [hdS_of_hdI hI] at hS; cases hS
  | onV ws => rw [hdS_on, hdS_of_hdK hv] at hS; cases hS
  | app hf hx => cases ht; exact ⟨hf, hx⟩

theorem NoF0.step {v : Term} (hv : hdK v = true) :
    ∀ {t t' : Term}, NoF0 v t → hdS t = true → step? t = some t' → NoF0 v t' := by
  intro t
  induction t with
  | S | K | I => intro _ _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hS hs
    obtain ⟨hf, hx⟩ := h.app_inv_hdS hv hS
    have hfS : hdS f = true := hS
    simp only [step?] at hs
    split at hs
    · rename_i f' hf'
      cases hs
      exact .app (ihf hf hfS hf') hx
    · cases f with
      | S => simp at hs
      | K => cases hfS
      | I => cases hfS
      | app f1 f2 =>
        cases f1 with
        | S => simp at hs
        | K => cases hfS
        | I => cases hfS
        | app f11 f12 =>
          cases f11 with
          | S =>
            cases hs
            obtain ⟨hf1, hf2⟩ := hf.app_inv_hdS hv rfl
            obtain ⟨_, hf12⟩ := hf1.app_inv_hdS hv rfl
            exact .app (.app hf12 hx) (.app hf2 hx)
          | K | I | app _ _ => simp at hs

theorem NoF0.hd {v : Term} (hv : hdK v = true) :
    ∀ {n : Nat} {t s : Term}, NoF0 v t → Hd n t s → NoF0 v s
  | _, _, _, ht, .refl _ => ht
  | _, _, _, ht, .step hs hS h1 => NoF0.hd hv (ht.step hv hS hs) h1

theorem NoF0.not_on_F0_gen {F0 v : Term} (hF0 : hdK F0 = true)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ {t : Term}, NoF0 v t → ∀ r1 r2, on t r1 ≠ on F0 r2 := by
  intro t ht
  induction ht with
  | cS => intro r1 r2 h; have := congrArg hdK h; rw [hdK_on, hdK_on, hF0] at this; cases this
  | hdI_inert hI =>
    intro r1 r2 h; have := congrArg hdK h; rw [hdK_on, hdK_on, hF0, hdK_of_hdI hI] at this; cases this
  | onV ws =>
    intro r1 r2 h
    rw [← on_append] at h
    exact on_ne_of_incomp hvF hFv h
  | app _ _ ihf _ =>
    intro r1 r2 h
    exact ihf (_ :: r1) r2 h

theorem NoF0.not_on_F0 {F0 v : Term} (hF0 : hdK F0 = true)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    {t : Term} (ht : NoF0 v t) (r : List Term) : t ≠ on F0 r :=
  ht.not_on_F0_gen hF0 hFv hvF [] r

/-! ### `Untouched`: `LazyHolder.after_R` adapted to `hasI B' = false` on `F0 ⬝ B'` -/

/-- No `n`-step `Hd` run from `s` ends at `on (F0 ⬝ B') r` with `hasI B' = true`. -/
def Untouched (F0 : Term) (n : Nat) (s : Term) : Prop :=
  ∀ s' B' r, Hd n s s' → s' = on (F0 ⬝ B') r → hasI B' = false

theorem untouched_zero {F0 s : Term} (h : ∀ B' r, s = on (F0 ⬝ B') r → hasI B' = false) :
    Untouched F0 0 s := fun _ B' r hr heq => by cases hr; exact h B' r heq

theorem untouched_step {F0 : Term} {n : Nat} {s s1 : Term}
    (h : step? s = some s1) (h1 : Untouched F0 n s1) : Untouched F0 (n + 1) s := fun s' B' r hr heq => by
  cases hr with
  | step e _ h2 => rw [h] at e; cases e; exact h1 s' B' r h2 heq

theorem untouched_S {F0 : Term} {n : Nat} {p q x : Term} {l : List Term}
    (h : Untouched F0 n (on (p ⬝ x ⬝ (q ⬝ x)) l)) :
    Untouched F0 (n + 1) (on (S ⬝ p ⬝ q ⬝ x) l) :=
  untouched_step (step?_foldl rfl l) h

theorem untouched_in {F0 : Term} {n : Nat} {a a' : Term} {l : List Term}
    (h : step? a = some a') (h' : Untouched F0 n (on a' l)) :
    Untouched F0 (n + 1) (on a l) :=
  untouched_step (step?_foldl h l) h'

/-- If `OkF F0 a` and `hasI x = false`, then `on a (x :: l)` cannot equal `on (F0 ⬝ B') r` with `hasI B' = true`. -/
theorem okF_head_hasI_false {F0 a x : Term} (hF0 : hdK F0 = true) (hF0I : hasI F0 = false)
    (ha : OkF F0 a) (hx : hasI x = false) (l : List Term) :
    ∀ B' r, on a (x :: l) = on (F0 ⬝ B') r → hasI B' = false := by
  intro B' r heq
  obtain ⟨h0, as, hh0, rfl, has⟩ := ha.decomp
  rcases hh0 with hhS | hhF
  · rw [hhS] at heq
    have := congrArg hdS heq
    rw [← on_append, hdS_on, hdS_on, hdS_of_hdK (t := F0 ⬝ B') hF0] at this
    cases this
  · rw [hhF, ← on_append] at heq
    have hlist := on_cancel_left (t := F0) (l1 := as ++ x :: l) (l2 := B' :: r) heq
    cases as with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hlist
      rw [← hlist.1]; exact hx
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hlist
      rw [← hlist.1]; exact (has y (List.mem_cons_self ..)).hasI_false hF0I

theorem untouched_K_okF {F0 a x : Term} {n : Nat} (hF0 : hdK F0 = true) (hF0I : hasI F0 = false)
    (haK : hdK a = true) (ha : OkF F0 a) (hx : hasI x = false) (l : List Term) :
    Untouched F0 n (on a (x :: l)) := fun s' B' r hr heq => by
  obtain ⟨_, rfl⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK haK) hr
  exact okF_head_hasI_false hF0 hF0I ha hx l B' r heq

theorem untouched_v_on {F0 v : Term} {n : Nat} (hv : hdK v = true)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) (l : List Term) :
    Untouched F0 n (on v l) := fun s' B' r hr heq => by
  obtain ⟨_, rfl⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK hv) hr
  exact absurd heq (on_ne_of_incomp (l1 := l) (l2 := B' :: r) hvF hFv)

/-- `TchF F0 v t`: `t` ends in `v` and every left factor is built from `S` and `F0` (and `v`). -/
inductive TchF (F0 v : Term) : Term → Prop
  | base : TchF F0 v v
  | app {g x : Term} : Ok2 F0 v g → TchF F0 v x → TchF F0 v (g ⬝ x)

theorem TchF.ok2 {F0 v t : Term} (h : TchF F0 v t) : Ok2 F0 v t := by
  induction h with
  | base => exact .b
  | app hg _ ih => exact .app hg ih

theorem TchF.hasI_false {F0 v t : Term} (hF0I : hasI F0 = false) (hvI : hasI v = false) (h : TchF F0 v t) :
    hasI t = false :=
  h.ok2.hasI_false hF0I hvI

theorem Ok2.ok {F0 v t : Term} (hF0 : hdK F0 = true) (hv : hdK v = true) (h : Ok2 F0 v t) : Ok t := by
  induction h with
  | cS => exact .S
  | a => exact .inert hF0
  | b => exact .inert hv
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem Ok2.step {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true) :
    ∀ {t t' : Term}, Ok2 F0 v t → hdS t = true → step? t = some t' → Ok2 F0 v t' := by
  intro t
  induction t with
  | S | K | I => intro _ _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hS hs
    have hinv : ∀ {u w : Term}, Ok2 F0 v (u ⬝ w) → hdS (u ⬝ w) = true → Ok2 F0 v u ∧ Ok2 F0 v w := by
      intro u w huw hSuw
      cases huw with
      | a => rw [hdS_of_hdK hF0] at hSuw; cases hSuw
      | b => rw [hdS_of_hdK hv] at hSuw; cases hSuw
      | app hu hw => exact ⟨hu, hw⟩
    obtain ⟨hf, hx⟩ := hinv h hS
    have hfS : hdS f = true := hS
    simp only [step?] at hs
    split at hs
    · rename_i f' hf'
      cases hs
      exact .app (ihf hf hfS hf') hx
    · cases f with
      | S => simp at hs
      | K => cases hfS
      | I => cases hfS
      | app f1 f2 =>
        cases f1 with
        | S => simp at hs
        | K => cases hfS
        | I => cases hfS
        | app f11 f12 =>
          cases f11 with
          | S =>
            cases hs
            obtain ⟨hf1, hf2⟩ := hinv hf rfl
            obtain ⟨_, hf12⟩ := hinv hf1 rfl
            exact .app (.app hf12 hx) (.app hf2 hx)
          | K | I | app _ _ => simp at hs

theorem ok2_head_hasI_false {F0 v a x : Term} (hF0 : hdK F0 = true) (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    (ha : Ok2 F0 v a) (hx : hasI x = false) (l : List Term) :
    ∀ B' r, on a (x :: l) = on (F0 ⬝ B') r → hasI B' = false := by
  intro B' r heq
  obtain ⟨h0, as, hh0, rfl, has⟩ := ha.decomp
  rcases hh0 with hhS | hhF | hhv
  · rw [hhS] at heq
    have := congrArg hdS heq
    rw [← on_append, hdS_on, hdS_on, hdS_of_hdK (t := F0 ⬝ B') hF0] at this
    cases this
  · rw [hhF, ← on_append] at heq
    have hlist := on_cancel_left (t := F0) (l1 := as ++ x :: l) (l2 := B' :: r) heq
    cases as with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hlist
      rw [← hlist.1]; exact hx
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hlist
      rw [← hlist.1]; exact (has y (List.mem_cons_self ..)).hasI_false hF0I hvI
  · rw [hhv, ← on_append] at heq
    exact absurd heq (on_ne_of_incomp (l1 := as ++ x :: l) (l2 := B' :: r) hvF hFv)

theorem untouched_K_ok2 {F0 v a x : Term} {n : Nat}
    (hF0 : hdK F0 = true) (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    (haK : hdK a = true) (ha : Ok2 F0 v a) (hx : hasI x = false) (l : List Term) :
    Untouched F0 n (on a (x :: l)) := fun s' B' r hr heq => by
  obtain ⟨_, rfl⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK haK) hr
  exact ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha hx l B' r heq

/-- Split for `Ok2 F0 v` (mirrors `LazyHolder.split`). -/
theorem split2 {F0 v a : Term} (hF0 : hdK F0 = true) (hv : hdK v = true) (h : Ok2 F0 v a) :
    a = S ∨ (∃ p, a = S ⬝ p ∧ Ok2 F0 v p) ∨ (∃ p p', a = S ⬝ p ⬝ p' ∧ Ok2 F0 v p ∧ Ok2 F0 v p') ∨
    hdK a = true ∨ ∃ a', step? a = some a' ∧ Ok2 F0 v a' ∧ LazyHolder.Two a' := by
  induction h with
  | cS => exact .inl rfl
  | a => exact .inr (.inr (.inr (.inl hF0)))
  | b => exact .inr (.inr (.inr (.inl hv)))
  | @app f x _ hx ih _ =>
    rcases ih with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha, f', x', y', rfl⟩
    · exact .inr (.inl ⟨x, rfl, hx⟩)
    · exact .inr (.inr (.inl ⟨p, x, rfl, hp, hx⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, .app (.app hp hx) (.app hp' hx), _, _, _, rfl⟩)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr ⟨_, by simp only [step?, h], .app ha hx, _, _, _, rfl⟩)))

theorem three_u {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ (n : Nat) {a x y w : Term}, Ok2 F0 v a → TchF F0 v x → TchF F0 v y → TchF F0 v w →
      ∀ l, Untouched F0 n (on a (x :: y :: w :: l))
  | 0, a, x, y, w, ha, hx, _, _, l =>
    untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha (hx.hasI_false hF0I hvI) (y :: w :: l))
  | n + 1, a, x, y, w, ha, hx, hy, hw, l => by
    rcases split2 hF0 hv ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', _⟩
    · refine untouched_S (l := l) ?_
      cases hx with
      | base => exact untouched_v_on hv hFv hvF (w :: (y ⬝ w) :: l)
      | app hg hx => exact three_u hF0 hv hF0I hvI hFv hvF n hg hx hw (.app hy.ok2 hw) l
    · exact untouched_S (l := w :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp hy (.app hx.ok2 hy) hw l)
    · exact untouched_S (l := y :: w :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp hx (.app hp' hx) hy (w :: l))
    · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h ha (hx.hasI_false hF0I hvI) _
    · exact untouched_in h (three_u hF0 hv hF0I hvI hFv hvF n ha' hx hy hw l)

theorem two_two_u {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ (n : Nat) {a x y : Term}, Ok2 F0 v a → LazyHolder.Two a → TchF F0 v x → TchF F0 v y →
      ∀ l, Untouched F0 n (on a (x :: y :: l))
  | 0, a, x, y, ha, _, hx, _, l =>
    untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha (hx.hasI_false hF0I hvI) (y :: l))
  | n + 1, a, x, y, ha, ⟨f, u, w, e⟩, hx, hy, l => by
    rcases split2 hF0 hv ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · cases e
    · cases e
    · exact untouched_S (l := y :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp hx (.app hp' hx) hy l)
    · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h ha (hx.hasI_false hF0I hvI) _
    · exact untouched_in h (two_two_u hF0 hv hF0I hvI hFv hvF n ha' h2 hx hy l)

/-- Bad terms for `Untouched F0`: head `v`, or two `v`-headed `TchF` items, or three `TchF` items. -/
inductive BadU (F0 v : Term) : Term → Prop
  | onV (ws : List Term) : BadU F0 v (on v ws)
  | two {g x y : Term} : Ok2 F0 v g → (∃ ws, x = on v ws) → (∃ ws, y = on v ws) →
      TchF F0 v x → TchF F0 v y → BadU F0 v (g ⬝ x ⬝ y)
  | more {g x y w : Term} (l : List Term) : Ok2 F0 v g → TchF F0 v x → TchF F0 v y → TchF F0 v w →
      BadU F0 v (on g (x :: y :: w :: l))

theorem BadU.app {F0 v t x : Term} (h : BadU F0 v t) (hx : TchF F0 v x) : BadU F0 v (t ⬝ x) := by
  cases h with
  | onV ws => rw [← on_snoc]; exact .onV (ws ++ [x])
  | two hg _ _ h1 h2 => exact .more [] hg h1 h2 hx
  | @more g x1 y1 w1 l hg h1 h2 h3 =>
    have : on g (x1 :: y1 :: w1 :: l) ⬝ x = on g (x1 :: y1 :: w1 :: (l ++ [x])) := by
      simp only [on, List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [this]; exact .more _ hg h1 h2 h3

theorem inert_two_u {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ (n : Nat) {a x y : Term}, Ok2 F0 v a → (∃ ws, x = on v ws) → (∃ ws, y = on v ws) →
      TchF F0 v x → TchF F0 v y → ∀ u l, Untouched F0 n (on a (x :: y :: u :: l))
  | 0, a, x, y, ha, _, _, hx, _, u, l =>
    untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha (hx.hasI_false hF0I hvI) (y :: u :: l))
  | n + 1, a, x, y, ha, hwx, hwy, hx, hy, u, l => by
    rcases hwx with ⟨wx, rfl⟩
    rcases hwy with ⟨wy, rfl⟩
    rcases split2 hF0 hv ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · refine untouched_S (l := l) ?_
      have heq : on (on v wx ⬝ u ⬝ (on v wy ⬝ u)) l = on v (wx ++ u :: (on v wy ⬝ u) :: l) := by
        simp only [on, List.foldl_append, List.foldl_cons]
      rw [heq]
      exact untouched_v_on hv hFv hvF _
    · exact untouched_S (l := u :: l)
        (inert_two_u hF0 hv hF0I hvI hFv hvF n (x := on v wy) (y := on v wx ⬝ on v wy)
          hp ⟨wy, rfl⟩ ⟨wx ++ [on v wy], by rw [on_snoc]⟩ hy (.app hx.ok2 hy) u l)
    · exact untouched_S (l := on v wy :: u :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp hx (.app hp' hx) hy (u :: l))
    · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h ha (hx.hasI_false hF0I hvI) _
    · exact untouched_in h (two_two_u hF0 hv hF0I hvI hFv hvF n ha' h2 hx hy (u :: l))

theorem BadU.untouched {F0 v t : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    (h : BadU F0 v t) (n : Nat) (u : Term) (l : List Term) : Untouched F0 n (on t (u :: l)) := by
  cases h with
  | onV ws =>
    rw [← on_append]
    exact untouched_v_on hv hFv hvF _
  | two hg kx ky hx hy => exact inert_two_u hF0 hv hF0I hvI hFv hvF n hg kx ky hx hy u l
  | @more g x y w l' hg hx hy hw =>
    have := three_u hF0 hv hF0I hvI hFv hvF n hg hx hy hw (l' ++ u :: l)
    simpa only [on, List.foldl_cons, List.foldl_append] using this

theorem bad_two_u {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ (n : Nat) {a x y : Term}, Ok2 F0 v a → BadU F0 v x → BadU F0 v y →
      TchF F0 v x → TchF F0 v y → ∀ u l, Untouched F0 n (on a (x :: y :: u :: l))
  | 0, a, x, y, ha, _, _, hx, _, u, l =>
    untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha (hx.hasI_false hF0I hvI) (y :: u :: l))
  | n + 1, a, x, y, ha, bx, dy, hx, hy, u, l => by
    rcases split2 hF0 hv ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact untouched_S (l := l) (bx.untouched hF0 hv hF0I hvI hFv hvF n u ((y ⬝ u) :: l))
    · exact untouched_S (l := u :: l) (bad_two_u hF0 hv hF0I hvI hFv hvF n hp dy (bx.app hy) hy (.app hx.ok2 hy) u l)
    · exact untouched_S (l := y :: u :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp hx (.app hp' hx) hy (u :: l))
    · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h ha (hx.hasI_false hF0I hvI) _
    · exact untouched_in h (two_two_u hF0 hv hF0I hvI hFv hvF n ha' h2 hx hy (u :: l))

theorem after_v_u {F0 v : Term} (hF0 : hdK F0 = true) (hv : hdK v = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    (n : Nat) {a b : Term} (ha : Ok2 F0 v a) (hb : Ok2 F0 v b) (hne : a ≠ S ⬝ S)
    (u : Term) (l : List Term) : Untouched F0 n (on a (v :: (b ⬝ v) :: u :: l)) := by
  have t0 : TchF F0 v v := .base
  have t1 : TchF F0 v (b ⬝ v) := .app hb t0
  have t2 : TchF F0 v (v ⬝ (b ⬝ v)) := .app .b t1
  have t3 : TchF F0 v (b ⬝ v ⬝ (v ⬝ (b ⬝ v))) := .app t1.ok2 t2
  cases n with
  | zero => exact untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF ha hvI _)
  | succ n =>
    rcases split2 hF0 hv ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact untouched_S (l := l) (untouched_v_on hv hFv hvF (u :: (b ⬝ v ⬝ u) :: l))
    · refine untouched_S (l := u :: l) ?_
      cases n with
      | zero => exact untouched_zero (ok2_head_hasI_false hF0 hF0I hvI hFv hvF hp (t1.hasI_false hF0I hvI) ((v ⬝ (b ⬝ v)) :: u :: l))
      | succ n =>
        rcases split2 hF0 hv hp with rfl | ⟨p1, rfl, hp1⟩ | ⟨p1, p2, rfl, hp1, hp2⟩ | h | ⟨a', h, ha', h2⟩
        · exact absurd rfl hne
        · exact untouched_S (l := u :: l)
            (bad_two_u hF0 hv hF0I hvI hFv hvF n (x := v ⬝ (b ⬝ v)) hp1 (.onV [b ⬝ v])
              (.two hb ⟨[], rfl⟩ ⟨[b ⬝ v], rfl⟩ t0 t2) t2 t3 u l)
        · exact untouched_S (l := (v ⬝ (b ⬝ v)) :: u :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp1 t1 (.app hp2 t1) t2 (u :: l))
        · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h hp (t1.hasI_false hF0I hvI) ((v ⬝ (b ⬝ v)) :: u :: l)
        · exact untouched_in (l := _ :: _ :: u :: l) h (two_two_u hF0 hv hF0I hvI hFv hvF n ha' h2 t1 t2 (u :: l))
    · exact untouched_S (l := (b ⬝ v) :: u :: l) (three_u hF0 hv hF0I hvI hFv hvF n hp t0 (.app hp' t0) t1 (u :: l))
    · exact untouched_K_ok2 hF0 hF0I hvI hFv hvF h ha hvI _
    · exact untouched_in h (two_two_u hF0 hv hF0I hvI hFv hvF n ha' h2 t0 t1 (u :: l))

theorem OkF.to_ok2 {F0 v t : Term} (h : OkF F0 t) : Ok2 F0 v t := by
  induction h with
  | cS => exact .cS
  | F0 => exact .a
  | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- Generalized Theorem C (with arbitrary `NoF0 v` trailing arguments `l`). -/
theorem no_two_ignorer_app_gen {F0 v B : Term}
    (hF0 : hdK F0 = true) (hv : hdK v = true) (hB : hdI B = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0) :
    ∀ (n : Nat) {X T0 B' : Term} {l r : List Term},
      OkF F0 X → PureS T0 → (∀ u ∈ l, NoF0 v u) →
      hasI B' = true → ¬ Hd n (on (X ⬝ T0 ⬝ v ⬝ B) l) (on (F0 ⬝ B') r) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X T0 B' l r hX hT0 hl hB' hrun
    have hXT0 : OkF F0 (X ⬝ T0) := .app hX (.pure hT0)
    have hrun' : Hd n (on (X ⬝ T0) (v :: B :: l)) (on (F0 ⬝ B') r) := hrun
    rcases hd_split_head n (v :: B :: l) hrun' with ⟨W, hW_run, heq⟩ | ⟨k, m, W, hkm, hW_run, hW_nf, hm_run⟩
    · -- All `n` steps stayed inside `X ⬝ T0`
      have hW_okF : OkF F0 W := hXT0.hd hF0 hW_run
      have hf := okF_head_hasI_false hF0 hF0I hW_okF hvI (B :: l) B' r heq.symm
      rw [hf] at hB'; cases hB'
    · -- `X ⬝ T0` reached Whnf `W` in `k` steps, with `m` steps remaining
      have hW_okF : OkF F0 W := hXT0.hd hF0 hW_run
      rcases split2 hF0 hv hW_okF.to_ok2 with rfl | ⟨p, rfl, _⟩ | ⟨p, q, rfl, hp, hq⟩ | hWK | ⟨W', hst, _, _⟩
      · -- W = S: impossible (step? never drops below 2 args, and X ⬝ T0 is an app)
        cases k with
        | zero => cases hW_run
        | succ k' =>
          obtain ⟨t, _, htS, ht_step⟩ := hd_snoc_inv hW_run
          obtain ⟨x, y, z, r', _, heq⟩ := step?_S_inv htS ht_step
          have hlen := congrArg (fun u => (AddrStack.spine u []).length) heq
          simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
          rw [LazyHolder.spine_append x] at hlen
          simp only [List.length_append, List.length_cons] at hlen
          rw [Nat.add_succ] at hlen
          cases hlen
      · -- W = S ⬝ p: must have k = 0, so X = S and p = T0
        cases k with
        | zero =>
          cases hW_run
          have hno : NoF0 v (on (S ⬝ T0 ⬝ v ⬝ B) l) :=
            NoF0.on_list l (.app (.app (.app .cS (.pure hT0)) (.onV [])) (.hdI_inert hB)) hl
          exact (hno.hd hv hm_run).not_on_F0 hF0 hFv hvF (B' :: r) rfl
        | succ k' =>
          obtain ⟨t, _, htS, ht_step⟩ := hd_snoc_inv hW_run
          obtain ⟨x, y, z, r', _, heq⟩ := step?_S_inv htS ht_step
          have hlen := congrArg (fun u => (AddrStack.spine u []).length) heq
          simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
          rw [LazyHolder.spine_append x] at hlen
          simp only [List.length_append, List.length_cons] at hlen
          rw [Nat.add_succ, Nat.add_succ] at hlen
          cases hlen
      · -- W = S ⬝ p ⬝ q
        cases m with
        | zero =>
          have heq := hd_zero_inv hm_run
          have h1 := congrArg hdS heq
          rw [hdS_on, hdS_on] at h1
          have h2 : hdS (F0 ⬝ B') = false := hdS_of_hdK hF0
          rw [h2] at h1; cases h1
        | succ m' =>
          cases hm_run with
          | step hs1 _ hm1 =>
            have hst1 : step? (on (S ⬝ p ⬝ q) (v :: B :: l)) = some (on p (v :: (q ⬝ v) :: B :: l)) :=
              step?_foldl (h := S ⬝ p ⬝ q ⬝ v) (h' := p ⬝ v ⬝ (q ⬝ v)) rfl (B :: l)
            rw [hst1] at hs1; cases hs1
            by_cases hpSS : p = S ⬝ S
            · subst hpSS
              cases k with
              | zero =>
                -- k = 0: X ⬝ T0 = S ⬝ (S ⬝ S) ⬝ T0, so q = T0 is PureS!
                cases hW_run
                have hno : NoF0 v (on (S ⬝ S) (v :: (T0 ⬝ v) :: B :: l)) :=
                  NoF0.on_list (v :: (T0 ⬝ v) :: B :: l) (.app .cS .cS) (fun u hu => by
                    simp only [List.mem_cons] at hu
                    rcases hu with rfl | rfl | rfl | hu'
                    · exact .onV []
                    · exact .app (.pure hT0) (.onV [])
                    · exact .hdI_inert hB
                    · exact hl u hu')
                exact (hno.hd hv hm1).not_on_F0 hF0 hFv hvF (B' :: r) rfl
              | succ k' =>
                -- k = k' + 1: last step of `X ⬝ T0 →* S ⬝ (S ⬝ S) ⬝ q` gives `q = y ⬝ (S ⬝ S)`!
                obtain ⟨t, ht_run, htS, ht_step⟩ := hd_snoc_inv hW_run
                obtain ⟨y, rfl, rfl⟩ := step?_to_S2 htS ht_step
                have ht_okF : OkF F0 (S ⬝ S ⬝ y ⬝ (S ⬝ S)) := hXT0.hd hF0 ht_run
                have hy_okF : OkF F0 y := ((ht_okF.app_inv_hdS hF0 rfl).1.app_inv_hdS hF0 rfl).2
                cases m' with
                | zero =>
                  have heq := hd_zero_inv hm1
                  have h1 := congrArg hdS heq
                  rw [hdS_on, hdS_on] at h1
                  have h2 : hdS (F0 ⬝ B') = false := hdS_of_hdK hF0
                  rw [h2] at h1; cases h1
                | succ m'' =>
                  cases hm1 with
                  | step hs2 _ hm2 =>
                    have hst2 : step? (on (S ⬝ S) (v :: (y ⬝ (S ⬝ S) ⬝ v) :: B :: l)) =
                        some (on (S ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ (v ⬝ (y ⬝ (S ⬝ S) ⬝ v))) (B :: l)) :=
                      step?_foldl (h := S ⬝ S ⬝ v ⬝ (y ⬝ (S ⬝ S) ⬝ v))
                        (h' := S ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ (v ⬝ (y ⬝ (S ⬝ S) ⬝ v))) rfl (B :: l)
                    rw [hst2] at hs2; cases hs2
                    cases m'' with
                    | zero =>
                      have heq := hd_zero_inv hm2
                      have h1 := congrArg hdS heq
                      rw [hdS_on, hdS_on] at h1
                      have h2 : hdS (F0 ⬝ B') = false := hdS_of_hdK hF0
                      rw [h2] at h1; cases h1
                    | succ m''' =>
                      cases hm2 with
                      | step hs3 _ hm3 =>
                        have hst3 : step? (on (S ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ (v ⬝ (y ⬝ (S ⬝ S) ⬝ v))) (B :: l)) =
                            some (on (y ⬝ (S ⬝ S) ⬝ v ⬝ B) ((v ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ B) :: l)) :=
                          step?_foldl
                            (h := S ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ (v ⬝ (y ⬝ (S ⬝ S) ⬝ v)) ⬝ B)
                            (h' := y ⬝ (S ⬝ S) ⬝ v ⬝ B ⬝ (v ⬝ (y ⬝ (S ⬝ S) ⬝ v) ⬝ B)) rfl l
                        rw [hst3] at hs3; cases hs3
                        refine ih m''' (by omega) hy_okF (.app .S .S) ?_ hB' hm3
                        intro u hu
                        rcases List.mem_cons.mp hu with rfl | hu'
                        · exact .onV [y ⬝ (S ⬝ S) ⬝ v, B]
                        · exact hl u hu'
            · have hf := after_v_u hF0 hv hF0I hvI hFv hvF m' hp hq hpSS B l _ B' r hm1 rfl
              rw [hf] at hB'; cases hB'
      · -- hdK W = true
        obtain ⟨_, heq⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK hWK) hm_run
        have hf := okF_head_hasI_false hF0 hF0I hW_okF hvI (B :: l) B' r heq.symm
        rw [hf] at hB'; cases hB'
      · -- step? W = some W': contradicts hW_nf
        rw [hW_nf] at hst; cases hst

/-- **Theorem C (`no_two_ignorer_app`)**: No 2-ignorer from `X ⬝ T0`. -/
theorem no_two_ignorer_app {X T0 F0 v B B' : Term} {l : List Term} {n : Nat}
    (hF0 : hdK F0 = true) (hv : hdK v = true) (hB : hdI B = true)
    (hF0I : hasI F0 = false) (hvI : hasI v = false)
    (hFv : ∀ r, on F0 r ≠ v) (hvF : ∀ r, on v r ≠ F0)
    (hX : OkF F0 X) (hT0 : PureS T0) (hB' : hasI B' = true) :
    ¬ Hd n (X ⬝ T0 ⬝ v ⬝ B) (on (F0 ⬝ B') l) :=
  no_two_ignorer_app_gen hF0 hv hB hF0I hvI hFv hvF n (l := []) (r := l) hX hT0 (fun _ h => nomatch h) hB'

/-! ## Theorem D: Full `Q ⬝ T ⬝ B` 2-Branch Live-Data Obstruction (m = 0, 1, 2, ≥ 3) -/

/-- No `S`-headed step produces an atom (`S`, `K`, or `I`). -/
theorem hd_succ_not_atom {n : Nat} {t a : Term}
    (ha : a = .S ∨ a = .K ∨ a = .I) : ¬ Hd (n + 1) t a := by
  intro h
  obtain ⟨b, _, hbS, hst⟩ := hd_snoc_inv h
  obtain ⟨x, y, z, r, _, heq⟩ := step?_S_inv hbS hst
  have hlen := congrArg (fun u => (AddrStack.spine u []).length) heq
  simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
  rw [LazyHolder.spine_append x] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  rcases ha with rfl | rfl | rfl <;> simp [AddrStack.spine] at hlen

/-- No `S`-headed step produces a 1-argument application `a ⬝ u1` of an atom `a`. -/
theorem hd_succ_not_one_arg_atom {n : Nat} {t a u1 : Term}
    (ha : a = .S ∨ a = .K ∨ a = .I) : ¬ Hd (n + 1) t (a ⬝ u1) := by
  intro h
  obtain ⟨b, _, hbS, hst⟩ := hd_snoc_inv h
  obtain ⟨x, y, z, r, _, heq⟩ := step?_S_inv hbS hst
  have hlen := congrArg (fun u => (AddrStack.spine u []).length) heq
  simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
  rw [LazyHolder.spine_append x] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  rcases ha with rfl | rfl | rfl <;> simp [AddrStack.spine] at hlen <;> omega

/-- Any `S`-head run of ≥ 1 step reaching a 2-argument application `a ⬝ u1 ⬝ u2` of an atom `a`
forces `u2 = q ⬝ u1` for some `q`. -/
theorem hd_succ_two_arg_atom {n : Nat} {t a u1 u2 : Term}
    (ha : a = .S ∨ a = .K ∨ a = .I) (h : Hd (n + 1) t (a ⬝ u1 ⬝ u2)) :
    ∃ q, u2 = q ⬝ u1 := by
  obtain ⟨b, _, hbS, hst⟩ := hd_snoc_inv h
  obtain ⟨x, y, z, r, _, heq⟩ := step?_S_inv hbS hst
  cases r with
  | nil =>
    simp only [on, List.foldl_nil] at heq
    have h1 := (Term.app.inj heq).1
    have h2 := (Term.app.inj heq).2
    have hz : u1 = z := (Term.app.inj h1).2
    exact ⟨y, by rw [h2, hz]⟩
  | cons r0 r' =>
    have hlen := congrArg (fun u => (AddrStack.spine u []).length) heq
    simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil] at hlen
    rw [LazyHolder.spine_append x] at hlen
    simp only [List.length_append, List.length_cons] at hlen
    rcases ha with rfl | rfl | rfl <;> (
      simp only [AddrStack.spine, List.length_cons, List.length_nil] at hlen
      rw [Nat.add_succ, Nat.add_succ, Nat.add_succ] at hlen
      cases hlen)

/-- `TchAny t`: `t` is built by applying `Ok` functions to an inert `hdK` base term. -/
inductive TchAny : Term → Prop
  | base {t : Term} : hdK t = true → TchAny t
  | app {g x : Term} : Ok g → TchAny x → TchAny (g ⬝ x)

theorem TchAny.ok : ∀ {t : Term}, TchAny t → Ok t
  | _, .base h => .inert h
  | _, .app hg hx => .app hg hx.ok

theorem hd_on_list {l : List Term} : ∀ {n : Nat} {a b : Term}, Hd n a b → Hd n (on a l) (on b l)
  | _, _, _, .refl _ => .refl _
  | _, _, _, .step hs hS h1 => .step (step?_foldl hs l) (by rw [hdS_on]; exact hS) (hd_on_list h1)

/-- **Three `TchAny` items protect the tail**: any `Hd` run on `on a (x :: y :: w :: l)`
never consumes `l`; the exact same `n` steps run on `on a [x, y, w]`. -/
theorem three_any_tail_free : ∀ (n : Nat) {a x y w s : Term} (l : List Term),
    Ok a → TchAny x → TchAny y → TchAny w →
    Hd n (on a (x :: y :: w :: l)) s →
    ∃ s0, Hd n (on a [x, y, w]) s0 ∧ s = on s0 l
  | 0, a, x, y, w, s, l, _, _, _, _, h => by
    cases h
    exact ⟨on a [x, y, w], .refl _, by simp only [on, List.foldl_cons, List.foldl_nil]⟩
  | n + 1, a, x, y, w, s, l, ha, hx, hy, hw, h => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | hK | ⟨a', hst, ha', _⟩
    · -- a = S
      cases h with
      | step hs hS h1 =>
        have hstep : step? (on S (x :: y :: w :: l)) = some (on (x ⬝ w ⬝ (y ⬝ w)) l) :=
          step?_foldl (h := S ⬝ x ⬝ y ⬝ w) (h' := x ⬝ w ⬝ (y ⬝ w)) rfl l
        rw [hstep] at hs; cases hs
        cases hx with
        | base hKx =>
          obtain ⟨hn0, rfl⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK (t := x ⬝ w ⬝ (y ⬝ w)) hKx) h1
          subst hn0
          exact ⟨x ⬝ w ⬝ (y ⬝ w),
            .step (step?_foldl (h := S ⬝ x ⬝ y ⬝ w) (h' := x ⬝ w ⬝ (y ⬝ w)) rfl []) rfl (.refl _),
            rfl⟩
        | app hg hx' =>
          obtain ⟨s0, h0, heq⟩ := three_any_tail_free n l hg hx' hw (.app hy.ok hw) h1
          exact ⟨s0, .step (step?_foldl (h := S ⬝ _ ⬝ y ⬝ w) (h' := _ ⬝ w ⬝ (y ⬝ w)) rfl []) rfl h0, heq⟩
    · -- a = S ⬝ p
      cases h with
      | step hs _ h1 =>
        have hstep : step? (on (S ⬝ p) (x :: y :: w :: l)) = some (on p (y :: (x ⬝ y) :: w :: l)) :=
          step?_foldl (h := S ⬝ p ⬝ x ⬝ y) (h' := p ⬝ y ⬝ (x ⬝ y)) rfl (w :: l)
        rw [hstep] at hs; cases hs
        obtain ⟨s0, h0, heq⟩ := three_any_tail_free n l hp hy (.app hx.ok hy) hw h1
        exact ⟨s0, .step (step?_foldl (h := S ⬝ p ⬝ x ⬝ y) (h' := p ⬝ y ⬝ (x ⬝ y)) rfl [w]) rfl h0, heq⟩
    · -- a = S ⬝ p ⬝ p'
      cases h with
      | step hs _ h1 =>
        have hstep : step? (on (S ⬝ p ⬝ p') (x :: y :: w :: l)) = some (on p (x :: (p' ⬝ x) :: y :: w :: l)) :=
          step?_foldl (h := S ⬝ p ⬝ p' ⬝ x) (h' := p ⬝ x ⬝ (p' ⬝ x)) rfl (y :: w :: l)
        rw [hstep] at hs; cases hs
        obtain ⟨s0, h0, heq⟩ := three_any_tail_free n (w :: l) hp hx (.app hp' hx) hy h1
        refine ⟨s0 ⬝ w, ?_, ?_⟩
        · have h0' : Hd n (on (on p [x, p' ⬝ x, y]) [w]) (on s0 [w]) := by
            have := hd_on_list (l := [w]) h0
            simpa only [on_append] using this
          exact .step (step?_foldl (h := S ⬝ p ⬝ p' ⬝ x) (h' := p ⬝ x ⬝ (p' ⬝ x)) rfl [y, w]) rfl h0'
        · simpa only [on, List.foldl_cons] using heq
    · -- hdK a = true
      obtain ⟨h0, _⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK hK) h
      cases h0
    · -- step? a = some a'
      cases h with
      | step hs hS h1 =>
        have hstep : step? (on a (x :: y :: w :: l)) = some (on a' (x :: y :: w :: l)) :=
          step?_foldl hst (x :: y :: w :: l)
        rw [hstep] at hs; cases hs
        have hSa : hdS a = true := by rw [← hdS_on (x :: y :: w :: l) a]; exact hS
        obtain ⟨s0, h0, heq⟩ := three_any_tail_free n l ha' hx hy hw h1
        exact ⟨s0, .step (step?_foldl hst [x, y, w]) (by rw [hdS_on]; exact hSa) h0, heq⟩

theorem hasI_hd : ∀ {n : Nat} {t s : Term}, hasI t = false → Hd n t s → hasI s = false
  | _, _, _, ht, .refl _ => ht
  | _, _, _, ht, .step hs _ h1 => hasI_hd (hasI_step ht hs) h1

/-- **Theorem D (m = 2 branch, `T1 = S ⬝ S` killed by Theorem C)**:
For `u2 = X ⬝ (S ⬝ S) ⬝ F0` (the form forced by `hd_succ_two_arg_atom`), `S ⬝ S` cannot route `B` to `F1`. -/
theorem no_two_branch_m2_SS {X F0 F1 B B' : Term} {l : List Term} {n : Nat}
    (hF0 : hdK F0 = true) (hF1 : hdK F1 = true) (hB : hdI B = true)
    (hF0I : hasI F0 = false) (hF1I : hasI F1 = false)
    (h01 : ∀ r, on F0 r ≠ F1) (h10 : ∀ r, on F1 r ≠ F0)
    (hX : OkF F1 X) (hB' : hasI B' = true) :
    ¬ Hd n (S ⬝ S ⬝ F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ B) (on (F1 ⬝ B') l) := by
  intro hrun
  cases n with
  | zero =>
    have heq := hd_zero_inv hrun
    have h1 := congrArg hdS heq
    rw [hdS_on] at h1
    have h2 : hdS (F1 ⬝ B') = false := hdS_of_hdK hF1
    rw [h2] at h1; cases h1
  | succ n1 =>
    cases hrun with
    | step hs1 _ h1 =>
      have hst1 : step? (S ⬝ S ⬝ F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ B) =
          some (S ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ (F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0)) ⬝ B) :=
        step?_foldl (h := S ⬝ S ⬝ F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0))
          (h' := S ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ (F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0))) rfl [B]
      rw [hst1] at hs1; cases hs1
      cases n1 with
      | zero =>
        have heq := hd_zero_inv h1
        have h1' := congrArg hdS heq
        rw [hdS_on] at h1'
        have h2 : hdS (F1 ⬝ B') = false := hdS_of_hdK hF1
        rw [h2] at h1'; cases h1'
      | succ n2 =>
        cases h1 with
        | step hs2 _ h2 =>
          have hst2 : step? (S ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ (F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0)) ⬝ B) =
              some (on (X ⬝ (S ⬝ S) ⬝ F0 ⬝ B) [F0 ⬝ (X ⬝ (S ⬝ S) ⬝ F0) ⬝ B]) := rfl
          rw [hst2] at hs2; cases hs2
          refine no_two_ignorer_app_gen hF1 hF0 hB hF1I hF0I h10 h01 n2 hX (.app .S .S) ?_ hB' h2
          intro u hu
          rw [List.mem_singleton.mp hu]
          exact .onV [X ⬝ (S ⬝ S) ⬝ F0, B]

/-- **Theorem D (m ≥ 3 branch)**: Any `PureS T` applied to 3 inert `hasI = false` arguments
followed by `r ++ [B]` never delivers `B` (or any `hasI = true` term) as Arg 0 of any inert `F`
with spine length ≤ 1 (e.g., `K`, `K ⬝ S`, `K ⬝ (S ⬝ S)`). -/
theorem no_two_branch_m3 {T u1 u2 u3 F B B' : Term} {r l : List Term} {n : Nat}
    (hT : PureS T)
    (hu1 : hdK u1 = true) (hu2 : hdK u2 = true) (hu3 : hdK u3 = true)
    (hu1I : hasI u1 = false) (hu2I : hasI u2 = false) (hu3I : hasI u3 = false)
    (hF : hdK F = true) (hFlen : (AddrStack.spine F []).length ≤ 1) (hB' : hasI B' = true) :
    ¬ Hd n (on T (u1 :: u2 :: u3 :: (r ++ [B]))) (on (F ⬝ B') l) := by
  intro hrun
  obtain ⟨s0, h0, heq⟩ := three_any_tail_free n (r ++ [B]) (.pure hT) (.base hu1) (.base hu2) (.base hu3) hrun
  have hs0I : hasI s0 = false :=
    hasI_hd (hasI_on [u1, u2, u3] T (hasI_of_pure hT) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)) h0
  cases n with
  | zero =>
    cases h0
    have h1 := congrArg hdS heq
    rw [hdS_on, hdS_on, hdS_on] at h1
    have hST : hdS T = true := by
      obtain ⟨lT, rfl, _⟩ := pure_decomp hT; rw [hdS_on]; rfl
    have hSF : hdS (F ⬝ B') = false := hdS_of_hdK hF
    rw [hST, hSF] at h1; cases h1
  | succ n' =>
    obtain ⟨b, _, hbS, hst⟩ := hd_snoc_inv h0
    obtain ⟨x, y, z, r', _, hs0eq⟩ := step?_S_inv hbS hst
    have hs0len : 2 ≤ (AddrStack.spine s0 []).length := by
      rw [hs0eq]
      simp only [AddrStack.spine_on, AddrStack.spine, List.append_nil]
      rw [LazyHolder.spine_append x]
      simp only [List.length_append, List.length_cons]
      omega
    have heq' : on s0 (r ++ [B]) = on F (B' :: l) := heq.symm
    rcases on_eq_prefix heq' with ⟨ext, hext⟩ | ⟨ext, hext⟩
    · have hlen := congrArg (fun u => (AddrStack.spine u []).length) hext
      simp only [AddrStack.spine_on, List.append_nil] at hlen
      rw [LazyHolder.spine_append s0 ext, List.length_append] at hlen
      omega
    · cases ext with
      | nil =>
        simp only [on, List.foldl_nil] at hext
        rw [← hext] at hs0len
        omega
      | cons a0 ext' =>
        have hFext : on F (a0 :: ext') = s0 := hext
        rw [← hFext, ← on_append] at heq'
        have hlist := on_cancel_left heq'
        have ha0 : a0 = B' := (List.cons.inj hlist).1
        have ha0I : hasI a0 = false := by
          have := hasI_on_inv (a0 :: ext') F (by rw [hFext]; exact hs0I)
          exact this.2 a0 (List.mem_cons_self ..)
        rw [ha0, hB'] at ha0I; cases ha0I

/-! ## Theorem E: Sharp 3-Channel Obstruction on `V ⬝ (hl A B) ⬝ b` -/

def T3_o : Term := S ⬝ (S ⬝ (S ⬝ S))
def cv_o (w : Term) : Term := S ⬝ (T3_o ⬝ w)
def nn_o (u : Term) : Term := S ⬝ S ⬝ u
def hl_o (y X : Term) : Term := S ⬝ (T3_o ⬝ y) ⬝ X
def vb_o (X : Term) : Term := T3_o ⬝ (S ⬝ (S ⬝ (T3_o ⬝ S) ⬝ X))
def vk_o (Q h : Term) : Term := vb_o (S ⬝ S ⬝ Q ⬝ (T3_o ⬝ h))

theorem hl_o_step (A X b : Term) :
    Hd 5 (hl_o A X ⬝ b) (on b [A ⬝ b, X ⬝ b, A ⬝ b ⬝ (b ⬝ (A ⬝ b)) ⬝ (X ⬝ b)]) :=
  .of_runH rfl

theorem nn_o_hl_step (u A X b : Term) :
    Hd 7 (nn_o u ⬝ hl_o A X ⬝ b)
      (on b [A ⬝ b, X ⬝ b, A ⬝ b ⬝ (b ⬝ (A ⬝ b)) ⬝ (X ⬝ b), u ⬝ hl_o A X ⬝ b]) :=
  .of_runH rfl

theorem cv_o_hl_step (w A X b : Term) :
    Hd 5 (cv_o w ⬝ hl_o A X ⬝ b)
      (on b [w ⬝ b, hl_o A X ⬝ b, w ⬝ b ⬝ (b ⬝ (w ⬝ b)) ⬝ (hl_o A X ⬝ b)]) :=
  .of_runH rfl

/-- Determinism of `Hd` to a `K`-headed normal form. -/
theorem hd_det_K : ∀ {k n : Nat} {t s s' : Term},
    Hd k t s → Hd n t s' → hdK s = true → hdK s' = true → s = s'
  | 0, _, _, _, _, .refl _, hn, hs, _ => by
    obtain ⟨_, rfl⟩ := hd_inert (hdS_of_hdK hs) hn; rfl
  | _ + 1, 0, _, _, _, hk, .refl _, _, hs' => by
    obtain ⟨h0, _⟩ := hd_inert (hdS_of_hdK hs') hk; cases h0
  | _ + 1, _ + 1, _, _, _, .step h1 _ hk, .step h2 _ hn, hs, hs' => by
    rw [h1] at h2; cases h2
    exact hd_det_K hk hn hs hs'

/-- Drop a prefix of `k` steps from a longer `Hd` run to a `K`-headed normal form. -/
theorem hd_drop_prefix : ∀ {k n : Nat} {t s s' : Term},
    Hd k t s → Hd n t s' → hdK s' = true → ∃ m, k + m = n ∧ Hd m s s'
  | 0, n, _, _, _, .refl _, hn, _ => ⟨n, Nat.zero_add n, hn⟩
  | k + 1, 0, _, _, _, .step _ hS _, .refl _, hs' => by
    rw [hdS_of_hdK hs'] at hS; cases hS
  | k + 1, n + 1, _, _, _, .step h1 _ hk, .step h2 _ hn, hs' => by
    rw [h1] at h2; cases h2
    obtain ⟨m, hm, hrun⟩ := hd_drop_prefix hk hn hs'
    exact ⟨m, by omega, hrun⟩

/-- Transitivity of `Hd`. -/
theorem hd_trans : ∀ {k m : Nat} {a b c : Term}, Hd k a b → Hd m b c → Hd (k + m) a c
  | 0, m, _, _, _, .refl _, hm => by simpa using hm
  | k + 1, m, _, _, _, .step h1 hS hk, hm => by
    have := hd_trans hk hm
    rw [Nat.succ_add]
    exact .step h1 hS this

/-- Simultaneous substitution for the two inert placeholders `I ⬝ S` and `I ⬝ (S ⬝ S)`. -/
def subst2 (v1 v2 : Term) : Term → Term
  | .app .I .S => v1
  | .app .I (.app .S .S) => v2
  | .app f x => .app (subst2 v1 v2 f) (subst2 v1 v2 x)
  | t => t

theorem subst2_of_hasI_false (v1 v2 : Term) : ∀ {t : Term}, hasI t = false → subst2 v1 v2 t = t
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, h => by cases h
  | .app f x, h => by
    have h' : (hasI f || hasI x) = false := h
    rw [Bool.or_eq_false_iff] at h'
    cases f with
    | I => cases h'.1
    | S | K | app _ _ =>
      show Term.app (subst2 v1 v2 _) (subst2 v1 v2 x) = _
      rw [subst2_of_hasI_false v1 v2 h'.1, subst2_of_hasI_false v1 v2 h'.2]

theorem subst2_on (v1 v2 : Term) : ∀ (l : List Term) (t : Term),
    t ≠ .I → subst2 v1 v2 (on t l) = on (subst2 v1 v2 t) (l.map (subst2 v1 v2))
  | [], _, _ => rfl
  | a :: l, t, ht => by
    have hta : subst2 v1 v2 (t ⬝ a) = subst2 v1 v2 t ⬝ subst2 v1 v2 a := by
      cases t with
      | I => exact absurd rfl ht
      | S | K | app _ _ => rfl
    have hne : t ⬝ a ≠ .I := fun h => by cases h
    simpa only [on, List.foldl_cons, List.map_cons, hta] using subst2_on v1 v2 l (t ⬝ a) hne

theorem hdS_subst2 (v1 v2 : Term) {t : Term} : hdS t = true → hdS (subst2 v1 v2 t) = true := by
  induction t with
  | S => intro _; rfl
  | K => intro h; cases h
  | I => intro h; cases h
  | app f x ihf _ =>
    intro h
    cases f with
    | I => cases h
    | S | K | app _ _ => exact ihf h

/-- Terms built from `S`, `B`, `C`, and the two placeholders `I ⬝ S` and `I ⬝ (S ⬝ S)`. -/
inductive OkPh2 (B C : Term) : Term → Prop
  | cS : OkPh2 B C S
  | cB : OkPh2 B C B
  | cC : OkPh2 B C C
  | ph1 : OkPh2 B C (I ⬝ S)
  | ph2 : OkPh2 B C (I ⬝ (S ⬝ S))
  | app {f x : Term} : OkPh2 B C f → OkPh2 B C x → OkPh2 B C (f ⬝ x)

theorem OkPh2.ne_I {B C : Term} (hB : hdK B = true) (hC : hdK C = true) :
    ∀ {t : Term}, OkPh2 B C t → t ≠ .I
  | _, .cS, h => by cases h
  | _, .cB, h => by subst h; cases hB
  | _, .cC, h => by subst h; cases hC
  | _, .ph1, h => by cases h
  | _, .ph2, h => by cases h
  | _, .app _ _, h => by cases h

theorem OkPh2.of_ok2 {B C : Term} : ∀ {t : Term}, Ok2 B C t → OkPh2 B C t
  | _, .cS => .cS
  | _, .a => .cB
  | _, .b => .cC
  | _, .app hf hx => .app (OkPh2.of_ok2 hf) (OkPh2.of_ok2 hx)

theorem OkPh2.step {B C : Term} (hB : hdK B = true) (hC : hdK C = true) :
    ∀ {t t' : Term}, OkPh2 B C t → hdS t = true → step? t = some t' → OkPh2 B C t' := by
  intro t
  induction t with
  | S | K | I => intro _ _ _ h; simp [step?] at h
  | app f x ihf _ =>
    intro t' h hS hs
    cases h with
    | cB => rw [hdS_of_hdK hB] at hS; cases hS
    | cC => rw [hdS_of_hdK hC] at hS; cases hS
    | ph1 => cases hS
    | ph2 => cases hS
    | app hf hx =>
      simp only [step?] at hs
      split at hs
      · rename_i f' hf'
        cases hs
        exact .app (ihf hf hS hf') hx
      · cases f with
        | S | K => simp at hs
        | I => cases hS
        | app f1 f2 =>
          cases f1 with
          | S | I => simp at hs
          | K => cases hS
          | app f11 f12 =>
            cases f11 with
            | S =>
              cases hs
              cases hf with
              | cB => cases hB
              | cC => cases hC
              | app hf1 hf2 =>
                cases hf1 with
                | cB => cases hB
                | cC => cases hC
                | app _ hf12 => exact .app (.app hf12 hx) (.app hf2 hx)
            | K | I | app _ _ => simp at hs

theorem OkPh2.hd {B C : Term} (hB : hdK B = true) (hC : hdK C = true) :
    ∀ {n : Nat} {t s : Term}, OkPh2 B C t → Hd n t s → OkPh2 B C s
  | _, _, _, ht, .refl _ => ht
  | _, _, _, ht, .step hs hS h1 => OkPh2.hd hB hC (ht.step hB hC hS hs) h1

theorem OkPh2.on_inv {B C : Term} (hB : hdK B = true) (hC : hdK C = true) :
    ∀ (l : List Term) {t : Term}, OkPh2 B C (on t l) → hdS t = true →
      OkPh2 B C t ∧ ∀ x ∈ l, OkPh2 B C x
  | [], _, ht, _ => ⟨ht, fun _ h => nomatch h⟩
  | a :: l, t, h, hS => by
    have ⟨h1, h2⟩ := OkPh2.on_inv hB hC l (t := t ⬝ a) h hS
    cases h1 with
    | cB => have : hdK t = true := hB; rw [hdS_of_hdK this] at hS; cases hS
    | cC => have : hdK t = true := hC; rw [hdS_of_hdK this] at hS; cases hS
    | ph1 => cases hS
    | ph2 => cases hS
    | app hf ha =>
      refine ⟨hf, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact h2 x hx'

theorem step?_subst2 {B C : Term} (hB : hdK B = true) (hC : hdK C = true)
    (v1 v2 : Term) {t t' : Term} (ht : OkPh2 B C t) (hS : hdS t = true) (hs : step? t = some t') :
    step? (subst2 v1 v2 t) = some (subst2 v1 v2 t') := by
  obtain ⟨x, y, z, r, rfl, rfl⟩ := step?_S_inv hS hs
  have ⟨_, hall⟩ := OkPh2.on_inv hB hC (x :: y :: z :: r) ht rfl
  have hxne : x ≠ .I := (hall x (by simp)).ne_I hB hC
  have hyne : y ≠ .I := (hall y (by simp)).ne_I hB hC
  have h1 : subst2 v1 v2 (on S (x :: y :: z :: r)) =
      on S (subst2 v1 v2 x :: subst2 v1 v2 y :: subst2 v1 v2 z :: r.map (subst2 v1 v2)) := by
    simpa only [subst2, List.map_cons] using subst2_on v1 v2 (x :: y :: z :: r) S (fun h => by cases h)
  have hxz : subst2 v1 v2 (x ⬝ z) = subst2 v1 v2 x ⬝ subst2 v1 v2 z := by
    cases x with | I => exact absurd rfl hxne | S | K | app _ _ => rfl
  have hyz : subst2 v1 v2 (y ⬝ z) = subst2 v1 v2 y ⬝ subst2 v1 v2 z := by
    cases y with | I => exact absurd rfl hyne | S | K | app _ _ => rfl
  have h2 : subst2 v1 v2 (on (x ⬝ z ⬝ (y ⬝ z)) r) =
      on (subst2 v1 v2 x ⬝ subst2 v1 v2 z ⬝ (subst2 v1 v2 y ⬝ subst2 v1 v2 z)) (r.map (subst2 v1 v2)) := by
    have hne : x ⬝ z ⬝ (y ⬝ z) ≠ .I := fun h => by cases h
    rw [subst2_on v1 v2 r (x ⬝ z ⬝ (y ⬝ z)) hne]
    show on (subst2 v1 v2 (x ⬝ z) ⬝ subst2 v1 v2 (y ⬝ z)) _ = _
    rw [hxz, hyz]
  rw [h1, h2, step?_on_S]

theorem hd_subst2 {B C : Term} (hB : hdK B = true) (hC : hdK C = true)
    (v1 v2 : Term) : ∀ {n : Nat} {t s : Term},
    OkPh2 B C t → Hd n t s → Hd n (subst2 v1 v2 t) (subst2 v1 v2 s)
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, ht, .step hs hS h1 =>
    .step (step?_subst2 hB hC v1 v2 ht hS hs) (hdS_subst2 v1 v2 hS)
      (hd_subst2 hB hC v1 v2 (ht.step hB hC hS hs) h1)

/-- Head decomposition of any `OkPh2 B C` term when `hdS = false`. -/
theorem OkPh2.head_decomp {B C : Term} : ∀ {t : Term}, OkPh2 B C t → hdS t = false →
    (∃ l, t = on (I ⬝ S) l) ∨ (∃ l, t = on (I ⬝ (S ⬝ S)) l) ∨
    (∃ l, t = on B l) ∨ (∃ l, t = on C l)
  | _, .cS, h => by cases h
  | _, .cB, _ => .inr (.inr (.inl ⟨[], rfl⟩))
  | _, .cC, _ => .inr (.inr (.inr ⟨[], rfl⟩))
  | _, .ph1, _ => .inl ⟨[], rfl⟩
  | _, .ph2, _ => .inr (.inl ⟨[], rfl⟩)
  | _, .app hf hx, h => by
    rcases hf.head_decomp h with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact .inl ⟨l ++ [_], by rw [on_snoc]⟩
    · exact .inr (.inl ⟨l ++ [_], by rw [on_snoc]⟩)
    · exact .inr (.inr (.inl ⟨l ++ [_], by rw [on_snoc]⟩))
    · exact .inr (.inr (.inr ⟨l ++ [_], by rw [on_snoc]⟩))

/-- Run a term for at most `n` `S`-steps until either `n` steps are taken or it stops (`hdS = false` or `step? = none`). -/
theorem hd_run_until : ∀ (n : Nat) (t : Term),
    (∃ s, Hd n t s) ∨ (∃ k s, k < n ∧ Hd k t s ∧ (hdS s = false ∨ step? s = none))
  | 0, t => .inl ⟨t, .refl t⟩
  | n + 1, t => by
    cases hS : hdS t with
    | false => exact .inr ⟨0, t, Nat.zero_lt_succ n, .refl t, .inl hS⟩
    | true =>
      cases hst : step? t with
      | none => exact .inr ⟨0, t, Nat.zero_lt_succ n, .refl t, .inr hst⟩
      | some t1 =>
        rcases hd_run_until n t1 with ⟨s, hs⟩ | ⟨k, s, hkn, hs, hstop⟩
        · exact .inl ⟨s, .step hst hS hs⟩
        · exact .inr ⟨k + 1, s, Nat.succ_lt_succ hkn, .step hst hS hs, hstop⟩

/-- **Theorem E (`three_channel_hl_obstruction`)**:
No `b` built from `S, B, C` (`Ok2 B C b`) can route both
`nn u ⬝ (hl A B) ⬝ b →* on B l2` and `cv w ⬝ (hl A B) ⬝ b →* on C l3` for inert `A, B, C, w`
where `B, C` are prefix-incomparable and `w` is prefix-incomparable with `C`. -/
theorem three_channel_hl_obstruction {A B C u w b : Term} {l2 l3 : List Term} {n2 n3 : Nat}
    (hA : hdK A = true) (hB : hdK B = true) (hC : hdK C = true) (hw : hdK w = true)
    (hBI : hasI B = false) (hCI : hasI C = false) (hb : Ok2 B C b)
    (hBC : ∀ r, on B r ≠ C) (hCB : ∀ r, on C r ≠ B)
    (hwC : ∀ r, on w r ≠ C) (hCw : ∀ r, on C r ≠ w) :
    ¬ (Hd n2 (nn_o u ⬝ hl_o A B ⬝ b) (on B l2) ∧ Hd n3 (cv_o w ⬝ hl_o A B ⬝ b) (on C l3)) := by
  rintro ⟨hrun2, hrun3⟩
  have hbI : hasI b = false := hb.hasI_false hBI hCI
  have hOk_b : Ok b := by
    have : ∀ t, Ok2 B C t → Ok t := by
      intro t ht; induction ht with
      | cS => exact .S
      | a => exact .inert hB
      | b => exact .inert hC
      | app _ _ ih1 ih2 => exact .app ih1 ih2
    exact this b hb
  -- Step 1: Drop the 7-step prefix of `nn u` and apply `three_any_tail_free`!
  obtain ⟨m2, hm2, h2⟩ := hd_drop_prefix (nn_o_hl_step u A B b) hrun2 (by rw [hdK_on]; exact hB)
  obtain ⟨s0, hs0_run, hs0_eq⟩ := three_any_tail_free m2 [u ⬝ hl_o A B ⬝ b] hOk_b
    (.base (t := A ⬝ b) hA) (.base (t := B ⬝ b) hB)
    (.base (t := A ⬝ b ⬝ (b ⬝ (A ⬝ b)) ⬝ (B ⬝ b)) hA) h2
  have hs0_K : hdK s0 = true := by
    have := congrArg hdK hs0_eq
    rw [hdK_on, hdK_on, hB] at this
    exact this.symm
  -- Step 2: Drop the 5-step prefix of `cv w`!
  obtain ⟨m3, hm3, h3⟩ := hd_drop_prefix (cv_o_hl_step w A B b) hrun3 (by rw [hdK_on]; exact hC)
  -- Step 3: Run the abstract template `t_abs` with placeholders `I ⬝ S` and `I ⬝ (S ⬝ S)`!
  let t_abs : Term := on b [I ⬝ S, I ⬝ (S ⬝ S), (I ⬝ S) ⬝ (b ⬝ (I ⬝ S)) ⬝ (I ⬝ (S ⬝ S))]
  have hOkPh_abs : OkPh2 B C t_abs :=
    .app (.app (.app (OkPh2.of_ok2 hb) .ph1) .ph2)
      (.app (.app .ph1 (.app (OkPh2.of_ok2 hb) .ph1)) .ph2)
  have hb_neI : b ≠ .I := fun h => by subst h; cases hbI
  have hsub_gen : ∀ v1 v2, subst2 v1 v2 t_abs = on b [v1, v2, v1 ⬝ (b ⬝ v1) ⬝ v2] := by
    intro v1 v2
    have h1 := subst2_on v1 v2 [I ⬝ S, I ⬝ (S ⬝ S), (I ⬝ S) ⬝ (b ⬝ (I ⬝ S)) ⬝ (I ⬝ (S ⬝ S))] b hb_neI
    rw [subst2_of_hasI_false v1 v2 hbI] at h1
    have h2 : subst2 v1 v2 (b ⬝ (I ⬝ S)) = b ⬝ v1 := by
      have := subst2_on v1 v2 [I ⬝ S] b hb_neI
      rw [subst2_of_hasI_false v1 v2 hbI] at this
      exact this
    have h3' : subst2 v1 v2 ((I ⬝ S) ⬝ (b ⬝ (I ⬝ S)) ⬝ (I ⬝ (S ⬝ S))) = v1 ⬝ (b ⬝ v1) ⬝ v2 := by
      show Term.app (Term.app v1 (subst2 v1 v2 (b ⬝ (I ⬝ S)))) v2 = _
      rw [h2]
    simpa only [t_abs, List.map_cons, List.map_nil, subst2, h3', subst2_of_hasI_false v1 v2 hbI] using h1
  have hsub_cv := hsub_gen (w ⬝ b) (hl_o A B ⬝ b)
  have hsub_nn := hsub_gen (A ⬝ b) (B ⬝ b)
  -- Helper: finish contradiction from `Hd k t_abs s_abs` when `hdS s_abs = false`
  have hkill_inert : ∀ (k : Nat) (s_abs : Term), k ≤ m3 → Hd k t_abs s_abs → hdS s_abs = false → False := by
    intro k s_abs _ hk hS_false
    have hcv_k : Hd k (on b [w ⬝ b, hl_o A B ⬝ b, w ⬝ b ⬝ (b ⬝ (w ⬝ b)) ⬝ (hl_o A B ⬝ b)])
        (subst2 (w ⬝ b) (hl_o A B ⬝ b) s_abs) := by
      rw [← hsub_cv]; exact hd_subst2 hB hC _ _ hOkPh_abs hk
    obtain ⟨rem, _, hrem⟩ := hd_drop_prefix hcv_k h3 (by rw [hdK_on]; exact hC)
    rcases (hOkPh_abs.hd hB hC hk).head_decomp hS_false with ⟨ly, rfl⟩ | ⟨ly, rfl⟩ | ⟨ly, rfl⟩ | ⟨ly, rfl⟩
    · -- `s_abs = on (I ⬝ S) ly` → `subst_cv s_abs = on (w ⬝ b) _` (inert `w`-head!)
      have hsub : subst2 (w ⬝ b) (hl_o A B ⬝ b) (on (I ⬝ S) ly) =
          on (w ⬝ b) (ly.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))) :=
        subst2_on _ _ ly (I ⬝ S) (fun h => by cases h)
      rw [hsub] at hrem
      obtain ⟨_, heq⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK (t := w ⬝ b) hw) hrem
      have heq' : on w (b :: ly.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))) = on C l3 := heq.symm
      exact on_ne_of_incomp hwC hCw heq'
    · -- `s_abs = on (I ⬝ (S ⬝ S)) ly` → `subst_cv s_abs = on (hl_o A B ⬝ b) _`!
      have hsub : subst2 (w ⬝ b) (hl_o A B ⬝ b) (on (I ⬝ (S ⬝ S)) ly) =
          on (hl_o A B ⬝ b) (ly.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))) :=
        subst2_on _ _ ly (I ⬝ (S ⬝ S)) (fun h => by cases h)
      rw [hsub] at hrem
      let ly' := ly.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))
      have h5 : Hd 5 (on (hl_o A B ⬝ b) ly')
          (on (on b [A ⬝ b, B ⬝ b, A ⬝ b ⬝ (b ⬝ (A ⬝ b)) ⬝ (B ⬝ b)]) ly') :=
        hd_on_list (l := ly') (hl_o_step A B b)
      have htoB : Hd (5 + m2) (on (hl_o A B ⬝ b) ly') (on s0 ly') :=
        hd_trans h5 (hd_on_list (l := ly') hs0_run)
      have hdet := hd_det_K htoB hrem (by rw [hdK_on]; exact hs0_K) (by rw [hdK_on]; exact hC)
      rcases on_eq_prefix hs0_eq.symm with ⟨ext1, hext1⟩ | ⟨ext1, hext1⟩
      · rcases on_eq_prefix hdet with ⟨ext2, hext2⟩ | ⟨ext2, hext2⟩
        · cases ext1 with
          | nil => simp only [on, List.foldl_nil] at hext1; rw [hext1] at hext2; exact hBC ext2 hext2
          | cons e1 ext1' =>
            have hs0_eq' : on s0 [u ⬝ hl_o A B ⬝ b] = on B l2 := hs0_eq.symm
            have hlist : [u ⬝ hl_o A B ⬝ b] = (e1 :: ext1') ++ l2 :=
              on_cancel_left (by rw [on_append, hext1]; exact hs0_eq')
            have he1 : e1 = u ⬝ hl_o A B ⬝ b := (List.cons.inj hlist).1.symm
            have hsz := tsize_on ext1' (s0 ⬝ e1)
            have hsz_e1 : tsize B < tsize e1 := by
              rw [he1]; simp only [tsize, hl_o, T3_o]; omega
            have hsz_all : tsize e1 < tsize (s0 ⬝ e1) := by simp only [tsize]; omega
            have hszB : tsize (on (s0 ⬝ e1) ext1') = tsize B := congrArg tsize hext1
            omega
        · rw [← hext2, ← on_append] at hext1
          exact hCB (ext2 ++ ext1) hext1
      · rw [← hext1, ← on_append] at hdet
        exact on_ne_of_incomp hBC hCB hdet
    · -- `s_abs = on B ly` → `subst_cv s_abs = on B _` (contradicts `on C l3`!)
      have hsub_c : subst2 (w ⬝ b) (hl_o A B ⬝ b) (on B ly) =
          on B (ly.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))) := by
        have h1 := subst2_on (w ⬝ b) (hl_o A B ⬝ b) ly B (fun h => by subst h; cases hB)
        rw [subst2_of_hasI_false _ _ hBI] at h1
        exact h1
      rw [hsub_c] at hrem
      obtain ⟨_, heq_c⟩ := hd_inert (by rw [hdS_on]; exact hdS_of_hdK hB) hrem
      exact on_ne_of_incomp hBC hCB heq_c.symm
    · -- `s_abs = on C ly` → `subst_nn s_abs = on C _` (contradicts `nn u → on B l2`!)
      have hsub_n : subst2 (A ⬝ b) (B ⬝ b) (on C ly) =
          on C (ly.map (subst2 (A ⬝ b) (B ⬝ b))) := by
        have h1 := subst2_on (A ⬝ b) (B ⬝ b) ly C (fun h => by subst h; cases hC)
        rw [subst2_of_hasI_false _ _ hCI] at h1
        exact h1
      have hnn_k : Hd k (on b [A ⬝ b, B ⬝ b, A ⬝ b ⬝ (b ⬝ (A ⬝ b)) ⬝ (B ⬝ b)])
          (on C (ly.map (subst2 (A ⬝ b) (B ⬝ b)))) := by
        rw [← hsub_nn, ← hsub_n]; exact hd_subst2 hB hC _ _ hOkPh_abs hk
      have hdet_n := hd_det_K hnn_k hs0_run (by rw [hdK_on]; exact hC) hs0_K
      rw [← hdet_n, ← on_append] at hs0_eq
      exact on_ne_of_incomp hBC hCB hs0_eq
  -- Now run `hd_run_until m3 t_abs`!
  rcases hd_run_until m3 t_abs with ⟨s_abs, hs_abs⟩ | ⟨k, s_abs, hkm3, hs_abs, hstop⟩
  · have hcv_m3 : Hd m3 (on b [w ⬝ b, hl_o A B ⬝ b, w ⬝ b ⬝ (b ⬝ (w ⬝ b)) ⬝ (hl_o A B ⬝ b)])
        (subst2 (w ⬝ b) (hl_o A B ⬝ b) s_abs) := by
      rw [← hsub_cv]; exact hd_subst2 hB hC _ _ hOkPh_abs hs_abs
    have heq_m3 : subst2 (w ⬝ b) (hl_o A B ⬝ b) s_abs = on C l3 := by
      obtain ⟨rem, hrem_eq, hrem⟩ := hd_drop_prefix hcv_m3 h3 (by rw [hdK_on]; exact hC)
      have hrem0 : rem = 0 := by omega
      subst hrem0; exact hd_zero_inv hrem
    have hS_false : hdS s_abs = false := by
      cases hS : hdS s_abs with
      | false => rfl
      | true =>
        have h1 := hdS_subst2 (w ⬝ b) (hl_o A B ⬝ b) hS
        rw [heq_m3, hdS_on, hdS_of_hdK hC] at h1; cases h1
    exact hkill_inert m3 s_abs (Nat.le_refl _) hs_abs hS_false
  · rcases hstop with hS_false | hnf
    · exact hkill_inert k s_abs (Nat.le_of_lt hkm3) hs_abs hS_false
    · cases hS : hdS s_abs with
      | false => exact hkill_inert k s_abs (Nat.le_of_lt hkm3) hs_abs hS
      | true =>
        have hcv_k : Hd k (on b [w ⬝ b, hl_o A B ⬝ b, w ⬝ b ⬝ (b ⬝ (w ⬝ b)) ⬝ (hl_o A B ⬝ b)])
            (subst2 (w ⬝ b) (hl_o A B ⬝ b) s_abs) := by
          rw [← hsub_cv]; exact hd_subst2 hB hC _ _ hOkPh_abs hs_abs
        obtain ⟨rem, _, hrem⟩ := hd_drop_prefix hcv_k h3 (by rw [hdK_on]; exact hC)
        obtain ⟨ls, rfl⟩ := eq_on_S_of_hdS hS
        have hlen : ls.length < 3 := by
          match ls with
          | [] | [_] | [_, _] => simp
          | x :: y :: z :: r => rw [step?_on_S] at hnf; cases hnf
        have hsubS : subst2 (w ⬝ b) (hl_o A B ⬝ b) (on S ls) =
            on S (ls.map (subst2 (w ⬝ b) (hl_o A B ⬝ b))) :=
          subst2_on _ _ ls S (fun h => by cases h)
        rw [hsubS] at hrem
        have hnf_sub : step? (on S (ls.map (subst2 (w ⬝ b) (hl_o A B ⬝ b)))) = none := by
          match ls with
          | [] | [_] | [_, _] => rfl
          | _ :: _ :: _ :: _ => simp at hlen; omega
        cases rem with
        | zero =>
          have heq := hd_zero_inv hrem
          have h1 := congrArg hdS heq
          rw [hdS_on, hdS_on, hdS_of_hdK hC] at h1; cases h1
        | succ _ =>
          cases hrem with
          | step hs _ _ => rw [hnf_sub] at hs; cases hs

end PureSObstructions
