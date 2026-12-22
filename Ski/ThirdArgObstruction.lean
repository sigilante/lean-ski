import Ski.SteeredLoop
open Term HnfS
open S10 (step?_foldl)
open ParityReader (hdS hdK hdK_of_hdS)
open ParityStack (Hd)
open SteeredLoop (on)

/-!
# Theorem F: Exact Tower Classification, No 3rd-Arg Picker, and No `B`/`C` in Pure `S`

We prove representation-independent (`W-INTRINSIC`) obstructions for `S`-only head reduction
(`ParityStack.Hd`) of any closed pure-`S` term `P` applied to inert arguments `a, b, c`:

1. **Exact Tower Classification (`exact_tower_of_two_inert`)**:
   Define `T 0 = S`, `T (k + 1) = S ⬝ T k`. For any `P, a, b` with `hasKI a = true`,
   `hasKI b = true`, `Hd n (P ⬝ a ⬝ b) (S ⬝ X ⬝ Y)` forces `P = T n`.
   The proof uses a structural invariant `LastTwoKI`: the last two spine arguments both
   contain `K` or `I`, which is preserved by every head `S`-step and rules out all non-tower
   predecessors of `T k ⬝ u ⬝ v`.

2. **Theorem F1 (`no_third_arg_picker`)**:
   No closed pure-`S` term `P` can pick its 3rd inert argument:
   `¬ Hd n (P ⬝ a ⬝ b ⬝ c) (on c l)`
   whenever `PureS P`, `hdK a = true`, `hdK b = true`, `hasI a = false`, `hasI b = false`,
   and `hdI c = true`.

3. **Theorem F2 (`atom_head_bare_third`, `second_arg_bare_third`, `no_second_arg_transformed_third`)**:
   If `Hd n (P ⬝ a ⬝ b ⬝ c) (on h (M :: l))` where `h` is a `K`-headed atom (`args h = []`)
   and `hasI M = true`, then `M = c`.

4. **Theorem F3 (`no_B_combinator`, `no_C_combinator`)**:
   No closed pure-`S` term `P` realizes the `B` combinator (`P ⬝ K ⬝ g ⬝ x →* on (K ⬝ (g ⬝ x)) l`)
   or the `C` combinator (`P ⬝ K ⬝ x ⬝ y →* on (K ⬝ y ⬝ x) l`) on inert arguments.
   This rules out direct junk-λI (`B, C`) on opaque arguments and explains why opaque-tail
   active-queue back-append (`P_1 ⬝ tail ⬝ junk ⬝ acc →* tail ⬝ (M acc)`) stalls.
-/

namespace ThirdArgObstruction

/-! ## Basic spine and `K`/`I` predicates -/

def T : Nat → Term
  | 0 => S
  | k + 1 => S ⬝ T k

def hd : Term → Term
  | .app f _ => hd f
  | t => t

def args : Term → List Term
  | .app f x => args f ++ [x]
  | _ => []

def hasK : Term → Bool
  | .S => false
  | .K => true
  | .I => false
  | .app f x => hasK f || hasK x

def hasI : Term → Bool
  | .S => false
  | .K => false
  | .I => true
  | .app f x => hasI f || hasI x

def hdI : Term → Bool
  | .S => false
  | .K => false
  | .I => true
  | .app f _ => hdI f

def hasKI (t : Term) : Bool := hasK t || hasI t

theorem on_nil (t : Term) : on t [] = t := rfl

theorem on_cons (t x : Term) (l : List Term) : on t (x :: l) = on (t ⬝ x) l := rfl

theorem on_append (t : Term) (l1 l2 : List Term) : on t (l1 ++ l2) = on (on t l1) l2 := by
  simp [on, List.foldl_append]

theorem on_hd_args (t : Term) : on (hd t) (args t) = t := by
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ih =>
    simp only [hd, args, on_append]
    rw [ih]; rfl

theorem hd_not_app (t a b : Term) : hd t ≠ a ⬝ b := by
  induction t with
  | S => intro h; cases h
  | K => intro h; cases h
  | I => intro h; cases h
  | app f _ ih => exact ih

theorem hd_on (t : Term) (l : List Term) : hd (on t l) = hd t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l' ih => rw [on_cons, ih]; rfl

theorem args_on (t : Term) (l : List Term) : args (on t l) = args t ++ l := by
  induction l generalizing t with
  | nil => simp
  | cons x l' ih =>
    rw [on_cons, ih]
    simp [args, List.append_assoc]

theorem hasKI_app (f x : Term) : hasKI (f ⬝ x) = (hasKI f || hasKI x) := by
  simp only [hasKI, hasK, hasI]
  cases hasK f <;> cases hasK x <;> cases hasI f <;> cases hasI x <;> rfl

theorem hasKI_T : ∀ k, hasKI (T k) = false
  | 0 => rfl
  | k + 1 => by
    rw [T, hasKI_app, hasKI_T k]
    rfl

theorem hd_of_pureS {t : Term} (h : PureS t) : hd t = S := by
  induction h with
  | S => rfl
  | app _ _ ih1 _ => exact ih1

theorem hasI_of_pureS {t : Term} (h : PureS t) : hasI t = false := by
  induction h with
  | S => rfl
  | app _ _ ih1 ih2 => simp [hasI, ih1, ih2]

theorem hasKI_of_hdK {t : Term} (h : hdK t = true) : hasKI t = true := by
  induction t with
  | S => simp [hdK] at h
  | K => rfl
  | I => simp [hdK] at h
  | app f x ih =>
    simp only [hdK] at h
    rw [hasKI_app, ih h]; rfl

theorem hd_of_hdK {t : Term} (h : hdK t = true) : hd t = K := by
  induction t with
  | S => simp [hdK] at h
  | K => rfl
  | I => simp [hdK] at h
  | app f x ih => simp only [hdK] at h; simpa [hd] using ih h

theorem hd_of_hdI {t : Term} (h : hdI t = true) : hd t = I := by
  induction t with
  | S => simp [hdI] at h
  | K => simp [hdI] at h
  | I => rfl
  | app f x ih => simp only [hdI] at h; simpa [hd] using ih h

theorem hasI_of_hdI {t : Term} (h : hdI t = true) : hasI t = true := by
  induction t with
  | S => simp [hdI] at h
  | K => simp [hdI] at h
  | I => rfl
  | app f _ ih => simp only [hdI] at h; simp [hasI, ih h]

theorem ne_app_right (g x : Term) : g ⬝ x ≠ x := by
  induction x generalizing g with
  | S => intro h; cases h
  | K => intro h; cases h
  | I => intro h; cases h
  | app f y _ ihy =>
    intro h
    injection h with _ h2
    exact ihy f h2

theorem hdS_iff_hd_eq_S (t : Term) : hdS t = true ↔ hd t = S := by
  induction t with
  | S => simp [hdS, hd]
  | K => simp [hdS, hd]
  | I => simp [hdS, hd]
  | app f _ ih => simpa [hdS, hd] using ih

theorem hd_stuck_eq {n : Nat} {t u : Term} (hne : hd t ≠ S) (h : Hd n t u) : u = t := by
  cases h with
  | refl => rfl
  | step _ hS _ => exact (hne ((hdS_iff_hd_eq_S t).1 hS)).elim

theorem hd_det {n : Nat} {t u1 u2 : Term} (h1 : Hd n t u1) (h2 : Hd n t u2) : u1 = u2 := by
  induction h1 generalizing u2 with
  | refl => cases h2; rfl
  | step hs1 _ _ ih =>
    cases h2 with
    | step hs2 _ h2' =>
      rw [hs1] at hs2
      injection hs2 with heq
      subst heq
      exact ih h2'

theorem step?_on_S {x y z : Term} {l : List Term} :
    step? (on S (x :: y :: z :: l)) = some (on (x ⬝ z) ((y ⬝ z) :: l)) := by
  exact step?_foldl (h := S ⬝ x ⬝ y ⬝ z) (h' := x ⬝ z ⬝ (y ⬝ z)) rfl l

theorem step?_inv {t t' : Term} (hs : step? t = some t') (hS : hdS t = true) :
    ∃ x y z l, t = on S (x :: y :: z :: l) ∧ t' = on (x ⬝ z) ((y ⬝ z) :: l) := by
  have hh : hd t = S := (hdS_iff_hd_eq_S t).1 hS
  have hts : t = on S (args t) := by rw [← hh, on_hd_args]
  cases ha : args t with
  | nil => rw [ha] at hts; rw [hts] at hs; simp [on, step?] at hs
  | cons x l1 =>
    cases l1 with
    | nil => rw [ha] at hts; rw [hts] at hs; simp [on, step?] at hs
    | cons y l2 =>
      cases l2 with
      | nil => rw [ha] at hts; rw [hts] at hs; simp [on, step?] at hs
      | cons z l3 =>
        rw [ha] at hts
        refine ⟨x, y, z, l3, hts, ?_⟩
        rw [hts, step?_on_S] at hs
        injection hs with heq
        exact heq.symm

/-! ## `hasI` preservation -/

theorem hasI_on (h : Term) (l : List Term) :
    hasI (on h l) = (hasI h || l.any hasI) := by
  induction l generalizing h with
  | nil => simp
  | cons x l' ih =>
    rw [on_cons, ih]
    simp only [hasI, List.any_cons]
    cases hasI h <;> cases hasI x <;> cases l'.any hasI <;> rfl

theorem hasI_step {t t' : Term} (ht : hasI t = false) (hs : step? t = some t') (hS : hdS t = true) :
    hasI t' = false := by
  obtain ⟨x, y, z, l, rfl, rfl⟩ := step?_inv hs hS
  rw [hasI_on] at ht
  simp only [hasI, Bool.false_or, List.any_cons, Bool.or_eq_false_iff] at ht
  rcases ht with ⟨hx, hy, hz, hl⟩
  rw [hasI_on]
  simp [hasI, hx, hy, hz, hl]

theorem hasI_hd {n : Nat} {t t' : Term} (ht : hasI t = false) (h : Hd n t t') :
    hasI t' = false := by
  induction h with
  | refl => exact ht
  | step hs hS _ ih => exact ih (hasI_step ht hs hS)

theorem hasI_of_mem_args {t x : Term} (ht : hasI t = false) (hx : x ∈ args t) :
    hasI x = false := by
  rw [← on_hd_args t, hasI_on] at ht
  simp only [Bool.or_eq_false_iff] at ht
  have h1 := ht.2
  rw [List.any_eq_false] at h1
  exact Bool.eq_false_iff.2 (h1 x hx)

/-! ## `LastTwoKI` invariant -/

def ListLastTwoKI : List Term → Prop
  | [] => False
  | [_] => False
  | [x, y] => hasKI x = true ∧ hasKI y = true
  | _ :: y :: z :: l => ListLastTwoKI (y :: z :: l)

theorem listLastTwoKI_append {l1 l2 : List Term} (h : ListLastTwoKI l2) :
    ListLastTwoKI (l1 ++ l2) := by
  induction l1 with
  | nil => exact h
  | cons a l1' ih =>
    cases h2 : l1' ++ l2 with
    | nil => rw [h2] at ih; exact ih.elim
    | cons b r =>
      cases r with
      | nil => rw [h2] at ih; exact ih.elim
      | cons c r' =>
        simp only [List.cons_append, h2]
        rw [h2] at ih
        exact ih

theorem listLastTwoKI_step {x y z : Term} {l : List Term}
    (h : ListLastTwoKI (x :: y :: z :: l)) :
    ListLastTwoKI (args x ++ [z, y ⬝ z] ++ l) := by
  cases l with
  | nil =>
    simp only [ListLastTwoKI] at h
    have h2 : ListLastTwoKI [z, y ⬝ z] := by
      refine ⟨h.2, ?_⟩
      rw [hasKI_app, h.2, Bool.or_true]
    simpa [List.append_assoc] using listLastTwoKI_append (l1 := args x) h2
  | cons w l' =>
    cases l' with
    | nil =>
      simp only [ListLastTwoKI] at h
      have h2 : ListLastTwoKI [y ⬝ z, w] := by
        refine ⟨?_, h.2⟩
        rw [hasKI_app, h.1, Bool.or_true]
      have := listLastTwoKI_append (l1 := args x ++ [z]) h2
      simpa [List.append_assoc] using this
    | cons w2 l'' =>
      simp only [ListLastTwoKI] at h
      have := listLastTwoKI_append (l1 := args x ++ [z, y ⬝ z]) (l2 := w :: w2 :: l'') h
      simpa [List.append_assoc] using this

def LastTwoKI (t : Term) : Prop := ListLastTwoKI (args t)

theorem lastTwoKI_app2 {P a b : Term} (ha : hasKI a = true) (hb : hasKI b = true) :
    LastTwoKI (P ⬝ a ⬝ b) := by
  unfold LastTwoKI
  have h1 : args (P ⬝ a ⬝ b) = args P ++ [a, b] := by
    simp [args, List.append_assoc]
  rw [h1]
  exact listLastTwoKI_append ⟨ha, hb⟩

theorem lastTwoKI_step {t t' : Term} (ht : LastTwoKI t) (hs : step? t = some t') (hS : hdS t = true) :
    LastTwoKI t' := by
  obtain ⟨x, y, z, l, rfl, rfl⟩ := step?_inv hs hS
  unfold LastTwoKI at ht ⊢
  rw [args_on] at ht ⊢
  simp only [args, List.nil_append] at ht
  simpa [args, List.append_assoc] using listLastTwoKI_step ht

/-! ## Exact backward tower classification -/

theorem step?_eq_S_pair {t X Y : Term} (hs : step? t = some (S ⬝ X ⬝ Y)) (hS : hdS t = true) :
    ∃ u v, t = T 1 ⬝ u ⬝ v ∧ X = v ∧ Y = u ⬝ v := by
  obtain ⟨x, y, z, l, rfl, heq⟩ := step?_inv hs hS
  have hargs := congrArg args heq
  rw [args_on] at hargs
  simp only [args, List.append_assoc, List.singleton_append, List.nil_append] at hargs
  have hlen := congrArg List.length hargs
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hax : args x = [] := by
    cases h : args x with
    | nil => rfl
    | cons _ t =>
      rw [h] at hlen
      simp only [List.length_cons, Nat.add_succ, Nat.succ_add] at hlen
      cases hlen
  have hl : l = [] := by
    cases h : l with
    | nil => rfl
    | cons _ _ =>
      rw [hax, h] at hlen
      simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_succ] at hlen
      cases hlen
  rw [hax, hl] at hargs
  simp only [List.nil_append, List.cons.injEq] at hargs
  have hhd := congrArg hd heq
  rw [hd_on] at hhd
  simp only [hd] at hhd
  have hx : x = S := by
    rw [← on_hd_args x, hax, hhd]; rfl
  subst hx; subst hl
  exact ⟨y, z, rfl, hargs.1, hargs.2.1⟩

theorem step?_eq_T_pair {k : Nat} {t u v : Term} (ht : LastTwoKI t)
    (hs : step? t = some (T (k + 1) ⬝ u ⬝ v)) (hS : hdS t = true) :
    ∃ u', t = T (k + 2) ⬝ u' ⬝ u ∧ v = u' ⬝ u := by
  obtain ⟨x, y, z, l, rfl, heq⟩ := step?_inv hs hS
  have hargs := congrArg args heq
  rw [args_on] at hargs
  simp only [T, args, List.append_assoc, List.singleton_append, List.nil_append] at hargs
  have hlen := congrArg List.length hargs
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  cases hl : l with
  | cons w l' =>
    rw [hl] at hlen
    have hax : args x = [] := by
      cases h : args x with
      | nil => rfl
      | cons _ t =>
        rw [h] at hlen
        simp only [List.length_cons, Nat.add_succ, Nat.succ_add] at hlen
        cases hlen
    have hl' : l' = [] := by
      cases h : l' with
      | nil => rfl
      | cons _ _ =>
        rw [hax, h] at hlen
        simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_succ] at hlen
        cases hlen
    rw [hax, hl, hl'] at hargs
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hargs
    unfold LastTwoKI at ht
    rw [args_on, hl, hl'] at ht
    simp only [args, List.nil_append, ListLastTwoKI] at ht
    rw [← hargs.1, hasKI_T] at ht
    exact Bool.noConfusion ht.1
  | nil =>
    rw [hl] at hargs hlen
    cases hax : args x with
    | nil =>
      rw [hax] at hlen
      simp only [List.length_nil, Nat.zero_add] at hlen
      cases hlen
    | cons a ax' =>
      have hax' : ax' = [] := by
        cases h : ax' with
        | nil => rfl
        | cons _ _ =>
          rw [hax, h] at hlen
          simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_succ, Nat.succ_add] at hlen
          cases hlen
      rw [hax, hax'] at hargs
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
      have hhd := congrArg hd heq
      rw [hd_on] at hhd
      simp only [T, hd] at hhd
      have hx : x = S ⬝ T k := by
        rw [← on_hd_args x, hax, hax', hhd, ← hargs.1]; rfl
      subst hx; subst hl
      rcases hargs with ⟨_, rfl, rfl, _⟩
      exact ⟨y, rfl, rfl⟩

theorem exact_tower_general {n : Nat} : ∀ {k : Nat} {t u v : Term},
    LastTwoKI t → Hd n t (T k ⬝ u ⬝ v) → ∃ u' v', t = T (k + n) ⬝ u' ⬝ v' := by
  induction n with
  | zero =>
    intro k t u v _ h
    cases h
    exact ⟨u, v, rfl⟩
  | succ m ih =>
    intro k t u v ht h
    cases h with
    | step hs hS hrest =>
      have ht1 := lastTwoKI_step ht hs hS
      obtain ⟨u1, v1, heq1⟩ := ih ht1 hrest
      rw [heq1] at hs
      cases hkm : k + m with
      | zero =>
        rw [hkm] at hs
        obtain ⟨u', v', rfl, _, _⟩ := step?_eq_S_pair hs hS
        exact ⟨u', v', by rw [show k + (m + 1) = 1 by omega]⟩
      | succ j =>
        rw [hkm] at hs
        obtain ⟨u', rfl, _⟩ := step?_eq_T_pair ht hs hS
        exact ⟨u', u1, by rw [show k + (m + 1) = j + 2 by omega]⟩

/-- **Exact Tower Classification**: For any `P, a, b` with `hasKI a = true`, `hasKI b = true`,
`Hd n (P ⬝ a ⬝ b) (S ⬝ X ⬝ Y)` forces `P = T n`. -/
theorem exact_tower_of_two_inert {n : Nat} {P a b X Y : Term}
    (ha : hasKI a = true) (hb : hasKI b = true)
    (h : Hd n (P ⬝ a ⬝ b) (S ⬝ X ⬝ Y)) : P = T n := by
  have ht : LastTwoKI (P ⬝ a ⬝ b) := lastTwoKI_app2 ha hb
  obtain ⟨u', v', heq⟩ := exact_tower_general (k := 0) ht h
  simp only [Nat.zero_add] at heq
  cases heq
  rfl

theorem T_pair_eval : ∀ (n : Nat) (a b : Term),
    ∃ X Y, Hd n (T n ⬝ a ⬝ b) (S ⬝ X ⬝ Y) ∧ (hd X = hd a ∨ hd X = hd b)
  | 0, a, b => ⟨a, b, .refl _, Or.inl rfl⟩
  | k + 1, a, b => by
    obtain ⟨X, Y, hrun, hhd⟩ := T_pair_eval k b (a ⬝ b)
    have hstep : step? (T (k + 1) ⬝ a ⬝ b) = some (T k ⬝ b ⬝ (a ⬝ b)) := rfl
    have hS : hdS (T (k + 1) ⬝ a ⬝ b) = true := rfl
    refine ⟨X, Y, .step hstep hS hrun, ?_⟩
    rcases hhd with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (by simpa [hd] using h2)

/-! ## Prefix-length-`≥ 2` split before `c` is consumed -/

theorem split_before_c : ∀ (n : Nat) (l1 : List Term) (c target : Term),
    (∀ u ∈ l1, hasI u = false) →
    2 ≤ l1.length →
    Hd n (on S (l1 ++ [c])) target →
    (∃ h' m, hasI h' = false ∧ (∀ u ∈ m, hasI u = false) ∧ 2 ≤ m.length ∧
        target = on h' (m ++ [c])) ∨
    (∃ n1 n2 X Y, n = n1 + 1 + n2 ∧
        Hd n1 (on S l1) (S ⬝ X ⬝ Y) ∧
        Hd n2 (X ⬝ c ⬝ (Y ⬝ c)) target)
  | 0, l1, c, target, hl1, hlen, h => by
    cases h
    exact Or.inl ⟨S, l1, rfl, hl1, hlen, rfl⟩
  | n + 1, l1, c, target, hl1, hlen, h => by
    cases l1 with
    | nil => simp at hlen
    | cons x r1 =>
      cases r1 with
      | nil => simp at hlen
      | cons y r2 =>
        cases r2 with
        | nil =>
          cases h with
          | step hs _ hrest =>
            change step? (S ⬝ x ⬝ y ⬝ c) = some _ at hs
            have hstep : step? (S ⬝ x ⬝ y ⬝ c) = some (x ⬝ c ⬝ (y ⬝ c)) := rfl
            rw [hstep] at hs
            injection hs with heq
            subst heq
            exact Or.inr ⟨0, n, x, y, by omega, .refl _, hrest⟩
        | cons z r3 =>
          cases h with
          | step hs _ hrest =>
            simp only [List.cons_append] at hs
            rw [step?_on_S] at hs
            injection hs with heq
            subst heq
            have hx : hasI x = false := hl1 x (by simp)
            have hy : hasI y = false := hl1 y (by simp)
            have hz : hasI z = false := hl1 z (by simp)
            have hr3 : ∀ u ∈ r3, hasI u = false := fun u hu => hl1 u (by simp [hu])
            have hyz : hasI (y ⬝ z) = false := by simp [hasI, hy, hz]
            let m := args x ++ [z, y ⬝ z] ++ r3
            have hm_eq : on (x ⬝ z) ((y ⬝ z) :: (r3 ++ [c])) = on (hd x) (m ++ [c]) := by
              have h1 : x ⬝ z = on (hd x) (args x ++ [z]) := by
                rw [on_append, on_hd_args]; rfl
              rw [h1, ← on_append]
              simp [m, List.append_assoc]
            have hm_hasI : ∀ u ∈ m, hasI u = false := by
              intro u hu
              simp only [m, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with (hux | (rfl | rfl)) | hur
              · exact hasI_of_mem_args hx hux
              · exact hz
              · exact hyz
              · exact hr3 u hur
            have hm_len : 2 ≤ m.length := by
              simp only [m, List.length_append, List.length_cons, List.length_nil]
              omega
            cases hhx : hd x with
            | S =>
              rw [hm_eq, hhx] at hrest
              rcases split_before_c n m c target hm_hasI hm_len hrest with hstay | hsplit
              · exact Or.inl hstay
              · obtain ⟨n1, n2, X, Y, hn, h1, h2⟩ := hsplit
                have hstep_l1 : step? (on S (x :: y :: z :: r3)) = some (on S m) := by
                  rw [step?_on_S]
                  have h1' : x ⬝ z = on S (args x ++ [z]) := by
                    rw [on_append, ← hhx, on_hd_args]; rfl
                  rw [h1', ← on_append]
                  simp [m, List.append_assoc]
                have hS_l1 : hdS (on S (x :: y :: z :: r3)) = true :=
                  (hdS_iff_hd_eq_S _).2 (by simp [hd_on, hd])
                exact Or.inr ⟨n1 + 1, n2, X, Y, by omega, .step hstep_l1 hS_l1 h1, h2⟩
            | K =>
              rw [hm_eq, hhx] at hrest
              have hne : hd (on K (m ++ [c])) ≠ S := by
                rw [hd_on]; intro hc'; cases hc'
              have heqt := hd_stuck_eq hne hrest
              exact Or.inl ⟨K, m, rfl, hm_hasI, hm_len, heqt⟩
            | I =>
              have hxi : hasI (on (hd x) (args x)) = false := by rwa [on_hd_args]
              rw [hasI_on, hhx] at hxi
              simp [hasI] at hxi
            | app _ _ => exact (hd_not_app x _ _ hhx).elim

/-! ## Theorem F1 & Theorem F2 -/

theorem split_P_a_b_c {n : Nat} {P a b c target : Term}
    (hP : PureS P) (ha : hdK a = true) (hb : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false)
    (h : Hd n (P ⬝ a ⬝ b ⬝ c) target) :
    (∃ h' m, hasI h' = false ∧ (∀ u ∈ m, hasI u = false) ∧ 2 ≤ m.length ∧
        target = on h' (m ++ [c])) ∨
    (∃ n1 X Y, P = T n1 ∧ Hd n1 (T n1 ⬝ a ⬝ b) (S ⬝ X ⬝ Y) ∧
        hasI X = false ∧ hd X = K ∧ target = X ⬝ c ⬝ (Y ⬝ c)) := by
  have hP_hd : hd P = S := hd_of_pureS hP
  have hP_I : hasI P = false := hasI_of_pureS hP
  let l1 := args P ++ [a, b]
  have hstart : P ⬝ a ⬝ b ⬝ c = on S (l1 ++ [c]) := by
    have h1 : P = on S (args P) := by rw [← hP_hd, on_hd_args]
    simp only [l1, List.append_assoc, List.cons_append, List.nil_append, on_append, ← h1]
    rfl
  have hl1_I : ∀ u ∈ l1, hasI u = false := by
    intro u hu
    simp only [l1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with huP | rfl | rfl
    · exact hasI_of_mem_args hP_I huP
    · exact haI
    · exact hbI
  have hl1_len : 2 ≤ l1.length := by simp [l1]
  rw [hstart] at h
  rcases split_before_c n l1 c target hl1_I hl1_len h with hstay | hsplit
  · exact Or.inl hstay
  · obtain ⟨n1, n2, X, Y, _, h1, h2⟩ := hsplit
    have hl1_eq : on S l1 = P ⬝ a ⬝ b := by
      have h1' : P = on S (args P) := by rw [← hP_hd, on_hd_args]
      simp only [l1, on_append, ← h1']
      rfl
    rw [hl1_eq] at h1
    have hPT : P = T n1 := exact_tower_of_two_inert (hasKI_of_hdK ha) (hasKI_of_hdK hb) h1
    subst hPT
    obtain ⟨X', Y', heval, hhdX'⟩ := T_pair_eval n1 a b
    have heqXY := hd_det h1 heval
    injection heqXY with hSX hYY
    injection hSX with _ hXX
    subst hXX; subst hYY
    have hhdK : hd X = K := by
      rcases hhdX' with h1' | h2'
      · rw [h1', hd_of_hdK ha]
      · rw [h2', hd_of_hdK hb]
    have hne : hd (X ⬝ c ⬝ (Y ⬝ c)) ≠ S := by
      simp only [hd, hhdK]; intro hc'; cases hc'
    have htarget : target = X ⬝ c ⬝ (Y ⬝ c) := hd_stuck_eq hne h2
    have hXI : hasI X = false := by
      have hSXY : hasI (S ⬝ X ⬝ Y) = false :=
        hasI_hd (by simp [hasI, hP_I, haI, hbI]) h1
      simp only [hasI, Bool.false_or, Bool.or_eq_false_iff] at hSXY
      exact hSXY.1
    exact Or.inr ⟨n1, X, Y, rfl, h1, hXI, hhdK, htarget⟩

/-- **Theorem F1 (No 3rd-Arg Picker in Pure `S`)**:
No closed pure-`S` term `P` can pick its 3rd inert argument `c`. -/
theorem no_third_arg_picker {n : Nat} {P a b c : Term} {l : List Term}
    (hP : PureS P) (ha : hdK a = true) (hb : hdK b = true)
    (haI : hasI a = false) (hbI : hasI b = false) (hc : hdI c = true) :
    ¬ Hd n (P ⬝ a ⬝ b ⬝ c) (on c l) := by
  intro h
  rcases split_P_a_b_c hP ha hb haI hbI h with
    ⟨h', m, hh'I, _, _, heq⟩ | ⟨_, X, Y, _, _, _, hhdX, heq⟩
  · have hhd := congrArg hd heq
    rw [hd_on, hd_on, hd_of_hdI hc] at hhd
    have h1 : hasI (on (hd h') (args h')) = false := by rwa [on_hd_args]
    rw [hasI_on, ← hhd] at h1
    simp [hasI] at h1
  · have hhd := congrArg hd heq
    rw [hd_on, hd_of_hdI hc] at hhd
    simp only [hd, hhdX] at hhd
    cases hhd

/-- **Theorem F2 (Bare 3rd Arg Under Any `K`-Headed Atom)**:
If `P ⬝ a ⬝ b ⬝ c` reduces to `on h (M :: l)` where `h` is an atom (`args h = []`)
and `M` contains `I`, then `M` MUST be bare `c`. -/
theorem atom_head_bare_third {n : Nat} {P a b c h M : Term} {l : List Term}
    (hP : PureS P) (ha : hdK a = true) (hb : hdK b = true) (hh_atom : args h = [])
    (haI : hasI a = false) (hbI : hasI b = false)
    (hMI : hasI M = true)
    (hr : Hd n (P ⬝ a ⬝ b ⬝ c) (on h (M :: l))) : M = c := by
  rcases split_P_a_b_c hP ha hb haI hbI hr with
    ⟨h', m, hh'I, hmI, hmlen, heq⟩ | ⟨_, X, Y, _, _, hXI, _, heq⟩
  · have hargs := congrArg args heq
    rw [args_on, args_on, hh_atom] at hargs
    simp only [List.nil_append] at hargs
    cases hm : m with
    | nil => rw [hm] at hmlen; simp at hmlen
    | cons m0 m' =>
      rw [hm] at hargs
      cases hargs_x : args h' with
      | nil =>
        rw [hargs_x] at hargs
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hargs
        have hm0I : hasI m0 = false := hmI m0 (by rw [hm]; simp)
        rw [hargs.1, hm0I] at hMI; cases hMI
      | cons x0 xr =>
        rw [hargs_x] at hargs
        simp only [List.cons_append, List.cons.injEq] at hargs
        have hx0 : hasI x0 = false := hasI_of_mem_args hh'I (by rw [hargs_x]; simp)
        rw [hargs.1, hx0] at hMI; cases hMI
  · have hargs := congrArg args heq
    rw [args_on, hh_atom] at hargs
    simp only [List.nil_append, args, List.append_assoc, List.singleton_append] at hargs
    cases hax : args X with
    | nil =>
      rw [hax] at hargs
      simp only [List.nil_append, List.cons.injEq] at hargs
      exact hargs.1
    | cons x0 xr =>
      rw [hax] at hargs
      simp only [List.cons_append, List.cons.injEq] at hargs
      have hx0 : hasI x0 = false := hasI_of_mem_args hXI (by rw [hax]; simp)
      rw [hargs.1, hx0] at hMI
      cases hMI

theorem second_arg_bare_third {n : Nat} {P a b c M : Term} {l : List Term}
    (hP : PureS P) (ha : hdK a = true) (hb : hdK b = true) (hb_atom : args b = [])
    (haI : hasI a = false) (hbI : hasI b = false)
    (hMI : hasI M = true)
    (h : Hd n (P ⬝ a ⬝ b ⬝ c) (on b (M :: l))) : M = c :=
  atom_head_bare_third hP ha hb hb_atom haI hbI hMI h

theorem no_second_arg_transformed_third {n : Nat} {P a b c M : Term} {l : List Term}
    (hP : PureS P) (ha : hdK a = true) (hb : hdK b = true) (hb_atom : args b = [])
    (haI : hasI a = false) (hbI : hasI b = false)
    (hMI : hasI M = true) (hMne : M ≠ c) :
    ¬ Hd n (P ⬝ a ⬝ b ⬝ c) (on b (M :: l)) :=
  fun h => hMne (second_arg_bare_third hP ha hb hb_atom haI hbI hMI h)

/-- **Theorem F3a (No `B` Combinator in Pure `S`)**:
No closed pure-`S` term `P` satisfies `Hd n (P ⬝ K ⬝ g ⬝ x) (on (K ⬝ (g ⬝ x)) l)`
for `K`-headed `I`-free `g` and `I`-headed `x`. -/
theorem no_B_combinator {n : Nat} {P g x : Term} {l : List Term}
    (hP : PureS P) (hg : hdK g = true) (hgI : hasI g = false) (hx : hdI x = true) :
    ¬ Hd n (P ⬝ K ⬝ g ⬝ x) (on (K ⬝ (g ⬝ x)) l) := by
  intro h
  have hgxI : hasI (g ⬝ x) = true := by simp [hasI, hasI_of_hdI hx]
  have heq : g ⬝ x = x :=
    atom_head_bare_third (h := K) (M := g ⬝ x) (l := l) hP rfl hg rfl rfl hgI hgxI h
  exact ne_app_right g x heq

/-- **Theorem F3b (No `C` Combinator in Pure `S`)**:
No closed pure-`S` term `P` satisfies `Hd n (P ⬝ K ⬝ x ⬝ y) (on (K ⬝ y ⬝ x) l)`
for `K`-headed `I`-free `x` and `I`-headed `y`. -/
theorem no_C_combinator {n : Nat} {P x y : Term} {l : List Term}
    (hP : PureS P) (hx : hdK x = true) (hxI : hasI x = false) (hy : hdI y = true) :
    ¬ Hd n (P ⬝ K ⬝ x ⬝ y) (on (K ⬝ y ⬝ x) l) := by
  intro h
  have hyI : hasI y = true := hasI_of_hdI hy
  rcases split_P_a_b_c hP rfl hx rfl hxI h with
    ⟨h', m, hh'I, hmI, hmlen, heq⟩ | ⟨_, X, Y, _, _, hXI, _, heq⟩
  · have hargs := congrArg args heq
    rw [args_on, args_on] at hargs
    simp only [args, List.nil_append, List.cons_append] at hargs
    cases hm : m with
    | nil => rw [hm] at hmlen; simp at hmlen
    | cons m0 m' =>
      rw [hm] at hargs
      cases hargs_x : args h' with
      | nil =>
        rw [hargs_x] at hargs
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hargs
        have hm0I : hasI m0 = false := hmI m0 (by rw [hm]; simp)
        rw [hargs.1, hm0I] at hyI; cases hyI
      | cons x0 xr =>
        rw [hargs_x] at hargs
        simp only [List.cons_append, List.cons.injEq] at hargs
        have hx0 : hasI x0 = false := hasI_of_mem_args hh'I (by rw [hargs_x]; simp)
        rw [hargs.1, hx0] at hyI; cases hyI
  · have hargs := congrArg args heq
    rw [args_on] at hargs
    simp only [args, List.nil_append, List.cons_append, List.append_assoc] at hargs
    cases hax : args X with
    | nil =>
      rw [hax] at hargs
      simp only [List.nil_append, List.cons.injEq] at hargs
      have hxy : hasI (Y ⬝ y) = true := by simp [hasI, hyI]
      rw [hargs.2.1, hxy] at hxI; cases hxI
    | cons x0 xr =>
      rw [hax] at hargs
      simp only [List.cons_append, List.cons.injEq] at hargs
      have hx0 : hasI x0 = false := hasI_of_mem_args hXI (by rw [hax]; simp)
      rw [hargs.1, hx0] at hyI; cases hyI

end ThirdArgObstruction
