import Ski.HelperTable
import Ski.ConvUpgrade

/-!
# Definability without assuming `S`

Negative results for bases that need not contain `S`:

* `varCount_eq_step`, with `not_defS_linear`, `not_defW_linear`, `not_defJ_linear`: a basis inside
  `{B, C, T, I}` preserves the number of occurrences of each variable exactly, so it defines none
  of `S`, `W`, `J`;
* `argOne_step`: over a basis inside `{C, W, T, I}` every argument of a reduct of
  `F x y z …` contains at most one distinct variable, so the basis does not define `S`
  (`not_defS_noBJ`; for `B` and `J` see `HelperTable.not_defB_noJ`, `no_J_without_BJ`);
* `scan_step`: over a basis inside `{B, W, I}` the first `y` stays before the first `z`, so the
  basis does not define `S`;
* `argYZ_back`: over a basis inside `{C, W, J}` no step creates an argument `y z`, so the basis
  does not define `S`;
* `closure3`: over a basis inside `{B, W, J}` only three terms reduce to `x z (y z)`, none of the
  form `F x y z`.

Constructions: `W_cj` (`W` from `C` and `J`), `S_of` (`S` from `B` and terms behaving as `C`,
`W`), `J_of2` (`J` from `B` and terms behaving as `S`, `C`).

The table: `def7_iff`, for every basis and each of the seven combinators.
-/

set_option autoImplicit false

namespace FullTable
open WeakBases HelperComplete HelperTable BConfluence

/-- Definability of `S` by reduction. -/
def DefS (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))

/-! ## Linear bases -/

theorem varCount_eq_step {bs : Basis} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) (v : Nat) {t u : BTerm} (h : BStep bs t u) :
    varCount v t = varCount v u := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | W _ _ h => rw [hW] at h; cases h
  | J _ _ _ _ h => rw [hJ] at h; cases h
  | B _ _ _ _ => simp only [varCount]; omega
  | C _ _ _ _ => simp only [varCount]; omega
  | T _ _ _ => simp only [varCount]; omega
  | I _ _ => simp only [varCount]; omega
  | appL _ _ ih => simp only [varCount, ih]
  | appR _ _ ih => simp only [varCount, ih]

theorem varCount_eq_steps {bs : Basis} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) (v : Nat) {t u : BTerm} (h : BSteps bs t u) :
    varCount v t = varCount v u := by
  induction h with
  | refl _ => rfl
  | step s _ ih => exact (varCount_eq_step hS hW hJ v s).trans ih

theorem not_defS_linear {bs : Basis} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) : ¬ DefS bs
  | ⟨F, hF, hs⟩ => by
    have := varCount_eq_steps hS hW hJ 2 (hs vx vy vz)
    simp [varCount, varCount_of_inBasis 2 hF] at this

theorem not_defW_linear {bs : Basis} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) : ¬ DefW bs
  | ⟨F, hF, hs⟩ => by
    have := varCount_eq_steps hS hW hJ 1 (hs vx vy)
    simp [varCount, varCount_of_inBasis 1 hF] at this

theorem not_defJ_linear {bs : Basis} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) : ¬ DefJ bs
  | ⟨F, hF, hs⟩ => by
    have := varCount_eq_steps hS hW hJ 0 (hs vx vy vz vw)
    simp [varCount, varCount_of_inBasis 0 hF] at this

/-! ## Bases inside `{C, W, T, I}`: arguments hold one variable -/

/-- At most one distinct variable occurs in `a`. -/
def OneVar (a : BTerm) : Prop := ∀ i j, 1 ≤ varCount i a → 1 ≤ varCount j a → i = j

/-- Every argument in the term holds at most one distinct variable. -/
def ArgOne : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app f a => ArgOne f ∧ ArgOne a ∧ OneVar a

theorem argOne_of_inBasis {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → ArgOne t
  | .comb _, _ => trivial
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ =>
    ⟨argOne_of_inBasis hf, argOne_of_inBasis ha, fun i _ hi _ => by
      rw [varCount_of_inBasis i ha] at hi; omega⟩

theorem oneVar_step {bs : Basis} {a a' : BTerm} (h : BStep bs a a') (ha : OneVar a) : OneVar a' := by
  intro i j hi hj
  have hi' : 1 ≤ varCount i a := by
    cases hz : varCount i a with
    | zero => rw [varCount_zero_step i h hz] at hi; omega
    | succ n => omega
  have hj' : 1 ≤ varCount j a := by
    cases hz : varCount j a with
    | zero => rw [varCount_zero_step j h hz] at hj; omega
    | succ n => omega
  exact ha i j hi' hj'

theorem argOne_step {bs : Basis} (hS : bs .S = false) (hB : bs .B = false) (hJ : bs .J = false)
    {t u : BTerm} (h : BStep bs t u) (ht : ArgOne t) : ArgOne u := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | B _ _ _ h => rw [hB] at h; cases h
  | J _ _ _ _ h => rw [hJ] at h; cases h
  | C a b c _ =>
    obtain ⟨⟨⟨_, ha, hao⟩, hb, hbo⟩, hc, hco⟩ := ht
    exact ⟨⟨ha, hc, hco⟩, hb, hbo⟩
  | W a b _ =>
    obtain ⟨⟨_, ha, hao⟩, hb, hbo⟩ := ht
    exact ⟨⟨ha, hb, hbo⟩, hb, hbo⟩
  | T a b _ =>
    obtain ⟨⟨_, ha, hao⟩, hb, hbo⟩ := ht
    exact ⟨hb, ha, hao⟩
  | I a _ => exact ht.2.1
  | appL a _ ih => exact ⟨ih ht.1, ht.2.1, ht.2.2⟩
  | appR f s ih => exact ⟨ht.1, ih ht.2.1, oneVar_step s ht.2.2⟩

theorem argOne_steps {bs : Basis} (hS : bs .S = false) (hB : bs .B = false) (hJ : bs .J = false)
    {t u : BTerm} (h : BSteps bs t u) (ht : ArgOne t) : ArgOne u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (argOne_step hS hB hJ s ht)

theorem oneVar_var (n : Nat) : OneVar (.var n) := by
  intro i j hi hj
  have h1 : Nat.beq n i = true := by
    cases h : Nat.beq n i with
    | true => rfl
    | false => simp [varCount, h] at hi
  have h2 : Nat.beq n j = true := by
    cases h : Nat.beq n j with
    | true => rfl
    | false => simp [varCount, h] at hj
  exact (Nat.eq_of_beq_eq_true h1).symm.trans (Nat.eq_of_beq_eq_true h2)

theorem argOne_start3 {bs : Basis} {F : BTerm} (hF : InBasis bs F) : ArgOne (F ⋄ vx ⋄ vy ⋄ vz) :=
  ⟨⟨⟨argOne_of_inBasis hF, trivial, oneVar_var 0⟩, trivial, oneVar_var 1⟩, trivial, oneVar_var 2⟩

/-- No `S` inside `{C, W, T, I}`. -/
theorem not_defS_noBJ {bs : Basis} (hS : bs .S = false) (hB : bs .B = false)
    (hJ : bs .J = false) : ¬ DefS bs
  | ⟨F, hF, hs⟩ => by
    have h := argOne_steps hS hB hJ (hs vx vy vz) (argOne_start3 hF)
    have := h.2.2 1 2 (by simp [varCount]) (by simp [varCount])
    omega

/-! ## Bases inside `{B, W, I}`: the first `y` stays before the first `z` -/

/-- Scanning the leaves from left to right: `0` nothing seen, `1` a `y` (variable 1) seen first,
`2` a `z` (variable 2) seen first. -/
def scan : BTerm → Fin 3 → Fin 3
  | .comb _, s => s
  | .var n, s => if s = 0 then (if n = 1 then 1 else if n = 2 then 2 else 0) else s
  | .app f a, s => scan a (scan f s)

theorem scan_fixed : ∀ (t : BTerm) (s : Fin 3), s ≠ 0 → scan t s = s
  | .comb _, _, _ => rfl
  | .var _, s, h => by simp [scan, h]
  | .app f a, s, h => by simp only [scan]; rw [scan_fixed f s h, scan_fixed a s h]

/-- Scanning a term twice is scanning it once. -/
theorem scan_idem (t : BTerm) (s : Fin 3) : scan t (scan t s) = scan t s := by
  by_cases h : scan t s = 0
  · have hs : s = 0 := by
      by_cases h0 : s = 0
      · exact h0
      · rw [scan_fixed t s h0] at h; exact h
    subst hs; rw [h, h]
  · exact scan_fixed t _ h

theorem scan_step {bs : Basis} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) {t u : BTerm} (h : BStep bs t u) : ∀ s, scan t s = scan u s := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | C _ _ _ h => rw [hC] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | J _ _ _ _ h => rw [hJ] at h; cases h
  | B _ _ _ _ => intro s; rfl
  | I _ _ => intro s; rfl
  | W a b _ => intro s; simp only [scan]; exact (scan_idem b _).symm
  | appL a _ ih => intro s; simp only [scan, ih s]
  | appR f _ ih => intro s; simp only [scan, ih]

theorem scan_steps {bs : Basis} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hJ : bs .J = false) {t u : BTerm} (h : BSteps bs t u) : ∀ s, scan t s = scan u s := by
  induction h with
  | refl _ => intro s; rfl
  | step st _ ih => intro s; rw [scan_step hS hC hT hJ st s, ih s]

theorem scan_closed {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → ∀ s, scan t s = s
  | .comb _, _, _ => rfl
  | .var _, h, _ => h.elim
  | .app _ _, ⟨hf, ha⟩, s => by simp only [scan, scan_closed hf, scan_closed ha]

/-- No `S` inside `{B, W, I}`. -/
theorem not_defS_noCTJ {bs : Basis} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) (hJ : bs .J = false) : ¬ DefS bs
  | ⟨F, hF, hs⟩ => by
    have := scan_steps hS hC hT hJ (hs vx vy vz) 0
    simp [scan, scan_closed hF] at this

/-! ## Bases inside `{C, W, J}`: no step creates an argument `y z` -/

/-- Some argument subterm is `y z`. -/
def ArgYZ : BTerm → Prop
  | .comb _ => False
  | .var _ => False
  | .app f a => ArgYZ f ∨ ArgYZ a ∨ a = vy ⋄ vz

theorem not_argYZ_of_inBasis {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → ¬ ArgYZ t
  | .comb _, _, h => h
  | .var _, h, _ => h
  | .app _ _, ⟨hf, ha⟩, h => by
    rcases h with h | h | h
    · exact not_argYZ_of_inBasis hf h
    · exact not_argYZ_of_inBasis ha h
    · subst h; exact ha.1

theorem no_pred_yz {bs : Basis} (hT : bs .T = false) (hI : bs .I = false) (t : BTerm) :
    ¬ BStep bs t (vy ⋄ vz) := by
  intro h
  cases h with
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appL _ s => exact no_step_to_var hI s
  | appR _ s => exact no_step_to_var hI s

theorem argYZ_back {bs : Basis} (hS : bs .S = false) (hB : bs .B = false) (hT : bs .T = false)
    (hI : bs .I = false) {t u : BTerm} (h : BStep bs t u) : ArgYZ u → ArgYZ t := by
  induction h with
  | S _ _ _ h => rw [hS] at h; cases h
  | B _ _ _ h => rw [hB] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | C a b c _ =>
    intro h
    simp only [ArgYZ] at h ⊢
    rcases h with (h | h | h) | h | h <;> simp [h]
  | W a b _ =>
    intro h
    simp only [ArgYZ] at h ⊢
    rcases h with (h | h | h) | h | h <;> simp [h]
  | J a b c d _ =>
    intro h
    simp only [ArgYZ] at h ⊢
    rcases h with (h | h | h) | ((h | h | h) | h | h) | h
    all_goals first | (injection h with h1 _; cases h1) | simp [h]
  | appL a _ ih =>
    intro h
    rcases h with h | h | h
    · exact .inl (ih h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  | appR f s ih =>
    intro h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (ih h))
    · subst h; exact absurd s (no_pred_yz hT hI _)

/-- No `S` inside `{C, W, J}`. -/
theorem not_defS_noBTI {bs : Basis} (hS : bs .S = false) (hB : bs .B = false)
    (hT : bs .T = false) (hI : bs .I = false) : ¬ DefS bs
  | ⟨F, hF, hs⟩ => by
    have back : ∀ {t u : BTerm}, BSteps bs t u → ArgYZ u → ArgYZ t := by
      intro t u h
      induction h with
      | refl _ => exact id
      | step s _ ih => exact fun hu => argYZ_back hS hB hT hI s (ih hu)
    have h := back (hs vx vy vz) (.inr (.inr rfl))
    rcases h with ((h | h | h) | h | h) | h | h
    · exact not_argYZ_of_inBasis hF h
    all_goals first | exact h | cases h

/-! ## Bases inside `{B, W, J}`: three terms reduce to `x z (y z)` -/

section Closure3

def T1 : BTerm := (vx ⋄ vz) ⋄ (vy ⋄ vz)
def T2 : BTerm := cB ⋄ (vx ⋄ vz) ⋄ vy ⋄ vz
def T3 : BTerm := cB ⋄ cB ⋄ vx ⋄ vz ⋄ vy ⋄ vz

theorem no_step_to_comb {bs : Basis} (hI : bs .I = false) {t : BTerm} {c : Comb} : ¬ BStep bs t (.comb c) := by
  intro h
  cases h with
  | I _ h => rw [hI] at h; cases h

theorem no_pred_xz {bs : Basis} (hT : bs .T = false) (hI : bs .I = false) (t : BTerm) : ¬ BStep bs t (vx ⋄ vz) := by
  intro h
  cases h with
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appL _ s => exact no_step_to_var hI s
  | appR _ s => exact no_step_to_var hI s

theorem pred_T1 {bs : Basis} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hI : bs .I = false) {t : BTerm} (h : BStep bs t T1) : t = T2 := by
  unfold T1 at h
  cases h with
  | S _ _ _ h => rw [hS] at h; cases h
  | B _ _ _ _ => rfl
  | C _ _ _ h => rw [hC] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appL _ s => exact absurd s (no_pred_xz hT hI _)
  | appR _ s => exact absurd s (no_pred_yz hT hI _)

theorem pred_T2 {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hI : bs .I = false) {t : BTerm} (h : BStep bs t T2) : t = T3 := by
  unfold T2 at h
  cases h with
  | C _ _ _ h => rw [hC] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appR _ s => exact absurd s (no_step_to_var hI)
  | appL _ s =>
    cases s with
    | C _ _ _ h => rw [hC] at h; cases h
    | T _ _ h => rw [hT] at h; cases h
    | I _ h => rw [hI] at h; cases h
    | appR _ s => exact absurd s (no_step_to_var hI)
    | appL _ s =>
      cases s with
      | B _ _ _ _ => rfl
      | T _ _ h => rw [hT] at h; cases h
      | I _ h => rw [hI] at h; cases h
      | appL _ s => exact absurd s (no_step_to_comb hI)
      | appR _ s => exact absurd s (no_pred_xz hT hI _)

theorem pred_T3 {bs : Basis} (hC : bs .C = false) (hT : bs .T = false)
    (hI : bs .I = false) {t : BTerm} (h : BStep bs t T3) : False := by
  unfold T3 at h
  cases h with
  | C _ _ _ h => rw [hC] at h; cases h
  | T _ _ h => rw [hT] at h; cases h
  | I _ h => rw [hI] at h; cases h
  | appR _ s => exact no_step_to_var hI s
  | appL _ s =>
    cases s with
    | C _ _ _ h => rw [hC] at h; cases h
    | T _ _ h => rw [hT] at h; cases h
    | I _ h => rw [hI] at h; cases h
    | appR _ s => exact no_step_to_var hI s
    | appL _ s =>
      cases s with
      | C _ _ _ h => rw [hC] at h; cases h
      | T _ _ h => rw [hT] at h; cases h
      | I _ h => rw [hI] at h; cases h
      | appR _ s => exact no_step_to_var hI s
      | appL _ s =>
        cases s with
        | C _ _ _ h => rw [hC] at h; cases h
        | T _ _ h => rw [hT] at h; cases h
        | I _ h => rw [hI] at h; cases h
        | appR _ s => exact no_step_to_var hI s
        | appL _ s =>
          cases s with
          | T _ _ h => rw [hT] at h; cases h
          | I _ h => rw [hI] at h; cases h
          | appL _ s => exact no_step_to_comb hI s
          | appR _ s => exact no_step_to_comb hI s

/-- Without `S`, `C`, `T`, `I`, only `T1`, `T2`, `T3` reduce to `x z (y z)`. -/
theorem closure3 {bs : Basis} (hS : bs .S = false) (hC : bs .C = false) (hT : bs .T = false)
    (hI : bs .I = false) {t u : BTerm} (h : BSteps bs t u) :
    (u = T1 ∨ u = T2 ∨ u = T3) → (t = T1 ∨ t = T2 ∨ t = T3) := by
  induction h with
  | refl _ => exact id
  | step s _ ih =>
    intro hu
    rcases ih hu with h | h | h
    · rw [h] at s; exact .inr (.inl (pred_T1 hS hC hT hI s))
    · rw [h] at s; exact .inr (.inr (pred_T2 hC hT hI s))
    · rw [h] at s; exact (pred_T3 hC hT hI s).elim

end Closure3

/-- No `S` inside `{B, W, J}`. -/
theorem not_defS_noCTI {bs : Basis} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) (hI : bs .I = false) : ¬ DefS bs
  | ⟨F, _, hs⟩ => by
    rcases closure3 hS hC hT hI (hs vx vy vz) (.inl rfl) with h | h | h
    · injection h with _ h2; cases h2
    · injection h with h1 _; injection h1 with h2 _; injection h2 with _ h3; cases h3
    · injection h with h1 _; injection h1 with h2 _; injection h2 with _ h3; cases h3

/-! ## `W` from `C` and `J` -/

section CJ

def P_cj : BTerm := cJ ⋄ cC ⋄ (cC ⋄ cJ)
def G_cj : BTerm := cC ⋄ (cC ⋄ (cC ⋄ (cC ⋄ P_cj ⋄ cC) ⋄ cC) ⋄ cC) ⋄ cC
def W_cj : BTerm := cC ⋄ G_cj

theorem W_cj_inBasis {bs : Basis} (hC : bs .C = true) (hJ : bs .J = true) : InBasis bs W_cj :=
  have hP : InBasis bs P_cj := ⟨⟨hJ, hC⟩, ⟨hC, hJ⟩⟩
  ⟨hC, ⟨⟨hC, ⟨⟨hC, ⟨⟨hC, ⟨⟨hC, hP⟩, hC⟩⟩, hC⟩⟩, hC⟩⟩, hC⟩⟩

/-- `C C y b c ↠ b c y`. -/
theorem CC_spec {bs : Basis} (hC : bs .C = true) (y b c : BTerm) : BSteps bs (cC ⋄ cC ⋄ y ⋄ b ⋄ c) (b ⋄ c ⋄ y) :=
  .step (.appL c (.C cC y b hC)) (.step (.C b y c hC) (.refl _))

/-- `C C y C ↠ C C y`. -/
theorem CCC_spec {bs : Basis} (hC : bs .C = true) (y : BTerm) : BSteps bs (cC ⋄ cC ⋄ y ⋄ cC) (cC ⋄ cC ⋄ y) :=
  .single (.C cC y cC hC)

/-- `J (C C y) C C C h ↠ h y y`. -/
theorem core_cj {bs : Basis} (hC : bs .C = true) (hJ : bs .J = true) (y h : BTerm) :
    BSteps bs (cJ ⋄ (cC ⋄ cC ⋄ y) ⋄ cC ⋄ cC ⋄ cC ⋄ h) ((h ⋄ y) ⋄ y) := by
  have s1 : BSteps bs (cJ ⋄ (cC ⋄ cC ⋄ y) ⋄ cC ⋄ cC ⋄ cC ⋄ h)
      ((cC ⋄ cC ⋄ y ⋄ cC) ⋄ ((cC ⋄ cC ⋄ y ⋄ cC) ⋄ cC) ⋄ h) :=
    .single (.appL h (.J (cC ⋄ cC ⋄ y) cC cC cC hJ))
  have q : BSteps bs ((cC ⋄ cC ⋄ y ⋄ cC) ⋄ cC) (cC ⋄ cC ⋄ y) :=
    (BSteps.appL cC (CCC_spec hC y)).trans (CCC_spec hC y)
  have s2 : BSteps bs ((cC ⋄ cC ⋄ y ⋄ cC) ⋄ ((cC ⋄ cC ⋄ y ⋄ cC) ⋄ cC) ⋄ h)
      (cC ⋄ cC ⋄ y ⋄ (cC ⋄ cC ⋄ y) ⋄ h) :=
    BSteps.appL h ((BSteps.appL _ (CCC_spec hC y)).trans (BSteps.appR _ q))
  exact s1.trans (s2.trans ((CC_spec hC y (cC ⋄ cC ⋄ y) h).trans (CC_spec hC y h y)))

/-- `P y C C ↠ J (C C y) C`. -/
theorem P_cj_spec {bs : Basis} (hC : bs .C = true) (hJ : bs .J = true) (y : BTerm) :
    BSteps bs (P_cj ⋄ y ⋄ cC ⋄ cC) (cJ ⋄ (cC ⋄ cC ⋄ y) ⋄ cC) :=
  .step (.appL cC (.J cC (cC ⋄ cJ) y cC hJ))
    (.step (.C (cC ⋄ cJ) (cC ⋄ cC ⋄ y) cC hC)
      (.step (.C cJ cC (cC ⋄ cC ⋄ y) hC) (.refl _)))

/-- `G y ↠ P y C C C C`. -/
theorem G_cj_spec {bs : Basis} (hC : bs .C = true) (y : BTerm) :
    BSteps bs (G_cj ⋄ y) (P_cj ⋄ y ⋄ cC ⋄ cC ⋄ cC ⋄ cC) :=
  .step (.C _ cC y hC)
    (.step (.appL cC (.C _ cC y hC))
      (.step (.appL cC (.appL cC (.C _ cC y hC)))
        (.step (.appL cC (.appL cC (.appL cC (.C P_cj cC y hC)))) (.refl _))))

/-- **`C` and `J` define `W`.** -/
theorem W_cj_spec {bs : Basis} (hC : bs .C = true) (hJ : bs .J = true) (x y : BTerm) : BSteps bs (W_cj ⋄ x ⋄ y) ((x ⋄ y) ⋄ y) :=
  (BSteps.single (.C G_cj x y hC)).trans
    ((BSteps.appL x (G_cj_spec hC y)).trans
      ((BSteps.appL x (BSteps.appL cC (BSteps.appL cC (P_cj_spec hC hJ y)))).trans
        (core_cj hC hJ y x)))

end CJ

/-! ## `S` from `B` and terms behaving as `C`, `W`; `J` from `B` and terms behaving as `S`, `C` -/

def S_of (c w : BTerm) : BTerm := cB ⋄ (cB ⋄ (cB ⋄ w) ⋄ c) ⋄ (cB ⋄ cB)

theorem S_of_spec {bs : Basis} (hB : bs .B = true) {c w : BTerm}
    (hc : ∀ x y z, BSteps bs (c ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y))
    (hw : ∀ x y, BSteps bs (w ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)) (x y z : BTerm) :
    BSteps bs (S_of c w ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) := by
  have h1 : BSteps bs (S_of c w ⋄ x ⋄ y) (w ⋄ (c ⋄ (cB ⋄ cB ⋄ x) ⋄ y)) :=
    .step (.appL y (.B (cB ⋄ (cB ⋄ w) ⋄ c) (cB ⋄ cB) x hB))
      (.step (.appL y (.B (cB ⋄ w) c (cB ⋄ cB ⋄ x) hB))
        (.step (.B w (c ⋄ (cB ⋄ cB ⋄ x)) y hB) (.refl _)))
  have h2 : BSteps bs (w ⋄ (c ⋄ (cB ⋄ cB ⋄ x) ⋄ y) ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) :=
    (hw _ z).trans
      ((BSteps.appL z (hc (cB ⋄ cB ⋄ x) y z)).trans
        (.step (.appL z (.appL y (.B cB x z hB)))
          (.step (.B (x ⋄ z) y z hB) (.refl _))))
  exact (BSteps.appL z h1).trans h2

def J_of2 (s c : BTerm) : BTerm := s ⋄ (cB ⋄ c ⋄ (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB))) ⋄ c

theorem J_of2_spec {bs : Basis} (hB : bs .B = true) {s c : BTerm}
    (hs : ∀ x y z, BSteps bs (s ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)))
    (hc : ∀ x y z, BSteps bs (c ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)) (x y z w : BTerm) :
    BSteps bs (J_of2 s c ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z)) := by
  have h1 : BSteps bs (J_of2 s c ⋄ x) (c ⋄ (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x) ⋄ (c ⋄ x)) :=
    (hs _ c x).trans (BSteps.appL (c ⋄ x) (.single (.B c _ x hB)))
  have h2 := hc (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x) (c ⋄ x) y
  have h3 : BSteps bs (cB ⋄ (cB ⋄ cB) ⋄ (cB ⋄ cB) ⋄ x ⋄ y) (cB ⋄ (cB ⋄ (x ⋄ y))) :=
    .step (.appL y (.B (cB ⋄ cB) (cB ⋄ cB) x hB))
      (.step (.B cB (cB ⋄ cB ⋄ x) y hB)
        (.step (.appR cB (.B cB x y hB)) (.refl _)))
  have h4 : BSteps bs (cB ⋄ (cB ⋄ (x ⋄ y)) ⋄ (c ⋄ x) ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z)) :=
    .step (.appL w (.B (cB ⋄ (x ⋄ y)) (c ⋄ x) z hB))
      (.step (.B (x ⋄ y) (c ⋄ x ⋄ z) w hB) (BSteps.appR (x ⋄ y) (hc x z w)))
  exact ((BSteps.appL w (BSteps.appL z (BSteps.appL y h1))).trans
    ((BSteps.appL w (BSteps.appL z h2)).trans
      ((BSteps.appL w (BSteps.appL z (BSteps.appL (c ⋄ x) h3))).trans h4)))

theorem S_of_inBasis {bs : Basis} (hB : bs .B = true) {c w : BTerm} (hc : InBasis bs c)
    (hw : InBasis bs w) : InBasis bs (S_of c w) :=
  ⟨⟨hB, ⟨⟨hB, ⟨hB, hw⟩⟩, hc⟩⟩, ⟨hB, hB⟩⟩

theorem J_of2_inBasis {bs : Basis} (hB : bs .B = true) {s c : BTerm} (hs : InBasis bs s)
    (hc : InBasis bs c) : InBasis bs (J_of2 s c) :=
  ⟨⟨hs, ⟨⟨hB, hc⟩, ⟨⟨hB, ⟨hB, hB⟩⟩, ⟨hB, hB⟩⟩⟩⟩, hc⟩

/-! ## The table for all seven combinators and every basis -/

/-- Definability of the combinator `X` by reduction. -/
def Def7 (X : Comb) (bs : Basis) : Prop :=
  match X with
  | .S => DefS bs
  | .B => DefB bs | .C => DefC bs | .W => DefW bs | .T => DefT bs | .I => DefI bs
  | .J => DefJ bs

/-- The criterion for `X`, in the membership bits `s b c w t i j` of the basis. -/
def pos7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  match X with
  | .S => s || (i && j) || (t && j) || (b && c && j) || (b && c && w) || (b && w && t)
  | .B => b || (i && j) || (t && j)
  | .C => c || (b && t) || (i && j) || (t && j)
  | .W => w || (c && j) || (s && c) || (i && j) || (t && j) || (s && t)
  | .T => t || (c && i) || (i && j)
  | .I => i
  | .J => j || (b && (s || w) && (c || t))

/-- Condition under which `X` is shown not definable. -/
def neg7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  match X with
  | .S => !s && ((!w && !j) || (!b && !j) || (!c && !t && !j) || (!b && !t && !i) ||
      (!c && !t && !i))
  | .B => !b && (!j || (!t && !i))
  | .C => !c && ((!t && !j) || (!t && !i) || (!b && !j))
  | .W => (!c && !w && !t && !j) || (!c && !w && !t && !i) || (!s && !w && !j)
  | .T => !t && (!i || (!c && !j))
  | .I => !i
  | .J => !j && (!b || (!c && !t) || (!s && !w))

theorem pos7_sound {bs : Basis} (X : Comb)
    (h : pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) : Def7 X bs := by
  cases X <;> simp only [pos7, Bool.or_eq_true, Bool.and_eq_true] at h
  · -- S
    rcases h with ((((hS | ⟨hI, hJ⟩) | ⟨hT, hJ⟩) | ⟨⟨hB, hC⟩, hJ⟩) | ⟨⟨hB, hC⟩, hW⟩) | ⟨⟨hB, hW⟩, hT⟩
    · exact ⟨cS, hS, fun x y z => .single (.S x y z hS)⟩
    · have hsub := sub_IJ hI hJ
      exact ⟨S_ij, inBasis_mono hsub S_ij_inBasis, fun x y z => bsteps_mono hsub (S_ij_spec x y z)⟩
    · exact ⟨S_tj, S_tj_inBasis hT hJ, S_tj_spec hT hJ⟩
    · exact ⟨S_of cC W_cj, S_of_inBasis hB hC (W_cj_inBasis hC hJ),
        S_of_spec hB (fun x y z => .single (.C x y z hC)) (W_cj_spec hC hJ)⟩
    · exact ⟨S_of cC cW, S_of_inBasis hB hC hW,
        S_of_spec hB (fun x y z => .single (.C x y z hC)) (fun x y => .single (.W x y hW))⟩
    · exact ⟨S_of C_bt cW, S_of_inBasis hB (C_bt_inBasis hB hT) hW,
        S_of_spec hB (C_bt_spec hB hT) (fun x y => .single (.W x y hW))⟩
  · -- B
    rcases h with (h | h) | h
    · exact defB_of (.inl h)
    · exact defB_of (.inr (.inr h))
    · exact defB_of (.inr (.inl h))
  · -- C
    rcases h with ((h | h) | h) | h
    · exact defC_of (.inl h)
    · exact defC_of (.inr (.inl h))
    · exact defC_of (.inr (.inr (.inr h)))
    · exact defC_of (.inr (.inr (.inl h)))
  · -- W
    rcases h with ((((hW | ⟨hC, hJ⟩) | ⟨hS, hC⟩) | ⟨hI, hJ⟩) | ⟨hT, hJ⟩) | ⟨hS, hT⟩
    · exact ⟨cW, hW, fun x y => .single (.W x y hW)⟩
    · exact ⟨W_cj, W_cj_inBasis hC hJ, W_cj_spec hC hJ⟩
    · exact ⟨W_sc, ⟨hC, ⟨⟨hS, ⟨hC, hC⟩⟩, ⟨hC, hC⟩⟩⟩, W_sc_spec hS hC⟩
    · have hsub := sub_IJ hI hJ
      exact ⟨W_ij, inBasis_mono hsub W_ij_inBasis, fun x y => bsteps_mono hsub (W_ij_spec x y)⟩
    · exact ⟨W_tj, (S_tj_inBasis hT hJ).1.2.1.2.2, W_tj_spec hT hJ⟩
    · have hsub := sub_ST hS hT
      exact ⟨W_st, inBasis_mono hsub W_st_inBasis, fun x y => bsteps_mono hsub (W_st_spec x y)⟩
  · -- T
    rcases h with (h | h) | h
    · exact defT_of (.inl h)
    · exact defT_of (.inr (.inl h))
    · exact defT_of (.inr (.inr h))
  · -- I
    exact ⟨cI, h, fun x => .single (.I x h)⟩
  · -- J
    rcases h with hJ | ⟨⟨hB, hSW⟩, hCT⟩
    · exact ⟨cJ, hJ, fun x y z w => .single (.J x y z w hJ)⟩
    · obtain ⟨c, hcI, hcs⟩ : ∃ c, InBasis bs c ∧ ∀ x y z, BSteps bs (c ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y) := by
        rcases hCT with hC | hT
        · exact ⟨cC, hC, fun x y z => .single (.C x y z hC)⟩
        · exact ⟨C_bt, C_bt_inBasis hB hT, C_bt_spec hB hT⟩
      obtain ⟨s, hsI, hss⟩ :
          ∃ s, InBasis bs s ∧ ∀ x y z, BSteps bs (s ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z)) := by
        rcases hSW with hS | hW
        · exact ⟨cS, hS, fun x y z => .single (.S x y z hS)⟩
        · exact ⟨S_of c cW, S_of_inBasis hB hcI hW,
            S_of_spec hB hcs (fun x y => .single (.W x y hW))⟩
      exact ⟨J_of2 s c, J_of2_inBasis hB hsI hcI, J_of2_spec hB hss hcs⟩

theorem neg7_sound {bs : Basis} (X : Comb)
    (h : neg7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) : ¬ Def7 X bs := by
  cases X <;>
    simp only [neg7, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  · -- S
    rcases h with ⟨hS, (((⟨hW, hJ⟩ | ⟨hB, hJ⟩) | ⟨⟨hC, hT⟩, hJ⟩) | ⟨⟨hB, hT⟩, hI⟩) | ⟨⟨hC, hT⟩, hI⟩⟩
    · exact not_defS_linear hS hW hJ
    · exact not_defS_noBJ hS hB hJ
    · exact not_defS_noCTJ hS hC hT hJ
    · exact not_defS_noBTI hS hB hT hI
    · exact not_defS_noCTI hS hC hT hI
  · -- B
    rcases h with ⟨hB, hJ | ⟨hT, hI⟩⟩
    · exact not_defB_noJ hB hJ
    · exact not_defB_noTI hB hT hI
  · -- C
    rcases h with ⟨hC, (⟨hT, hJ⟩ | ⟨hT, hI⟩) | ⟨hB, hJ⟩⟩
    · exact not_defC_noTJ hC hT hJ
    · exact not_defC_noTI hC hT hI
    · exact not_defC_noBJ hB hC hJ
  · -- W
    rcases h with (⟨⟨⟨hC, hW⟩, hT⟩, hJ⟩ | ⟨⟨⟨hC, hW⟩, hT⟩, hI⟩) | ⟨⟨hS, hW⟩, hJ⟩
    · exact not_defW_noJ hC hW hT hJ
    · exact not_defW_noI hC hW hT hI
    · exact not_defW_linear hS hW hJ
  · -- T
    rcases h with ⟨hT, hI | ⟨hC, hJ⟩⟩
    · exact not_defT_noI hT hI
    · exact not_defT_noCJ hC hT hJ
  · -- I
    exact not_defI h
  · -- J
    rcases h with ⟨hJ, (hB | ⟨hC, hT⟩) | ⟨hS, hW⟩⟩
    · exact no_J_without_BJ hB hJ
    · exact not_defJ_noCT hC hT hJ
    · exact not_defJ_linear hS hW hJ

/-- **The table.**  For every basis and each of the seven combinators: the basis defines `X` by
reduction if and only if `pos7 X` holds of its membership bits. -/
theorem def7_iff (bs : Basis) (X : Comb) :
    Def7 X bs ↔ pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  constructor
  · intro h
    cases hp : pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) with
    | true => rfl
    | false =>
      have hn : neg7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
        revert hp
        cases X <;> cases bs .S <;> cases bs .B <;> cases bs .C <;> cases bs .W <;>
          cases bs .T <;> cases bs .I <;> cases bs .J <;> decide
      exact absurd h (neg7_sound X hn)
  · exact pos7_sound X

def combs7 : List Comb := [.S, .B, .C, .W, .T, .I, .J]
def bools : List Bool := [true, false]

/-- All 128 bases, as bit tuples `(s, b, c, w, t, i, j)`. -/
def bases7 : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  bools.flatMap fun s => bools.flatMap fun b => bools.flatMap fun c => bools.flatMap fun w =>
    bools.flatMap fun t => bools.flatMap fun i => bools.map fun j => (s, b, c, w, t, i, j)

def member7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  match X with
  | .S => s | .B => b | .C => c | .W => w | .T => t | .I => i | .J => j

/-- Counts read off the criterion `pos7`, which is definability by `def7_iff`: there are 128 bit
tuples and 448 pairs (basis, combinator outside it); `pos7` holds in 170 of them; for 47 bases it
holds of no combinator outside the basis (these include the empty basis and, vacuously, the full
one). -/
theorem table7_counts :
    bases7.length = 128 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j).length = 448 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j && pos7 X s b c w t i j).length = 170 ∧
    (bases7.filter fun (s, b, c, w, t, i, j) =>
      combs7.all fun X => member7 X s b c w t i j || !pos7 X s b c w t i j).length = 47 := by
  set_option maxRecDepth 100000 in
  decide

/-- The complete bases. A basis defines all seven combinators exactly when it has `I`, one of
`C`, `T`, `J`, one of `S`, `W`, `J`, and one of `B`, `J`: that is, when it lies in none of the
four bases `{S,B,W,I}`, `{B,C,T,I}`, `{S,C,W,T,I}`, `{S,B,C,W,T,J}`. -/
theorem complete7_iff (bs : Basis) :
    (∀ X, Def7 X bs) ↔
      (bs .I && (bs .C || bs .T || bs .J) && (bs .S || bs .W || bs .J) && (bs .B || bs .J))
        = true := by
  have key : ∀ s b c w t i j : Bool,
      (∀ X : Comb, pos7 X s b c w t i j = true) ↔
        (i && (c || t || j) && (s || w || j) && (b || j)) = true := by
    intro s b c w t i j
    constructor
    · intro h
      have hS := h .S; have hB := h .B; have hC := h .C; have hW := h .W
      have hT := h .T; have hI := h .I; have hJ := h .J
      revert hS hB hC hW hT hI hJ
      cases s <;> cases b <;> cases c <;> cases w <;> cases t <;> cases i <;> cases j <;> decide
    · intro h X
      revert h
      cases X <;> cases s <;> cases b <;> cases c <;> cases w <;> cases t <;> cases i <;>
        cases j <;> decide
  rw [← key]
  exact forall_congr' fun X => def7_iff bs X

/-! ## The table for conversion -/

/-- Definability of `S` by conversion, at distinct variables. -/
def ConvS (bs : Basis) : Prop :=
  ∃ F, InBasis bs F ∧ BConv bs (F ⋄ vx ⋄ vy ⋄ vz) ((vx ⋄ vz) ⋄ (vy ⋄ vz))

theorem convS_iff (bs : Basis) : ConvS bs ↔ DefS bs := by
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨F, hF, fun x y z => ?_⟩
    have r := bsteps_subst (ConvUpgrade.sub4 x y z z)
      (bconv_normal h (normal_of_varOnly (by simp [VarOnly])))
    simp only [subst, subst_closed _ hF] at r
    exact r
  · rintro ⟨F, hF, hs⟩
    exact ⟨F, hF, bconv_of_bsteps (hs vx vy vz)⟩

/-- Definability of `X` by conversion, at distinct variables. -/
def Conv7 (X : Comb) (bs : Basis) : Prop :=
  match X with
  | .S => ConvS bs
  | X => ConvUpgrade.DefConv X bs

/-- **The table, for conversion.** -/
theorem conv7_iff (bs : Basis) (X : Comb) :
    Conv7 X bs ↔ pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  rw [← def7_iff]
  cases X
  · exact convS_iff bs
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.B
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.C
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.W
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.T
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.I
  · exact ConvUpgrade.defconv_iff_def (bs := bs) Comb.J

end FullTable
