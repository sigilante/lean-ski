import Ski.KTable

/-!
# Eight combinators: negative results

* `pos7_of_def8`, `no_K_without_K`: a basis without `K` defines, of the seven, only what it
  defined in the calculus of seven (the converse is `def8_of_def7`), and does not define `K`.
* For any basis (the results are new when `K` is in it):
  * `not_def_noSWJ`: without `S`, `W`, `J` no count of a variable rises, so `W`, `S`, `J` are
    not defined;
  * `not_def_noSBJ`: without `S`, `B`, `J` every argument holds at most one distinct variable, so
    `B`, `S`, `J` are not defined;
  * `not_defI_BJK`, `not_defI_TK`: inside `{B, J, K}` and inside `{T, K}`, `I` is not defined;
  * `not_def_BIK`: inside `{B, I, K}` the word only loses letters, so `T`, `C` are not defined;
  * `not_defT_WIK`: inside `{W, I, K}` the word stays sorted, so `T` is not defined;
  * `not_defC_WTIK`: inside `{W, T, I, K}`, `C` is not defined: in a term whose arguments each
    hold at most one distinct variable, no step creates a `y` with an `x` and a `z` before it.
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-! ## Counting variables -/

def vc (v : Nat) : KTerm → Nat
  | .comb _ => 0
  | .var n => if n = v then 1 else 0
  | .app f a => vc v f + vc v a

def vcAll : KTerm → Nat
  | .comb _ => 0
  | .var _ => 1
  | .app f a => vcAll f + vcAll a

theorem vc_closed {bs : Basis8} (v : Nat) : ∀ {t : KTerm}, KIn bs t → vc v t = 0
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp only [vc, vc_closed v hf, vc_closed v ha]

theorem vcAll_closed {bs : Basis8} : ∀ {t : KTerm}, KIn bs t → vcAll t = 0
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp only [vcAll, vcAll_closed hf, vcAll_closed ha]

theorem vc_le_all (v : Nat) : ∀ t : KTerm, vc v t ≤ vcAll t
  | .comb _ => Nat.le_refl _
  | .var n => by simp only [vc, vcAll]; split <;> omega
  | .app f a => by
    have := vc_le_all v f; have := vc_le_all v a
    simp only [vc, vcAll]; omega

/-- No step creates a variable. -/
theorem vc_zero_step {bs : Basis8} (v : Nat) {t u : KTerm} (h : KStep bs t u) :
    vc v t = 0 → vc v u = 0 := by
  induction h with
  | rule X x y z w _ => cases X <;> simp only [ap, rhs, vc] <;> omega
  | appL a _ ih => intro h; simp only [vc] at h ⊢; have := ih (by omega); omega
  | appR f _ ih => intro h; simp only [vc] at h ⊢; have := ih (by omega); omega

/-! ## Bases without `K` -/

def unl : KTerm → BTerm
  | .comb .S => cS | .comb .B => cB | .comb .C => cC | .comb .W => cW | .comb .T => cT
  | .comb .I => cI | .comb .J => cJ | .comb .K => cI
  | .var n => .var n
  | .app f a => unl f ⋄ unl a

def KFree : KTerm → Prop
  | .comb c => c ≠ .K
  | .var _ => True
  | .app f a => KFree f ∧ KFree a

/-- The basis of the old calculus with the same members. -/
def dn (bs : Basis8) : Basis := fun c => bs (e8 c)

theorem kfree_of_kin {bs : Basis8} (hK : bs .K = false) : ∀ {t : KTerm}, KIn bs t → KFree t
  | .comb c, h => by
    intro hc; subst hc
    have h' : bs .K = true := h
    rw [hK] at h'; cases h'
  | .var _, _ => trivial
  | .app _ _, ⟨hf, ha⟩ => ⟨kfree_of_kin hK hf, kfree_of_kin hK ha⟩

theorem inb_unl {bs : Basis8} : ∀ {t : KTerm}, KIn bs t → KFree t → InBasis (dn bs) (unl t)
  | .comb c, h, hf => by cases c <;> first | exact h | exact absurd rfl hf
  | .var _, h, _ => h.elim
  | .app _ _, ⟨hf, ha⟩, ⟨kf, ka⟩ => ⟨inb_unl hf kf, inb_unl ha ka⟩

theorem bstep_of_kstep {bs : Basis8} (hK : bs .K = false) {t u : KTerm} (h : KStep bs t u) :
    KFree t → BStep (dn bs) (unl t) (unl u) ∧ KFree u := by
  induction h with
  | rule X x y z w h =>
    cases X
    · exact fun ⟨⟨⟨_, fx⟩, fy⟩, fz⟩ => ⟨.S _ _ _ h, ⟨fx, fz⟩, fy, fz⟩
    · exact fun ⟨⟨⟨_, fx⟩, fy⟩, fz⟩ => ⟨.B _ _ _ h, fx, fy, fz⟩
    · exact fun ⟨⟨⟨_, fx⟩, fy⟩, fz⟩ => ⟨.C _ _ _ h, ⟨fx, fz⟩, fy⟩
    · exact fun ⟨⟨_, fx⟩, fy⟩ => ⟨.W _ _ h, ⟨fx, fy⟩, fy⟩
    · exact fun ⟨⟨_, fx⟩, fy⟩ => ⟨.T _ _ h, fy, fx⟩
    · exact fun ⟨_, fx⟩ => ⟨.I _ h, fx⟩
    · exact fun ⟨⟨⟨⟨_, fx⟩, fy⟩, fz⟩, fw⟩ => ⟨.J _ _ _ _ h, ⟨fx, fy⟩, ⟨fx, fw⟩, fz⟩
    · rw [hK] at h; cases h
  | appL a _ ih => exact fun ⟨ff, fa⟩ => ⟨.appL _ (ih ff).1, (ih ff).2, fa⟩
  | appR f _ ih => exact fun ⟨ff, fa⟩ => ⟨.appR _ (ih fa).1, ff, (ih fa).2⟩

theorem bsteps_of_ksteps {bs : Basis8} (hK : bs .K = false) {t u : KTerm} (h : KSteps bs t u) :
    KFree t → BSteps (dn bs) (unl t) (unl u) := by
  induction h with
  | refl _ => exact fun _ => .refl _
  | step s _ ih => exact fun hf => .step (bstep_of_kstep hK s hf).1 (ih (bstep_of_kstep hK s hf).2)

/-- A basis without `K` defines, of the seven, only what the old table allows. -/
theorem pos7_of_def8 {bs : Basis8} (hK : bs .K = false) (X : Comb) (h : Def8 (e8 X) bs) :
    pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
  obtain ⟨F, hF, hs⟩ := h
  have kf := kfree_of_kin hK hF
  have ib := inb_unl hF kf
  refine (conv7_iff (dn bs) X).1 ?_
  cases X
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨⟨kf, trivial⟩, trivial⟩, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨⟨kf, trivial⟩, trivial⟩, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨⟨kf, trivial⟩, trivial⟩, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨kf, trivial⟩, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨kf, trivial⟩, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨kf, trivial⟩)⟩
  · exact ⟨unl F, ib, bconv_of_bsteps
      (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨⟨⟨kf, trivial⟩, trivial⟩, trivial⟩, trivial⟩)⟩

/-- A basis without `K` does not define `K`. -/
theorem no_K_without_K {bs : Basis8} (hK : bs .K = false) : ¬ Def8 .K bs := by
  rintro ⟨F, hF, hs⟩
  have kf := kfree_of_kin hK hF
  exact no_K_in_nonerasing (dn bs) (unl F) (inb_unl hF kf)
    (bsteps_of_ksteps hK (hs k0 k1 k2 k3) ⟨⟨kf, trivial⟩, trivial⟩)

/-! ## Without `S`, `W`, `J`: no count rises -/

theorem vc_step_noSWJ {bs : Basis8} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) (v : Nat) {t u : KTerm} (h : KStep bs t u) : vc v u ≤ vc v t := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · simp only [ap, rhs, vc]; omega
    · simp only [ap, rhs, vc]; omega
    · rw [hW] at h; cases h
    · simp only [ap, rhs, vc]; omega
    · simp only [ap, rhs, vc]; omega
    · rw [hJ] at h; cases h
    · simp only [ap, rhs, vc]; omega
  | appL a _ ih => simp only [vc]; omega
  | appR f _ ih => simp only [vc]; omega

theorem vc_steps_noSWJ {bs : Basis8} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) (v : Nat) {t u : KTerm} (h : KSteps bs t u) : vc v u ≤ vc v t := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step s _ ih => exact Nat.le_trans ih (vc_step_noSWJ hS hW hJ v s)

/-- Without `S`, `W`, `J` a basis defines none of `S`, `W`, `J`. -/
theorem not_def_noSWJ {bs : Basis8} (hS : bs .S = false) (hW : bs .W = false)
    (hJ : bs .J = false) (X : Comb8) (hX : X = .S ∨ X = .W ∨ X = .J) : ¬ Def8 X bs := by
  rintro ⟨F, hF, hs⟩
  rcases hX with rfl | rfl | rfl
  · have := vc_steps_noSWJ hS hW hJ 2 (hs k0 k1 k2 k3)
    simp [ap, rhs, vc, vc_closed 2 hF] at this
  · have := vc_steps_noSWJ hS hW hJ 1 (hs k0 k1 k2 k3)
    simp [ap, rhs, vc, vc_closed 1 hF] at this
  · have := vc_steps_noSWJ hS hW hJ 0 (hs k0 k1 k2 k3)
    simp [ap, rhs, vc, vc_closed 0 hF] at this

/-! ## Without `S`, `B`, `J`: an argument holds one distinct variable -/

def OneVar8 (a : KTerm) : Prop := ∀ i j, 1 ≤ vc i a → 1 ≤ vc j a → i = j

def ArgOne8 : KTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app f a => ArgOne8 f ∧ ArgOne8 a ∧ OneVar8 a

theorem oneVar8_step {bs : Basis8} {a a' : KTerm} (h : KStep bs a a') (ha : OneVar8 a) :
    OneVar8 a' := by
  intro i j hi hj
  refine ha i j ?_ ?_
  · cases hz : vc i a with
    | zero => rw [vc_zero_step i h hz] at hi; omega
    | succ n => omega
  · cases hz : vc j a with
    | zero => rw [vc_zero_step j h hz] at hj; omega
    | succ n => omega

theorem argOne8_closed {bs : Basis8} : ∀ {t : KTerm}, KIn bs t → ArgOne8 t
  | .comb _, _ => trivial
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ =>
    ⟨argOne8_closed hf, argOne8_closed ha, fun i _ hi _ => by rw [vc_closed i ha] at hi; omega⟩

theorem oneVar8_var (n : Nat) : OneVar8 (.var n) := by
  intro i j hi hj
  simp only [vc] at hi hj
  split at hi <;> split at hj <;> omega

theorem argOne8_step {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hJ : bs .J = false) {t u : KTerm} (h : KStep bs t u) (ht : ArgOne8 t) : ArgOne8 u := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · rw [hB] at h; cases h
    · obtain ⟨⟨⟨_, ax, _⟩, ay, oy⟩, az, oz⟩ := ht
      exact ⟨⟨ax, az, oz⟩, ay, oy⟩
    · obtain ⟨⟨_, ax, _⟩, ay, oy⟩ := ht
      exact ⟨⟨ax, ay, oy⟩, ay, oy⟩
    · obtain ⟨⟨_, ax, ox⟩, ay, _⟩ := ht
      exact ⟨ay, ax, ox⟩
    · exact ht.2.1
    · rw [hJ] at h; cases h
    · exact ht.1.2.1
  | appL a _ ih => exact ⟨ih ht.1, ht.2.1, ht.2.2⟩
  | appR f s ih => exact ⟨ht.1, ih ht.2.1, oneVar8_step s ht.2.2⟩

theorem argOne8_steps {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hJ : bs .J = false) {t u : KTerm} (h : KSteps bs t u) (ht : ArgOne8 t) : ArgOne8 u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (argOne8_step hS hB hJ s ht)

/-- Without `S`, `B`, `J` a basis defines none of `S`, `B`, `J`. -/
theorem not_def_noSBJ {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hJ : bs .J = false) (X : Comb8) (hX : X = .S ∨ X = .B ∨ X = .J) : ¬ Def8 X bs := by
  rintro ⟨F, hF, hs⟩
  have aF := argOne8_closed hF
  rcases hX with rfl | rfl | rfl
  · have h := argOne8_steps hS hB hJ (hs k0 k1 k2 k3)
      ⟨⟨⟨aF, trivial, oneVar8_var 0⟩, trivial, oneVar8_var 1⟩, trivial, oneVar8_var 2⟩
    have := h.2.2 1 2 (by simp [vc]) (by simp [vc])
    omega
  · have h := argOne8_steps hS hB hJ (hs k0 k1 k2 k3)
      ⟨⟨⟨aF, trivial, oneVar8_var 0⟩, trivial, oneVar8_var 1⟩, trivial, oneVar8_var 2⟩
    have := h.2.2 1 2 (by simp [vc]) (by simp [vc])
    omega
  · have h := argOne8_steps hS hB hJ (hs k0 k1 k2 k3)
      ⟨⟨⟨⟨aF, trivial, oneVar8_var 0⟩, trivial, oneVar8_var 1⟩, trivial, oneVar8_var 2⟩,
        trivial, oneVar8_var 3⟩
    have := h.2.2 0 2 (by simp [vc]) (by simp [vc])
    omega

/-! ## Inside `{B, J, K}` and inside `{T, K}`: no `I` -/

theorem vcAll_zero_step {bs : Basis8} {t u : KTerm} (h : KStep bs t u) :
    vcAll t = 0 → vcAll u = 0 := by
  induction h with
  | rule X x y z w _ => cases X <;> simp only [ap, rhs, vcAll] <;> omega
  | appL a _ ih => intro h; simp only [vcAll] at h ⊢; have := ih (by omega); omega
  | appR f _ ih => intro h; simp only [vcAll] at h ⊢; have := ih (by omega); omega

theorem no_step_var {bs : Basis8} {n : Nat} {u : KTerm} (h : KStep bs (.var n) u) : False := by
  generalize ht : KTerm.var n = t at h
  cases h with
  | rule X x y z w _ => cases X <;> cases ht
  | appL _ _ => cases ht
  | appR _ _ => cases ht

/-- The term has no variable `0`, or is a function without it applied to anything. -/
def PZ (t : KTerm) : Prop := vc 0 t = 0 ∨ ∃ P Z, t = P ◦ Z ∧ vc 0 P = 0

theorem pz_step {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false) (hW : bs .W = false)
    (hT : bs .T = false) (hI : bs .I = false) {t u : KTerm} (h : KStep bs t u) (ht : PZ t) :
    PZ u := by
  rcases ht with h0 | ⟨P, Z, rfl, hP⟩
  · exact .inl (vc_zero_step 0 h h0)
  · generalize ht : P ◦ Z = t at h
    cases h with
    | rule X x y z w h =>
      cases X
      · rw [hS] at h; cases h
      · simp only [ap, KTerm.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [vc] at hP
        exact .inr ⟨_, _, rfl, by omega⟩
      · rw [hC] at h; cases h
      · rw [hW] at h; cases h
      · rw [hT] at h; cases h
      · rw [hI] at h; cases h
      · simp only [ap, KTerm.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [vc] at hP
        exact .inr ⟨_, _, rfl, by simp only [vc]; omega⟩
      · simp only [ap, KTerm.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [vc] at hP
        exact .inl (show vc 0 x = 0 by omega)
    | appL a s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact .inr ⟨_, _, rfl, vc_zero_step 0 s hP⟩
    | appR g s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact .inr ⟨_, _, rfl, hP⟩

/-- Inside `{B, J, K}`, `I` is not defined. -/
theorem not_defI_BJK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hI : bs .I = false) : ¬ Def8 .I bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → PZ t → PZ u := by
    intro t u h
    induction h with
    | refl _ => exact id
    | step s _ ih => exact fun h => ih (pz_step hS hC hW hT hI s h)
  rcases key (hs k0 k1 k2 k3) (.inr ⟨F, k0, rfl, vc_closed 0 hF⟩) with h | ⟨P, Z, h, _⟩
  · simp [rhs, vc] at h
  · simp [rhs] at h

/-- The term is closed, or a closed function applied to the variable `0`, or the variable `0`
applied to a closed term. -/
def Tl (t : KTerm) : Prop :=
  vcAll t = 0 ∨ (∃ f, t = f ◦ k0 ∧ vcAll f = 0) ∨ (∃ a, t = k0 ◦ a ∧ vcAll a = 0)

theorem tl_step {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false) (hC : bs .C = false)
    (hW : bs .W = false) (hI : bs .I = false) (hJ : bs .J = false) {t u : KTerm}
    (h : KStep bs t u) (ht : Tl t) : Tl u := by
  rcases ht with h0 | ⟨f, rfl, hf⟩ | ⟨a, rfl, ha⟩
  · exact .inl (vcAll_zero_step h h0)
  · generalize ht : f ◦ k0 = t at h
    cases h with
    | rule X x y z w h =>
      cases X
      · rw [hS] at h; cases h
      · rw [hB] at h; cases h
      · rw [hC] at h; cases h
      · rw [hW] at h; cases h
      · simp only [ap, KTerm.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [vcAll] at hf
        exact .inr (.inr ⟨x, rfl, by omega⟩)
      · rw [hI] at h; cases h
      · rw [hJ] at h; cases h
      · simp only [ap, KTerm.app.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [vcAll] at hf
        exact .inl (show vcAll x = 0 by omega)
    | appL a s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact .inr (.inl ⟨_, rfl, vcAll_zero_step s hf⟩)
    | appR g s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact (no_step_var s).elim
  · generalize ht : k0 ◦ a = t at h
    cases h with
    | rule X x y z w h => cases X <;> simp [ap] at ht
    | appL b s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact (no_step_var s).elim
    | appR g s =>
      simp only [KTerm.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact .inr (.inr ⟨_, rfl, vcAll_zero_step s ha⟩)

/-- Inside `{T, K}`, `I` is not defined. -/
theorem not_defI_TK {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false) (hC : bs .C = false)
    (hW : bs .W = false) (hI : bs .I = false) (hJ : bs .J = false) : ¬ Def8 .I bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → Tl t → Tl u := by
    intro t u h
    induction h with
    | refl _ => exact id
    | step s _ ih => exact fun h => ih (tl_step hS hB hC hW hI hJ s h)
  rcases key (hs k0 k1 k2 k3) (.inr (.inl ⟨F, rfl, vcAll_closed hF⟩)) with h | ⟨f, h, _⟩ | ⟨a, h, _⟩
  · simp [rhs, vcAll] at h
  · simp [rhs] at h
  · simp [rhs] at h

/-! ## The word, and bases inside `{B, I, K}` and `{W, I, K}` -/

/-- The variables of a term from left to right. -/
def word8 : KTerm → List Nat
  | .comb _ => []
  | .var n => [n]
  | .app f a => word8 f ++ word8 a

theorem mem_word8 (a : Nat) : ∀ t : KTerm, a ∈ word8 t ↔ 1 ≤ vc a t
  | .comb _ => ⟨fun h => absurd h (List.not_mem_nil), fun h => absurd (show 1 ≤ 0 from h) (by decide)⟩
  | .var n => by
    constructor
    · intro h
      have e : a = n := List.eq_of_mem_singleton h
      show 1 ≤ (if n = a then 1 else 0)
      rw [if_pos e.symm]
      exact Nat.le_refl 1
    · intro h
      by_cases e : n = a
      · rw [e]; exact List.mem_cons_self ..
      · have h' : 1 ≤ (if n = a then 1 else 0) := h
        rw [if_neg e] at h'
        exact absurd h' (by decide)
  | .app f x => by
    constructor
    · intro h
      show 1 ≤ vc a f + vc a x
      rcases List.mem_append.1 h with h | h
      · have := (mem_word8 a f).1 h; omega
      · have := (mem_word8 a x).1 h; omega
    · intro h
      have h' : 1 ≤ vc a f + vc a x := h
      by_cases hf : 1 ≤ vc a f
      · exact List.mem_append.2 (.inl ((mem_word8 a f).2 hf))
      · exact List.mem_append.2 (.inr ((mem_word8 a x).2 (by omega)))

theorem word8_closed {bs : Basis8} : ∀ {t : KTerm}, KIn bs t → word8 t = []
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp only [word8, word8_closed hf, word8_closed ha, List.append_nil]

theorem word_step_BIK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hJ : bs .J = false) {t u : KTerm}
    (h : KStep bs t u) : List.Sublist (word8 u) (word8 t) := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · simp [ap, rhs, word8]
    · rw [hC] at h; cases h
    · rw [hW] at h; cases h
    · rw [hT] at h; cases h
    · simp [ap, rhs, word8]
    · rw [hJ] at h; cases h
    · simp [ap, rhs, word8]
  | appL a _ ih => exact List.Sublist.append ih (List.Sublist.refl _)
  | appR f _ ih => exact List.Sublist.append (List.Sublist.refl _) ih

/-- Inside `{B, I, K}`, `T` and `C` are not defined. -/
theorem not_def_BIK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hJ : bs .J = false) (X : Comb8)
    (hX : X = .T ∨ X = .C) : ¬ Def8 X bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → List.Sublist (word8 u) (word8 t) := by
    intro t u h
    induction h with
    | refl _ => exact List.Sublist.refl _
    | step s _ ih => exact ih.trans (word_step_BIK hS hC hW hT hJ s)
  have h := key (hs k0 k1 k2 k3)
  rcases hX with rfl | rfl
  · have p : (word8 (ap .T F k0 k1 k2 k3)).Pairwise (· ≤ ·) := by
      simp [ap, word8, word8_closed hF]
    have := p.sublist h
    simp [rhs, word8] at this
  · have p : (word8 (ap .C F k0 k1 k2 k3)).Pairwise (· ≤ ·) := by
      simp [ap, word8, word8_closed hF]
    have := p.sublist h
    simp [rhs, word8] at this

/-- The second word is a sublist of the first, or the first with a constant factor doubled. -/
def Rel (l l' : List Nat) : Prop :=
  List.Sublist l' l ∨
    ∃ A m R, l = A ++ m ++ R ∧ l' = A ++ m ++ m ++ R ∧ ∀ a, a ∈ m → ∀ b, b ∈ m → a = b

theorem Rel.right {l l' : List Nat} (R' : List Nat) (h : Rel l l') : Rel (l ++ R') (l' ++ R') := by
  rcases h with h | ⟨A, m, R, h1, h2, hc⟩
  · exact Or.inl (List.Sublist.append h (List.Sublist.refl _))
  · exact Or.inr ⟨A, m, R ++ R', by simp [h1], by simp [h2], hc⟩

theorem Rel.left {l l' : List Nat} (A' : List Nat) (h : Rel l l') : Rel (A' ++ l) (A' ++ l') := by
  rcases h with h | ⟨A, m, R, h1, h2, hc⟩
  · exact Or.inl (List.Sublist.append (List.Sublist.refl _) h)
  · exact Or.inr ⟨A' ++ A, m, R, by simp [h1], by simp [h2], hc⟩

theorem sorted_rel {l l' : List Nat} (h : Rel l l') (hs : l.Pairwise (· ≤ ·)) :
    l'.Pairwise (· ≤ ·) := by
  rcases h with h | ⟨A, m, R, rfl, rfl, hc⟩
  · exact hs.sublist h
  · simp only [List.append_assoc, List.pairwise_append, List.mem_append] at hs ⊢
    obtain ⟨hA, ⟨hm, hR, hmR⟩, hAx⟩ := hs
    exact ⟨hA, ⟨hm, ⟨hm, hR, hmR⟩, fun a ha b hb =>
      hb.elim (fun h => Nat.le_of_eq (hc a ha b h)) (hmR a ha b)⟩,
      fun a ha b hb => hAx a ha b (hb.elim .inl (fun h => h.elim .inl .inr))⟩

theorem word_step_WIK {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false) {t u : KTerm}
    (h : KStep bs t u) (ha : ArgOne8 t) : Rel (word8 t) (word8 u) := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · rw [hB] at h; cases h
    · rw [hC] at h; cases h
    · refine Or.inr ⟨word8 x, word8 y, [], by simp [ap, word8], by simp [rhs, word8], ?_⟩
      intro a ha' b hb'
      exact ha.2.2 a b ((mem_word8 a y).1 ha') ((mem_word8 b y).1 hb')
    · rw [hT] at h; cases h
    · exact Or.inl (by simp [ap, rhs, word8])
    · rw [hJ] at h; cases h
    · exact Or.inl (by simp [ap, rhs, word8])
  | appL a _ ih => exact (ih ha.1).right _
  | appR f _ ih => exact (ih ha.2.1).left _

/-- Inside `{W, I, K}`, `T` is not defined. -/
theorem not_defT_WIK {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hC : bs .C = false) (hT : bs .T = false) (hJ : bs .J = false) : ¬ Def8 .T bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → ArgOne8 t → (word8 t).Pairwise (· ≤ ·) →
      (word8 u).Pairwise (· ≤ ·) := by
    intro t u h
    induction h with
    | refl _ => exact fun _ p => p
    | step s _ ih =>
      exact fun a p =>
        ih (argOne8_step hS hB hJ s a) (sorted_rel (word_step_WIK hS hB hC hT hJ s a) p)
  have := key (hs k0 k1 k2 k3)
    ⟨⟨argOne8_closed hF, trivial, oneVar8_var 0⟩, trivial, oneVar8_var 1⟩
    (by simp [ap, word8, word8_closed hF])
  simp [rhs, word8] at this

/-! ## Inside `{W, T, I, K}`: no `C` -/

/-- A state of the scan of a word: a `0` seen, a `2` seen, and a `1` seen after both. -/
abbrev St := Bool × Bool × Bool

def stp (v : Nat) (s : St) : St :=
  match v with
  | 0 => (true, s.2.1, s.2.2)
  | 1 => (s.1, s.2.1, s.2.2 || (s.1 && s.2.1))
  | 2 => (s.1, true, s.2.2)
  | _ => s

def run (l : List Nat) (s : St) : St := l.foldl (fun s v => stp v s) s

def st0 : St := (false, false, false)

theorem run_append (l1 l2 : List Nat) (s : St) : run (l1 ++ l2) s = run l2 (run l1 s) := by
  simp [run, List.foldl_append]

def sle (s s' : St) : Prop :=
  (s.1 = true → s'.1 = true) ∧ (s.2.1 = true → s'.2.1 = true) ∧ (s.2.2 = true → s'.2.2 = true)

theorem stp_mono (v : Nat) {s s' : St} (h : sle s s') : sle (stp v s) (stp v s') := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := s'
  obtain ⟨h1, h2, h3⟩ := h
  rcases v with _ | _ | _ | v <;> simp only [stp, sle] at * <;>
    cases a <;> cases b <;> cases c <;> simp_all

theorem sle_stp (v : Nat) (s : St) : sle s (stp v s) := by
  obtain ⟨a, b, c⟩ := s
  rcases v with _ | _ | _ | v <;> simp [stp, sle] <;> exact fun h => Or.inl h

theorem run_mono : ∀ (l : List Nat) {s s' : St}, sle s s' → sle (run l s) (run l s')
  | [], _, _, h => h
  | v :: l, _, _, h => run_mono l (stp_mono v h)

theorem sle_run : ∀ (l : List Nat) (s : St), sle s (run l s)
  | [], _ => ⟨id, id, id⟩
  | v :: l, s => by
    have h1 := sle_stp v s
    have h2 := sle_run l (stp v s)
    exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩

theorem stp_idem (v : Nat) (s : St) : stp v (stp v s) = stp v s := by
  obtain ⟨a, b, c⟩ := s
  rcases v with _ | _ | _ | v <;> simp only [stp] <;> cases a <;> cases b <;> cases c <;> rfl

theorem run_replicate_succ (v : Nat) : ∀ (k : Nat) (s : St),
    run (List.replicate (k + 1) v) s = stp v s
  | 0, _ => rfl
  | k + 1, s => by
    have := run_replicate_succ v k (stp v s)
    rw [stp_idem] at this
    exact this

theorem stp_comm0 (a b : Nat) : stp a (stp b st0) = stp b (stp a st0) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rfl

theorem const_replicate {l : List Nat} (h : ∀ a, a ∈ l → ∀ b, b ∈ l → a = b) :
    ∃ k v, l = List.replicate k v := by
  cases l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a l' =>
    refine ⟨(a :: l').length, a, List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩⟩
    exact h b hb a (List.mem_cons_self ..)

theorem word_const {a : KTerm} (h : OneVar8 a) : ∃ k v, word8 a = List.replicate k v :=
  const_replicate fun x hx y hy => h x y ((mem_word8 x a).1 hx) ((mem_word8 y a).1 hy)

/-- In a term whose arguments each hold at most one distinct variable (`ArgOne8`), a step inside
`{W, T, I, K}` does not create a `1` with a `0` and a `2` before it: if the word after the step
has one, so has the word before. -/
theorem acc_step {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false) (hC : bs .C = false)
    (hJ : bs .J = false) {t u : KTerm} (h : KStep bs t u) (ha : ArgOne8 t) :
    ∀ R, (run R (run (word8 u) st0)).2.2 = true → (run R (run (word8 t) st0)).2.2 = true := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · rw [hB] at h; cases h
    · rw [hC] at h; cases h
    · obtain ⟨k, v, hk⟩ := word_const ha.2.2
      intro R
      simp only [ap, rhs, word8, List.nil_append, run_append, hk]
      cases k with
      | zero => exact id
      | succ k => rw [run_replicate_succ, run_replicate_succ, stp_idem]; exact id
    · obtain ⟨i, a, hi⟩ := word_const ha.1.2.2
      obtain ⟨j, b, hj⟩ := word_const ha.2.2
      intro R
      simp only [ap, rhs, word8, List.nil_append, run_append, hi, hj]
      cases i with
      | zero => cases j <;> exact id
      | succ i =>
        cases j with
        | zero => exact id
        | succ j =>
          rw [run_replicate_succ, run_replicate_succ, run_replicate_succ, run_replicate_succ,
            stp_comm0]
          exact id
    · intro R
      simp only [ap, rhs, word8, List.nil_append]
      exact id
    · rw [hJ] at h; cases h
    · intro R
      simp only [ap, rhs, word8, List.nil_append, run_append]
      exact (run_mono R (sle_run (word8 y) _)).2.2
  | appL a _ ih =>
    intro R
    have := ih ha.1 (word8 a ++ R)
    simp only [word8, run_append] at this ⊢
    exact this
  | @appR f a a' s _ =>
    intro R
    obtain ⟨k, v, hk⟩ := word_const ha.2.2
    obtain ⟨k', v', hk'⟩ := word_const (oneVar8_step s ha.2.2)
    simp only [word8, run_append, hk, hk']
    cases k' with
    | zero => exact (run_mono R (sle_run _ _)).2.2
    | succ k' =>
      have m' : v' ∈ word8 a' := by rw [hk']; simp
      have m : v' ∈ word8 a := by
        rw [mem_word8] at m' ⊢
        cases hz : vc v' a with
        | zero => rw [vc_zero_step v' s hz] at m'; omega
        | succ n => omega
      rw [hk, List.mem_replicate] at m
      obtain ⟨hk0, rfl⟩ := m
      cases k with
      | zero => exact absurd rfl hk0
      | succ k => rw [run_replicate_succ, run_replicate_succ]; exact id

/-- Inside `{W, T, I, K}`, `C` is not defined. -/
theorem not_defC_WTIK {bs : Basis8} (hS : bs .S = false) (hB : bs .B = false)
    (hC : bs .C = false) (hJ : bs .J = false) : ¬ Def8 .C bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → ArgOne8 t →
      (run (word8 u) st0).2.2 = true → (run (word8 t) st0).2.2 = true := by
    intro t u h
    induction h with
    | refl _ => exact fun _ h => h
    | step s _ ih =>
      exact fun a h => acc_step hS hB hC hJ s a [] (ih (argOne8_step hS hB hJ s a) h)
  have := key (hs k0 k1 k2 k3)
    ⟨⟨⟨argOne8_closed hF, trivial, oneVar8_var 0⟩, trivial, oneVar8_var 1⟩, trivial,
      oneVar8_var 2⟩ rfl
  simp [ap, word8, word8_closed hF, run, stp, st0] at this

end KTable
