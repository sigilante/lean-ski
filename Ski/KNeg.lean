import Ski.KTable

/-!
# Eight combinators: negative results

* `pos7_of_def8`, `no_K_without_K`: a basis without `K` defines exactly what it defined in the
  calculus of seven, and does not define `K`.
* With `K` in the basis:
  * `not_def_noSWJ`: without `S`, `W`, `J` no count of a variable rises, so `W`, `S`, `J` are
    not defined;
  * `not_def_noSBJ`: without `S`, `B`, `J` every argument holds at most one distinct variable, so
    `B`, `S`, `J` are not defined;
  * `not_defI_BK`, `not_defI_TK`: inside `{B, K}` and inside `{T, K}`, `I` is not defined;
  * `not_def_BIK`: inside `{B, I, K}` the word only loses letters, so `T`, `C` are not defined;
  * `not_def_WIK`: inside `{W, I, K}` the word stays sorted, so `T`, `C` are not defined;
  * `not_defC_TIK`: inside `{T, I, K}`, `C` is not defined.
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

/-! ## Inside `{B, K}` and inside `{T, K}`: no `I` -/

/-- The variable `0` is the last argument, repeatedly, of closed functions. -/
def Rl : KTerm → Prop
  | .app f a => vcAll f = 0 ∧ (a = k0 ∨ Rl a)
  | _ => False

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

theorem rl_step {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false) (hW : bs .W = false)
    (hT : bs .T = false) (hI : bs .I = false) (hJ : bs .J = false) {t u : KTerm}
    (h : KStep bs t u) : Rl t → vcAll u = 0 ∨ Rl u := by
  induction h with
  | rule X x y z w h =>
    cases X
    · rw [hS] at h; cases h
    · intro ⟨hf, ha⟩
      simp only [vcAll] at hf
      exact .inr ⟨by omega, .inr ⟨by omega, ha⟩⟩
    · rw [hC] at h; cases h
    · rw [hW] at h; cases h
    · rw [hT] at h; cases h
    · rw [hI] at h; cases h
    · rw [hJ] at h; cases h
    · intro ⟨hf, _⟩
      simp only [vcAll] at hf
      exact .inl (show vcAll x = 0 by omega)
  | @appL f f' a s _ =>
    intro ⟨hf, ha⟩
    exact .inr ⟨vcAll_zero_step s hf, ha⟩
  | @appR f a a' s ih =>
    intro ⟨hf, ha⟩
    rcases ha with rfl | ha
    · exact (no_step_var s).elim
    · rcases ih ha with h0 | hr
      · exact .inl (by simp only [vcAll]; omega)
      · exact .inr ⟨hf, .inr hr⟩

/-- Inside `{B, K}`, `I` is not defined. -/
theorem not_defI_BK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false) (hW : bs .W = false)
    (hT : bs .T = false) (hI : bs .I = false) (hJ : bs .J = false) : ¬ Def8 .I bs := by
  rintro ⟨F, hF, hs⟩
  have key : ∀ {t u : KTerm}, KSteps bs t u → vcAll t = 0 ∨ Rl t → vcAll u = 0 ∨ Rl u := by
    intro t u h
    induction h with
    | refl _ => exact id
    | step s _ ih =>
      intro h
      rcases h with h | h
      · exact ih (.inl (vcAll_zero_step s h))
      · exact ih (rl_step hS hC hW hT hI hJ s h)
  rcases key (hs k0 k1 k2 k3) (.inr ⟨vcAll_closed hF, .inl rfl⟩) with h | h
  · simp [rhs, vcAll] at h
  · exact h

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

end KTable
