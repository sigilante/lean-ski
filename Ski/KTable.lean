import Ski.TypedLogic

/-!
# Eight combinators: adding `K`

A second calculus, with its own types, for `S, B, C, W, T, I, J, K`.  `WeakBases.Comb` has seven
constructors and many modules take cases on it and on `BStep`, so `K` is not added there.  The
old results are carried over by the embedding `lift : BTerm → KTerm`: steps transfer forwards
(`ksteps_of_bsteps`, `def8_of_def7`), and for a basis without `K` definability transfers back
(`pos7_of_def8`), because a reduction that starts without `K` stays without `K`.

* One constructor `KStep.rule` serves all eight rules (`ap`, `rhs`).
* `def8_of_vars`: a definition at the variables `0`–`3` is a definition at all arguments.
* `Def8.trans`: if `bs` defines every member of `H` and `H` defines `X`, then `bs` defines `X`.
* `clo`, `clo_sound`: the closure of a basis under a list of rules, sound for any notion with
  `self` and `trans`.
* `urules`, `upos8_sound`: the positive half of the untyped table.
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-! ## The calculus -/

inductive Comb8
  | S | B | C | W | T | I | J | K
  deriving DecidableEq, Repr

inductive KTerm
  | comb (c : Comb8)
  | var (n : Nat)
  | app (f a : KTerm)
  deriving DecidableEq, Repr

infixl:70 " ◦ " => KTerm.app

abbrev Basis8 := Comb8 → Bool

abbrev k0 : KTerm := .var 0
abbrev k1 : KTerm := .var 1
abbrev k2 : KTerm := .var 2
abbrev k3 : KTerm := .var 3
abbrev kS : KTerm := .comb .S
abbrev kB : KTerm := .comb .B
abbrev kC : KTerm := .comb .C
abbrev kW : KTerm := .comb .W
abbrev kT : KTerm := .comb .T
abbrev kI : KTerm := .comb .I
abbrev kJ : KTerm := .comb .J
abbrev kK : KTerm := .comb .K

/-- `F` applied to as many of `x y z w` as the rule of `X` takes. -/
def ap (X : Comb8) (F x y z w : KTerm) : KTerm :=
  match X with
  | .S => F ◦ x ◦ y ◦ z
  | .B => F ◦ x ◦ y ◦ z
  | .C => F ◦ x ◦ y ◦ z
  | .W => F ◦ x ◦ y
  | .T => F ◦ x ◦ y
  | .I => F ◦ x
  | .J => F ◦ x ◦ y ◦ z ◦ w
  | .K => F ◦ x ◦ y

/-- The right-hand side of the rule of `X`. -/
def rhs (X : Comb8) (x y z w : KTerm) : KTerm :=
  match X with
  | .S => x ◦ z ◦ (y ◦ z)
  | .B => x ◦ (y ◦ z)
  | .C => x ◦ z ◦ y
  | .W => x ◦ y ◦ y
  | .T => y ◦ x
  | .I => x
  | .J => x ◦ y ◦ (x ◦ w ◦ z)
  | .K => x

/-- One step, at any position, of a combinator of `bs`. -/
inductive KStep (bs : Basis8) : KTerm → KTerm → Prop
  | rule (X : Comb8) (x y z w : KTerm) (h : bs X = true) :
      KStep bs (ap X (.comb X) x y z w) (rhs X x y z w)
  | appL {f f' : KTerm} (a : KTerm) : KStep bs f f' → KStep bs (f ◦ a) (f' ◦ a)
  | appR (f : KTerm) {a a' : KTerm} : KStep bs a a' → KStep bs (f ◦ a) (f ◦ a')

inductive KSteps (bs : Basis8) : KTerm → KTerm → Prop
  | refl (t : KTerm) : KSteps bs t t
  | step {t u v : KTerm} : KStep bs t u → KSteps bs u v → KSteps bs t v

theorem KSteps.single {bs : Basis8} {t u : KTerm} (h : KStep bs t u) : KSteps bs t u :=
  .step h (.refl u)

theorem KSteps.trans {bs : Basis8} {t u v : KTerm} (h1 : KSteps bs t u) (h2 : KSteps bs u v) :
    KSteps bs t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem KSteps.appL {bs : Basis8} {f f' : KTerm} (a : KTerm) (h : KSteps bs f f') :
    KSteps bs (f ◦ a) (f' ◦ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem KSteps.appR {bs : Basis8} (f : KTerm) {a a' : KTerm} (h : KSteps bs a a') :
    KSteps bs (f ◦ a) (f ◦ a') := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

theorem KStep.mono {bs bs' : Basis8} (hs : ∀ c, bs c = true → bs' c = true) {t u : KTerm}
    (h : KStep bs t u) : KStep bs' t u := by
  induction h with
  | rule X x y z w h => exact .rule X x y z w (hs X h)
  | appL a _ ih => exact .appL a ih
  | appR f _ ih => exact .appR f ih

theorem KSteps.mono {bs bs' : Basis8} (hs : ∀ c, bs c = true → bs' c = true) {t u : KTerm}
    (h : KSteps bs t u) : KSteps bs' t u := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (s.mono hs) ih

/-- A term with no variables, all of whose combinators lie in `bs`. -/
def KIn (bs : Basis8) : KTerm → Prop
  | .comb c => bs c = true
  | .var _ => False
  | .app f a => KIn bs f ∧ KIn bs a

theorem KIn.mono {bs bs' : Basis8} (hs : ∀ c, bs c = true → bs' c = true) :
    ∀ {t : KTerm}, KIn bs t → KIn bs' t
  | .comb c, h => hs c h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => ⟨KIn.mono hs hf, KIn.mono hs ha⟩

/-- `bs` defines `X`: some term over `bs` reduces as `X` does on all arguments.  (Reduction,
not conversion: no analogue of `conv7_iff` is proved for eight combinators.) -/
def Def8 (X : Comb8) (bs : Basis8) : Prop :=
  ∃ F, KIn bs F ∧ ∀ x y z w, KSteps bs (ap X F x y z w) (rhs X x y z w)

theorem Def8.mono {X : Comb8} {bs bs' : Basis8} (hs : ∀ c, bs c = true → bs' c = true) :
    Def8 X bs → Def8 X bs'
  | ⟨F, hF, h⟩ => ⟨F, hF.mono hs, fun x y z w => (h x y z w).mono hs⟩

theorem Def8.self {X : Comb8} {bs : Basis8} (h : bs X = true) : Def8 X bs :=
  ⟨.comb X, h, fun x y z w => .single (.rule X x y z w h)⟩

/-! ## Substitution for variables -/

def vsub (σ : Nat → KTerm) : KTerm → KTerm
  | .comb c => .comb c
  | .var n => σ n
  | .app f a => vsub σ f ◦ vsub σ a

theorem vsub_ap (σ : Nat → KTerm) (X : Comb8) (F x y z w : KTerm) :
    vsub σ (ap X F x y z w) = ap X (vsub σ F) (vsub σ x) (vsub σ y) (vsub σ z) (vsub σ w) := by
  cases X <;> rfl

theorem vsub_rhs (σ : Nat → KTerm) (X : Comb8) (x y z w : KTerm) :
    vsub σ (rhs X x y z w) = rhs X (vsub σ x) (vsub σ y) (vsub σ z) (vsub σ w) := by
  cases X <;> rfl

theorem kstep_vsub {bs : Basis8} (σ : Nat → KTerm) {t u : KTerm} (h : KStep bs t u) :
    KStep bs (vsub σ t) (vsub σ u) := by
  induction h with
  | rule X x y z w h => rw [vsub_ap, vsub_rhs]; exact .rule X _ _ _ _ h
  | appL a _ ih => exact .appL _ ih
  | appR f _ ih => exact .appR _ ih

theorem ksteps_vsub {bs : Basis8} (σ : Nat → KTerm) {t u : KTerm} (h : KSteps bs t u) :
    KSteps bs (vsub σ t) (vsub σ u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (kstep_vsub σ s) ih

theorem vsub_closed {bs : Basis8} (σ : Nat → KTerm) : ∀ {t : KTerm}, KIn bs t → vsub σ t = t
  | .comb _, _ => rfl
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp only [vsub, vsub_closed σ hf, vsub_closed σ ha]

def s4 (x y z w : KTerm) : Nat → KTerm
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

/-- A definition at the variables `0`–`3` is a definition. -/
theorem def8_of_vars {X : Comb8} {bs : Basis8} {F : KTerm} (hF : KIn bs F)
    (h : KSteps bs (ap X F k0 k1 k2 k3) (rhs X k0 k1 k2 k3)) : Def8 X bs :=
  ⟨F, hF, fun x y z w => by
    have := ksteps_vsub (s4 x y z w) h
    rw [vsub_ap, vsub_rhs, vsub_closed _ hF] at this
    exact this⟩

/-! ## Substitution for combinators, and transitivity -/

def csub (D : Comb8 → KTerm) : KTerm → KTerm
  | .comb c => D c
  | .var n => .var n
  | .app f a => csub D f ◦ csub D a

theorem csub_ap (D : Comb8 → KTerm) (X : Comb8) (F x y z w : KTerm) :
    csub D (ap X F x y z w) = ap X (csub D F) (csub D x) (csub D y) (csub D z) (csub D w) := by
  cases X <;> rfl

theorem csub_rhs (D : Comb8 → KTerm) (X : Comb8) (x y z w : KTerm) :
    csub D (rhs X x y z w) = rhs X (csub D x) (csub D y) (csub D z) (csub D w) := by
  cases X <;> rfl

theorem kstep_csub {H bs : Basis8} (D : Comb8 → KTerm)
    (hD : ∀ Y, H Y = true → ∀ x y z w, KSteps bs (ap Y (D Y) x y z w) (rhs Y x y z w))
    {t u : KTerm} (s : KStep H t u) : KSteps bs (csub D t) (csub D u) := by
  induction s with
  | rule Y x y z w h => rw [csub_ap, csub_rhs]; exact hD Y h _ _ _ _
  | appL a _ ih => exact KSteps.appL _ ih
  | appR f _ ih => exact KSteps.appR _ ih

theorem ksteps_csub {H bs : Basis8} (D : Comb8 → KTerm)
    (hD : ∀ Y, H Y = true → ∀ x y z w, KSteps bs (ap Y (D Y) x y z w) (rhs Y x y z w))
    {t u : KTerm} (h : KSteps H t u) : KSteps bs (csub D t) (csub D u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact KSteps.trans (kstep_csub D hD s) ih

theorem kin_csub {H bs : Basis8} (D : Comb8 → KTerm) (hD : ∀ Y, H Y = true → KIn bs (D Y)) :
    ∀ {t : KTerm}, KIn H t → KIn bs (csub D t)
  | .comb c, h => hD c h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => ⟨kin_csub D hD hf, kin_csub D hD ha⟩

/-- A choice of one witness for each of the eight combinators. -/
theorem choose8 (P : Comb8 → KTerm → Prop) (H : Basis8)
    (h : ∀ Y, H Y = true → ∃ F, P Y F) : ∃ D : Comb8 → KTerm, ∀ Y, H Y = true → P Y (D Y) := by
  have e : ∀ Y, ∃ F, H Y = true → P Y F := fun Y => by
    by_cases hh : H Y = true
    · obtain ⟨F, hF⟩ := h Y hh
      exact ⟨F, fun _ => hF⟩
    · exact ⟨.var 0, fun h' => absurd h' hh⟩
  obtain ⟨FS, hS⟩ := e .S
  obtain ⟨FB, hB⟩ := e .B
  obtain ⟨FC, hC⟩ := e .C
  obtain ⟨FW, hW⟩ := e .W
  obtain ⟨FT, hT⟩ := e .T
  obtain ⟨FI, hI⟩ := e .I
  obtain ⟨FJ, hJ⟩ := e .J
  obtain ⟨FK, hK⟩ := e .K
  refine ⟨fun Y => match Y with
    | .S => FS | .B => FB | .C => FC | .W => FW | .T => FT | .I => FI | .J => FJ | .K => FK,
    fun Y => ?_⟩
  cases Y <;> assumption

/-- If `bs` defines every member of `H`, and `H` defines `X`, then `bs` defines `X`. -/
theorem Def8.trans {X : Comb8} {H bs : Basis8} (hH : ∀ Y, H Y = true → Def8 Y bs)
    (hX : Def8 X H) : Def8 X bs := by
  obtain ⟨D, hD⟩ := choose8
    (fun Y F => KIn bs F ∧ ∀ x y z w, KSteps bs (ap Y F x y z w) (rhs Y x y z w)) H hH
  obtain ⟨F, hF, hs⟩ := hX
  refine def8_of_vars (kin_csub D (fun Y hY => (hD Y hY).1) hF) ?_
  have := ksteps_csub D (fun Y hY => (hD Y hY).2) (hs k0 k1 k2 k3)
  rw [csub_ap, csub_rhs] at this
  exact this

/-! ## Closure under a list of rules -/

/-- The basis with exactly the members of `l`. -/
def ofList (l : List Comb8) : Basis8 := fun c => l.contains c

/-- One round: add `X` when some rule for `X` has all its premises present. -/
def step1 (rules : List (Comb8 × List Comb8)) (cur : Basis8) : Basis8 :=
  fun X => cur X || rules.any (fun r => r.1 == X && r.2.all cur)

/-- Eight rounds, enough to close a set of eight. -/
def clo (rules : List (Comb8 × List Comb8)) (bs : Basis8) : Basis8 :=
  step1 rules (step1 rules (step1 rules (step1 rules (step1 rules (step1 rules (step1 rules
    (step1 rules bs)))))))

theorem step1_sound (P : Comb8 → Basis8 → Prop)
    (htrans : ∀ X H bs, (∀ Y, H Y = true → P Y bs) → P X H → P X bs)
    (rules : List (Comb8 × List Comb8)) (hr : ∀ r, r ∈ rules → P r.1 (ofList r.2))
    (bs cur : Basis8) (hc : ∀ Y, cur Y = true → P Y bs) :
    ∀ X, step1 rules cur X = true → P X bs := by
  intro X h
  simp only [step1, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with h | ⟨r, hr', rfl, hall⟩
  · exact hc X h
  · refine htrans r.1 (ofList r.2) bs (fun Y hY => hc Y (hall Y ?_)) (hr r hr')
    simpa [ofList] using hY

/-- The closure is sound for any notion that holds of members and is transitive. -/
theorem clo_sound (P : Comb8 → Basis8 → Prop) (hself : ∀ X bs, bs X = true → P X bs)
    (htrans : ∀ X H bs, (∀ Y, H Y = true → P Y bs) → P X H → P X bs)
    (rules : List (Comb8 × List Comb8)) (hr : ∀ r, r ∈ rules → P r.1 (ofList r.2))
    (bs : Basis8) (X : Comb8) : clo rules bs X = true → P X bs := by
  have s := step1_sound P htrans rules hr bs
  exact s _ (s _ (s _ (s _ (s _ (s _ (s _ (s bs (hself · bs))))))))  X

/-! ## The old calculus inside the new one -/

def e8 : Comb → Comb8
  | .S => .S | .B => .B | .C => .C | .W => .W | .T => .T | .I => .I | .J => .J

def lift : BTerm → KTerm
  | .comb c => .comb (e8 c)
  | .var n => .var n
  | .app f a => lift f ◦ lift a

/-- The basis of the new calculus with the same members and no `K`. -/
def up (bs : Basis) : Basis8
  | .S => bs .S | .B => bs .B | .C => bs .C | .W => bs .W | .T => bs .T | .I => bs .I
  | .J => bs .J | .K => false

theorem kstep_of_bstep {bs : Basis} {t u : BTerm} (h : BStep bs t u) :
    KStep (up bs) (lift t) (lift u) := by
  induction h with
  | S x y z h => exact .rule .S (lift x) (lift y) (lift z) k0 h
  | B x y z h => exact .rule .B (lift x) (lift y) (lift z) k0 h
  | C x y z h => exact .rule .C (lift x) (lift y) (lift z) k0 h
  | W x y h => exact .rule .W (lift x) (lift y) k0 k0 h
  | T x y h => exact .rule .T (lift x) (lift y) k0 k0 h
  | I x h => exact .rule .I (lift x) k0 k0 k0 h
  | J x y z w h => exact .rule .J (lift x) (lift y) (lift z) (lift w) h
  | appL a _ ih => exact .appL _ ih
  | appR f _ ih => exact .appR _ ih

theorem ksteps_of_bsteps {bs : Basis} {t u : BTerm} (h : BSteps bs t u) :
    KSteps (up bs) (lift t) (lift u) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (kstep_of_bstep s) ih

theorem kin_lift {bs : Basis} : ∀ {t : BTerm}, InBasis bs t → KIn (up bs) (lift t)
  | .comb c, h => by cases c <;> exact h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => ⟨kin_lift hf, kin_lift ha⟩

/-- Definability in the old calculus gives definability in the new one. -/
theorem def8_of_def7 {X : Comb} {bs : Basis} (h : Def7 X bs) : Def8 (e8 X) (up bs) := by
  cases X
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy vz))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy vz))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy vz))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx))
  · obtain ⟨F, hF, hs⟩ := h
    exact def8_of_vars (kin_lift hF) (ksteps_of_bsteps (hs vx vy vz vw))

/-- A rule of the old table, as a rule of the new one. -/
theorem old_rule (X : Comb) (bs : Basis)
    (h : pos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true)
    (l : List Comb8) (hsub : ∀ c, up bs c = true → ofList l c = true) :
    Def8 (e8 X) (ofList l) :=
  (def8_of_def7 ((def7_iff bs X).2 h)).mono hsub

/-! ## The rules with `K` -/

/-- `W K` behaves as `I`. -/
theorem I_wk : Def8 .I (ofList [.W, .K]) :=
  def8_of_vars (F := kW ◦ kK) ⟨rfl, rfl⟩
    (.step (.rule .W kK k0 k0 k0 rfl) (.step (.rule .K k0 k0 k0 k0 rfl) (.refl _)))

/-- `C K K` behaves as `I`. -/
theorem I_ck : Def8 .I (ofList [.C, .K]) :=
  def8_of_vars (F := kC ◦ kK ◦ kK) ⟨⟨rfl, rfl⟩, rfl⟩
    (.step (.rule .C kK kK k0 k0 rfl) (.step (.rule .K k0 kK k0 k0 rfl) (.refl _)))

/-- `S (K S) K` behaves as `B`. -/
theorem B_sk : Def8 .B (ofList [.S, .K]) :=
  def8_of_vars (F := kS ◦ (kK ◦ kS) ◦ kK) ⟨⟨rfl, ⟨rfl, rfl⟩⟩, rfl⟩
    (.step (.appL k2 (.appL k1 (.rule .S (kK ◦ kS) kK k0 k0 rfl)))
    (.step (.appL k2 (.appL k1 (.appL (kK ◦ k0) (.rule .K kS k0 k0 k0 rfl))))
    (.step (.rule .S (kK ◦ k0) k1 k2 k0 rfl)
    (.step (.appL (k1 ◦ k2) (.rule .K k0 k2 k0 k0 rfl)) (.refl _)))))

/-- `S S (S K)` behaves as `W`. -/
theorem W_sk : Def8 .W (ofList [.S, .K]) :=
  def8_of_vars (F := kS ◦ kS ◦ (kS ◦ kK)) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (.step (.appL k1 (.rule .S kS (kS ◦ kK) k0 k0 rfl))
    (.step (.rule .S k0 (kS ◦ kK ◦ k0) k1 k0 rfl)
    (.step (.appR (k0 ◦ k1) (.rule .S kK k0 k1 k0 rfl))
    (.step (.appR (k0 ◦ k1) (.rule .K k1 (k0 ◦ k1) k0 k0 rfl)) (.refl _)))))

/-- `S (B B S) (K K)` behaves as `C`. -/
theorem C_sbk : Def8 .C (ofList [.S, .B, .K]) :=
  def8_of_vars (F := kS ◦ (kB ◦ kB ◦ kS) ◦ (kK ◦ kK)) ⟨⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    (.step (.appL k2 (.appL k1 (.rule .S (kB ◦ kB ◦ kS) (kK ◦ kK) k0 k0 rfl)))
    (.step (.appL k2 (.appL k1 (.appL (kK ◦ kK ◦ k0) (.rule .B kB kS k0 k0 rfl))))
    (.step (.appL k2 (.rule .B (kS ◦ k0) (kK ◦ kK ◦ k0) k1 k0 rfl))
    (.step (.rule .S k0 (kK ◦ kK ◦ k0 ◦ k1) k2 k0 rfl)
    (.step (.appR (k0 ◦ k2) (.appL k2 (.appL k1 (.rule .K kK k0 k0 k0 rfl))))
    (.step (.appR (k0 ◦ k2) (.rule .K k1 k2 k0 k0 rfl)) (.refl _)))))))

/-! ## The positive half of the untyped table -/

def bBT : Basis | .B | .T => true | _ => false
def bCI : Basis | .C | .I => true | _ => false
def bSC : Basis | .S | .C => true | _ => false
def bBCW : Basis | .B | .C | .W => true | _ => false
def bTJ : Basis | .T | .J => true | _ => false
def bCJ : Basis | .C | .J => true | _ => false

/-- The rules of the untyped table: those of the table for seven, and five with `K`. -/
def urules : List (Comb8 × List Comb8) :=
  [(.C, [.B, .T]), (.T, [.C, .I]), (.W, [.S, .C]), (.W, [.S, .T]), (.S, [.B, .C, .W]),
   (.J, [.S, .B, .C]), (.T, [.I, .J]), (.C, [.T, .J]), (.B, [.T, .J]), (.W, [.C, .J]),
   (.I, [.W, .K]), (.I, [.C, .K]), (.B, [.S, .K]), (.W, [.S, .K]), (.C, [.S, .B, .K])]

theorem urules_sound : ∀ r, r ∈ urules → Def8 r.1 (ofList r.2) := by
  intro r hr
  simp only [urules, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact old_rule .C bBT (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .T bCI (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .W bSC (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .W basisST (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .S bBCW (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .J basisSBC (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .T basisIJ (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .C bTJ (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .B bTJ (by decide) _ (by intro c; cases c <;> decide)
  · exact old_rule .W bCJ (by decide) _ (by intro c; cases c <;> decide)
  · exact I_wk
  · exact I_ck
  · exact B_sk
  · exact W_sk
  · exact C_sbk

/-- **Positive half.**  Every member of the closure of `bs` under `urules` is defined by `bs`. -/
theorem upos8_sound (bs : Basis8) (X : Comb8) (h : clo urules bs X = true) : Def8 X bs :=
  clo_sound Def8 (fun _ _ h => Def8.self h) (fun _ _ _ hH hX => Def8.trans hH hX) urules
    urules_sound bs X h

end KTable
