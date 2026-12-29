import Ski.KTab

/-!
# Eight combinators: types and logics

`K` has the principal type `a ⟶ b ⟶ a`.

* `TDef8 X bs`: typed definability.  `tpos8_sound`, `tneg8_sound`, `ttable8_counts`: the typed
  table, with two pairs left open (`J` from `{B, W, K}` and from `{B, W, I, K}`).
  (`Ski.KInter` closes both: `tdef8_iff_tpos8`.)
* `Thm8 bs τ`: some closed term over `bs` has the type `τ`.  By `hil8_iff` these are the
  theorems of the system `Hil8`, whose axioms are the principal types of the combinators of
  `bs`, with substitution and detachment.  `thm8_iff`, `hil8_table`: the table of logics,
  complete.
* For `X` other than `J`, the principal type of `X` is a theorem exactly when `X` is typed
  definable (`tdef8_of_gen`).  With `K` in the basis the type of `J` is a theorem (`thmJ_of_K`:
  it is a type of `K (K K)`), so `J` can be dropped from the axioms (`thm8_dropJ`).
* `mat16`: a matrix on sixteen values in which the types of `B`, `W`, `I`, `J`, `K` are valid and
  those of `S`, `C`, `T` are not.
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-! ## Types -/

def pt8 (X : Comb8) (a b c : Ty) : Ty :=
  match X with
  | .S => ptS a b c | .B => ptB a b c | .C => ptC a b c | .W => ptW a b | .T => ptT a b
  | .I => ptI a | .J => ptJ a b | .K => a ⟶ b ⟶ a

inductive HasTy8 : KTerm → Ty → Prop
  | comb (X : Comb8) (a b c : Ty) : HasTy8 (.comb X) (pt8 X a b c)
  | app {f x : KTerm} {a b : Ty} : HasTy8 f (a ⟶ b) → HasTy8 x a → HasTy8 (f ◦ x) b

theorem HasTy8.S (a b c : Ty) : HasTy8 kS (ptS a b c) := .comb .S a b c
theorem HasTy8.B (a b c : Ty) : HasTy8 kB (ptB a b c) := .comb .B a b c
theorem HasTy8.C (a b c : Ty) : HasTy8 kC (ptC a b c) := .comb .C a b c
theorem HasTy8.W (a b : Ty) : HasTy8 kW (ptW a b) := .comb .W a b a
theorem HasTy8.K (a b : Ty) : HasTy8 kK (a ⟶ b ⟶ a) := .comb .K a b a

theorem pt8_subst (σ : Nat → Ty) (X : Comb8) (a b c : Ty) :
    (pt8 X a b c).subst σ = pt8 X (a.subst σ) (b.subst σ) (c.subst σ) := by
  cases X <;> rfl

theorem HasTy8.subst' (σ : Nat → Ty) {F : KTerm} {τ : Ty} (h : HasTy8 F τ) :
    HasTy8 F (τ.subst σ) := by
  induction h with
  | comb X a b c => rw [pt8_subst]; exact .comb X _ _ _
  | app _ _ ihf ihx => exact .app ihf ihx

/-- The principal type of `X` at the atoms `0`, `1`, `2`. -/
def gen8 (X : Comb8) : Ty := pt8 X (.atom 0) (.atom 1) (.atom 2)

def TyAs8 (X : Comb8) (F : KTerm) : Prop := ∀ a b c, HasTy8 F (pt8 X a b c)

theorem tyAs8_of_gen {X : Comb8} {F : KTerm} (h : HasTy8 F (gen8 X)) : TyAs8 X F := by
  intro a b c
  have := h.subst' (fun k => match k with | 0 => a | 1 => b | _ => c)
  rw [gen8, pt8_subst] at this
  exact this

/-- Typed definability. -/
def TDef8 (X : Comb8) (bs : Basis8) : Prop :=
  ∃ F, KIn bs F ∧ TyAs8 X F ∧ ∀ x y z w, KSteps bs (ap X F x y z w) (rhs X x y z w)

/-- The types of closed terms over `bs` (the theorems of the logic of `bs`, by `hil8_iff`). -/
def Thm8 (bs : Basis8) (τ : Ty) : Prop := ∃ F, KIn bs F ∧ HasTy8 F τ

/-- The Hilbert system: the principal types of the combinators of `bs` as axioms, with
substitution and detachment. -/
inductive Hil8 (bs : Basis8) : Ty → Prop
  | ax (X : Comb8) (h : bs X = true) : Hil8 bs (gen8 X)
  | subst (σ : Nat → Ty) {τ : Ty} : Hil8 bs τ → Hil8 bs (τ.subst σ)
  | mp {a b : Ty} : Hil8 bs (a ⟶ b) → Hil8 bs a → Hil8 bs b

/-- The theorems of the Hilbert system are the types of closed terms over the basis. -/
theorem hil8_iff (bs : Basis8) (τ : Ty) : Hil8 bs τ ↔ Thm8 bs τ := by
  constructor
  · intro h
    induction h with
    | ax X h => exact ⟨.comb X, h, .comb X _ _ _⟩
    | subst σ _ ih =>
      obtain ⟨F, hF, hty⟩ := ih
      exact ⟨F, hF, hty.subst' σ⟩
    | mp _ _ ihf ihx =>
      obtain ⟨f, hf, tf⟩ := ihf
      obtain ⟨x, hx, tx⟩ := ihx
      exact ⟨f ◦ x, ⟨hf, hx⟩, .app tf tx⟩
  · rintro ⟨F, hF, h⟩
    induction h with
    | comb X a b c =>
      have := Hil8.subst (fun k => match k with | 0 => a | 1 => b | _ => c) (Hil8.ax X hF)
      rw [gen8, pt8_subst] at this
      exact this
    | app _ _ ihf ihx => exact .mp (ihf hF.1) (ihx hF.2)

theorem def8_of_tdef8 {X : Comb8} {bs : Basis8} : TDef8 X bs → Def8 X bs
  | ⟨F, hF, _, hs⟩ => ⟨F, hF, hs⟩

theorem thm8_of_tdef8 {X : Comb8} {bs : Basis8} : TDef8 X bs → Thm8 bs (gen8 X)
  | ⟨F, hF, hty, _⟩ => ⟨F, hF, hty _ _ _⟩

theorem TDef8.self {X : Comb8} {bs : Basis8} (h : bs X = true) : TDef8 X bs :=
  ⟨.comb X, h, fun a b c => .comb X a b c, fun x y z w => .single (.rule X x y z w h)⟩

theorem TDef8.mono {X : Comb8} {bs bs' : Basis8} (hs : ∀ c, bs c = true → bs' c = true) :
    TDef8 X bs → TDef8 X bs'
  | ⟨F, hF, hty, h⟩ => ⟨F, hF.mono hs, hty, fun x y z w => (h x y z w).mono hs⟩

theorem beh_of_vars {X : Comb8} {bs : Basis8} {F : KTerm} (hF : KIn bs F)
    (h : KSteps bs (ap X F k0 k1 k2 k3) (rhs X k0 k1 k2 k3)) :
    ∀ x y z w, KSteps bs (ap X F x y z w) (rhs X x y z w) := fun x y z w => by
  have := ksteps_vsub (s4 x y z w) h
  rw [vsub_ap, vsub_rhs, vsub_closed _ hF] at this
  exact this

theorem hasTy8_csub {H : Basis8} (D : Comb8 → KTerm) (hD : ∀ Y, H Y = true → TyAs8 Y (D Y))
    {F : KTerm} {τ : Ty} (h : HasTy8 F τ) : KIn H F → HasTy8 (csub D F) τ := by
  induction h with
  | comb X a b c => exact fun hF => hD X hF a b c
  | app _ _ ihf ihx => exact fun hF => .app (ihf hF.1) (ihx hF.2)

theorem TDef8.trans {X : Comb8} {H bs : Basis8} (hH : ∀ Y, H Y = true → TDef8 Y bs)
    (hX : TDef8 X H) : TDef8 X bs := by
  obtain ⟨D, hD⟩ := choose8
    (fun Y F => KIn bs F ∧ TyAs8 Y F ∧ ∀ x y z w, KSteps bs (ap Y F x y z w) (rhs Y x y z w))
    H hH
  obtain ⟨F, hF, hty, hs⟩ := hX
  have kin := kin_csub D (fun Y hY => (hD Y hY).1) hF
  refine ⟨csub D F, kin, fun a b c => hasTy8_csub D (fun Y hY => (hD Y hY).2.1) (hty a b c) hF,
    beh_of_vars kin ?_⟩
  have := ksteps_csub D (fun Y hY => (hD Y hY).2.2) (hs k0 k1 k2 k3)
  rw [csub_ap, csub_rhs] at this
  exact this

/-! ## Transfer of typed results -/

theorem pt8_e8 (X : Comb) (a b c : Ty) : pt8 (e8 X) a b c = pt X a b c := by cases X <;> rfl

theorem hasTy8_lift {F : BTerm} {τ : Ty} (h : HasTy F τ) : HasTy8 (lift F) τ := by
  induction h with
  | comb X a b c => rw [← pt8_e8]; exact .comb _ _ _ _
  | app _ _ ihf ihx => exact .app ihf ihx

theorem tdef8_of_tdef {X : Comb} {bs : Basis} : TDef X bs → TDef8 (e8 X) (up bs) := by
  rintro ⟨F, hF, hty, hb⟩
  have ty : TyAs8 (e8 X) (lift F) := fun a b c => by
    rw [pt8_e8]; exact hasTy8_lift (hty a b c)
  cases X
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy vz))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy vz))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy vz))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx))⟩
  · exact ⟨_, kin_lift hF, ty, beh_of_vars (kin_lift hF) (ksteps_of_bsteps (hb vx vy vz vw))⟩

theorem old_trule (X : Comb) (bs : Basis)
    (h : tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true)
    (l : List Comb8) (hsub : ∀ c, up bs c = true → ofList l c = true) :
    TDef8 (e8 X) (ofList l) :=
  (tdef8_of_tdef ((tdef7_iff bs X).2 h)).mono hsub

theorem hasTy_unl {F : KTerm} {τ : Ty} (h : HasTy8 F τ) : KFree F → HasTy (unl F) τ := by
  induction h with
  | comb X a b c =>
    intro hf
    cases X
    · exact .comb .S a b c
    · exact .comb .B a b c
    · exact .comb .C a b c
    · exact .comb .W a b c
    · exact .comb .T a b c
    · exact .comb .I a b c
    · exact .comb .J a b c
    · exact absurd rfl hf
  | app _ _ ihf ihx => exact fun hf => .app (ihf hf.1) (ihx hf.2)

/-- Without `K`, a theorem of the new logic is a theorem of the old one. -/
theorem thm_of_thm8 {bs : Basis8} (hK : bs .K = false) {τ : Ty} : Thm8 bs τ → Thm (dn bs) τ
  | ⟨F, hF, h⟩ => ⟨unl F, inb_unl hF (kfree_of_kin hK hF), hasTy_unl h (kfree_of_kin hK hF)⟩

/-! ## The typed rules -/

theorem tI_wk : TDef8 .I (ofList [.W, .K]) :=
  ⟨kW ◦ kK, ⟨rfl, rfl⟩, fun a _ _ => .app (HasTy8.W a a) (HasTy8.K a a),
    beh_of_vars (F := kW ◦ kK) ⟨rfl, rfl⟩
      (.step (.rule .W kK k0 k0 k0 rfl) (.step (.rule .K k0 k0 k0 k0 rfl) (.refl _)))⟩

theorem tI_ck : TDef8 .I (ofList [.C, .K]) :=
  ⟨kC ◦ kK ◦ kK, ⟨⟨rfl, rfl⟩, rfl⟩,
    fun a _ _ => .app (.app (HasTy8.C a (a ⟶ a ⟶ a) a) (HasTy8.K a (a ⟶ a ⟶ a))) (HasTy8.K a a),
    beh_of_vars (F := kC ◦ kK ◦ kK) ⟨⟨rfl, rfl⟩, rfl⟩
      (.step (.rule .C kK kK k0 k0 rfl) (.step (.rule .K k0 kK k0 k0 rfl) (.refl _)))⟩

theorem tB_sk : TDef8 .B (ofList [.S, .K]) :=
  ⟨kS ◦ (kK ◦ kS) ◦ kK, ⟨⟨rfl, ⟨rfl, rfl⟩⟩, rfl⟩,
    fun a b c => .app (.app (HasTy8.S (b ⟶ c) (a ⟶ b ⟶ c) ((a ⟶ b) ⟶ a ⟶ c))
      (.app (HasTy8.K _ _) (HasTy8.S a b c))) (HasTy8.K (b ⟶ c) a),
    beh_of_vars (F := kS ◦ (kK ◦ kS) ◦ kK) ⟨⟨rfl, ⟨rfl, rfl⟩⟩, rfl⟩
      (.step (.appL k2 (.appL k1 (.rule .S (kK ◦ kS) kK k0 k0 rfl)))
      (.step (.appL k2 (.appL k1 (.appL (kK ◦ k0) (.rule .K kS k0 k0 k0 rfl))))
      (.step (.rule .S (kK ◦ k0) k1 k2 k0 rfl)
      (.step (.appL (k1 ◦ k2) (.rule .K k0 k2 k0 k0 rfl)) (.refl _)))))⟩

theorem tW_sk : TDef8 .W (ofList [.S, .K]) :=
  ⟨kS ◦ kS ◦ (kS ◦ kK), ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    fun a b _ => .app (.app (HasTy8.S (a ⟶ a ⟶ b) (a ⟶ a) (a ⟶ b)) (HasTy8.S a a b))
      (.app (HasTy8.S a (a ⟶ b) a) (HasTy8.K a (a ⟶ b))),
    beh_of_vars (F := kS ◦ kS ◦ (kS ◦ kK)) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      (.step (.appL k1 (.rule .S kS (kS ◦ kK) k0 k0 rfl))
      (.step (.rule .S k0 (kS ◦ kK ◦ k0) k1 k0 rfl)
      (.step (.appR (k0 ◦ k1) (.rule .S kK k0 k1 k0 rfl))
      (.step (.appR (k0 ◦ k1) (.rule .K k1 (k0 ◦ k1) k0 k0 rfl)) (.refl _)))))⟩

theorem tC_sbk : TDef8 .C (ofList [.S, .B, .K]) :=
  ⟨kS ◦ (kB ◦ kB ◦ kS) ◦ (kK ◦ kK), ⟨⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨rfl, rfl⟩⟩,
    fun a b c => .app (.app (HasTy8.S (a ⟶ b ⟶ c) (b ⟶ a ⟶ b) (b ⟶ a ⟶ c))
      (.app (.app (HasTy8.B (a ⟶ b ⟶ c) ((a ⟶ b) ⟶ a ⟶ c) ((b ⟶ a ⟶ b) ⟶ b ⟶ a ⟶ c))
        (HasTy8.B b (a ⟶ b) (a ⟶ c))) (HasTy8.S a b c)))
      (.app (HasTy8.K (b ⟶ a ⟶ b) (a ⟶ b ⟶ c)) (HasTy8.K b a)),
    beh_of_vars (F := kS ◦ (kB ◦ kB ◦ kS) ◦ (kK ◦ kK)) ⟨⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩⟩, ⟨rfl, rfl⟩⟩
      (.step (.appL k2 (.appL k1 (.rule .S (kB ◦ kB ◦ kS) (kK ◦ kK) k0 k0 rfl)))
      (.step (.appL k2 (.appL k1 (.appL (kK ◦ kK ◦ k0) (.rule .B kB kS k0 k0 rfl))))
      (.step (.appL k2 (.rule .B (kS ◦ k0) (kK ◦ kK ◦ k0) k1 k0 rfl))
      (.step (.rule .S k0 (kK ◦ kK ◦ k0 ◦ k1) k2 k0 rfl)
      (.step (.appR (k0 ◦ k2) (.appL k2 (.appL k1 (.rule .K kK k0 k0 k0 rfl))))
      (.step (.appR (k0 ◦ k2) (.rule .K k1 k2 k0 k0 rfl)) (.refl _)))))))⟩

def trules : List (Comb8 × List Comb8) :=
  [(.C, [.B, .T]), (.T, [.C, .I]), (.W, [.S, .C]), (.W, [.S, .T]), (.S, [.B, .C, .W]),
   (.J, [.S, .B, .C]), (.I, [.W, .K]), (.I, [.C, .K]), (.B, [.S, .K]), (.W, [.S, .K]),
   (.C, [.S, .B, .K])]

theorem trules_sound : ∀ r, r ∈ trules → TDef8 r.1 (ofList r.2) := by
  intro r hr
  simp only [trules, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old_trule .C bBT (by decide) _ (by intro c; cases c <;> decide)
  · exact old_trule .T bCI (by decide) _ (by intro c; cases c <;> decide)
  · exact old_trule .W bSC (by decide) _ (by intro c; cases c <;> decide)
  · exact old_trule .W basisST (by decide) _ (by intro c; cases c <;> decide)
  · exact old_trule .S bBCW (by decide) _ (by intro c; cases c <;> decide)
  · exact old_trule .J basisSBC (by decide) _ (by intro c; cases c <;> decide)
  · exact tI_wk
  · exact tI_ck
  · exact tB_sk
  · exact tW_sk
  · exact tC_sbk

/-- The criterion for the positive half of the typed table. -/
def tpos8 (X : Comb8) (s b c w t i j k : Bool) : Bool := clo trules (mk8 s b c w t i j k) X

theorem tpos8_sound {bs : Basis8} (X : Comb8)
    (h : tpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    TDef8 X bs := by
  have e : mk8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = bs := by
    funext c; cases c <;> rfl
  have := clo_sound TDef8 (fun _ _ h => TDef8.self h) (fun _ _ _ hH hX => TDef8.trans hH hX)
    trules trules_sound _ X h
  rw [e] at this
  exact this

/-! ## Matrices -/

/-- The value of the principal type of `X` at the values `x y z`. -/
def val8 {n : Nat} (M : Mat n) (X : Comb8) (x y z : Fin n) : Fin n :=
  match X with
  | .S => M.val .S x y z | .B => M.val .B x y z | .C => M.val .C x y z | .W => M.val .W x y z
  | .T => M.val .T x y z | .I => M.val .I x y z | .J => M.val .J x y z
  | .K => M.imp x (M.imp y x)

def Valid8 {n : Nat} (M : Mat n) (X : Comb8) : Prop := ∀ x y z, M.des (val8 M X x y z) = true

theorem ev_pt8 {n : Nat} (M : Mat n) (v : Nat → Fin n) (X : Comb8) (a b c : Ty) :
    M.ev v (pt8 X a b c) = val8 M X (M.ev v a) (M.ev v b) (M.ev v c) := by
  cases X <;> rfl

theorem sound8 {n : Nat} (M : Mat n) {bs : Basis8} (hmp : M.MP)
    (hbs : ∀ Y, bs Y = true → Valid8 M Y) :
    ∀ {F : KTerm} {τ : Ty}, HasTy8 F τ → KIn bs F → ∀ v, M.des (M.ev v τ) = true := by
  intro F τ h
  induction h with
  | comb X a b c =>
    intro hF v
    rw [ev_pt8]
    exact hbs X hF _ _ _
  | app _ _ ihf ihx =>
    intro hF v
    exact hmp _ _ (ihx hF.2 v) (ihf hF.1 v)

theorem valid8_of_thm8 {n : Nat} (M : Mat n) {bs : Basis8} (hmp : M.MP)
    (hbs : ∀ Y, bs Y = true → Valid8 M Y) {X : Comb8} : Thm8 bs (gen8 X) → Valid8 M X := by
  rintro ⟨F, hF, h⟩ x y z
  have := sound8 M hmp hbs h hF (Mat.val3 x y z)
  rw [gen8, ev_pt8] at this
  exact this

/-- Sixteen values, the subsets of `{x, y, ⊥, ∞}` coded by bits `1, 2, 4, 8`; designated are the
sets that contain `∞`.  `S ⟶ U` contains `x` if `S = ∅` or `x ∈ U`; `⊥` if `S = ∅` or `⊥ ∈ U`;
`y` if `S = ∅`, or `y ∈ U`, or `⊥ ∈ U` and `S ⊆ {x, ⊥}`; and `∞` if `∞ ∈ U` or `S ⊆ U`. -/
def mat16 : Mat 16 :=
  ⟨tbl 16 (by decide)
    [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15],
     [0, 9, 2, 11, 6, 15, 6, 15, 8, 9, 10, 11, 14, 15, 14, 15],
     [0, 1, 10, 11, 4, 5, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 11, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 14, 15, 14, 15, 8, 9, 10, 11, 14, 15, 14, 15],
     [0, 1, 2, 3, 6, 15, 6, 15, 8, 9, 10, 11, 14, 15, 14, 15],
     [0, 1, 2, 3, 4, 5, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]],
    fun x => decide (8 ≤ x.val)⟩

def v16 : Comb8 → Bool | .B | .W | .I | .J | .K => true | _ => false

theorem mat16_mp : mat16.MP := by unfold Mat.MP; decide

set_option maxRecDepth 100000 in
theorem mat16_valid (X : Comb8) : Valid8 mat16 X ↔ v16 X = true := by
  cases X <;> unfold Valid8 <;> decide

/-- No term over a basis inside `{B, W, I, J, K}` has the type of `S`, `C` or `T`. -/
theorem not_thm_BWIJK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hT : bs .T = false) (X : Comb8) (hX : X = .S ∨ X = .C ∨ X = .T) : ¬ Thm8 bs (gen8 X) := by
  intro h
  have hbs : ∀ Y, bs Y = true → Valid8 mat16 Y := by
    intro Y hY
    rw [mat16_valid]
    cases Y
    · rw [hS] at hY; cases hY
    · rfl
    · rw [hC] at hY; cases hY
    · rfl
    · rw [hT] at hY; cases hY
    · rfl
    · rfl
    · rfl
  have := (mat16_valid X).1 (valid8_of_thm8 mat16 mat16_mp hbs h)
  rcases hX with rfl | rfl | rfl <;> cases this

/-! ## Normalization -/

inductive HasTyV8 (bs : Basis8) (Γ : Nat → Ty) : KTerm → Ty → Prop
  | comb (X : Comb8) (a b c : Ty) (h : bs X = true) : HasTyV8 bs Γ (.comb X) (pt8 X a b c)
  | var (n : Nat) : HasTyV8 bs Γ (.var n) (Γ n)
  | app {f x : KTerm} {a b : Ty} :
      HasTyV8 bs Γ f (a ⟶ b) → HasTyV8 bs Γ x a → HasTyV8 bs Γ (f ◦ x) b

theorem hasTyV8_of {bs : Basis8} (Γ : Nat → Ty) {F : KTerm} {τ : Ty} (h : HasTy8 F τ) :
    KIn bs F → HasTyV8 bs Γ F τ := by
  induction h with
  | comb X a b c => exact fun hF => .comb X a b c hF
  | app _ _ ihf ihx => exact fun hF => .app (ihf hF.1) (ihx hF.2)

def NoComb8 : KTerm → Prop
  | .comb _ => False
  | .var _ => True
  | .app f a => NoComb8 f ∧ NoComb8 a

def Red8 (bs : Basis8) (Γ : Nat → Ty) : Ty → KTerm → Prop
  | .atom k, t => ∃ n, KSteps bs t n ∧ NoComb8 n ∧ HasTyV8 bs Γ n (.atom k)
  | .arr a b, t => ∀ u, Red8 bs Γ a u → Red8 bs Γ b (t ◦ u)

theorem red8_exp {bs : Basis8} {Γ : Nat → Ty} :
    ∀ (τ : Ty) {t t' : KTerm}, KStep bs t t' → Red8 bs Γ τ t' → Red8 bs Γ τ t
  | .atom _, _, _, s, ⟨n, h, hn, ht⟩ => ⟨n, .step s h, hn, ht⟩
  | .arr _ b, _, _, s, h => fun u hu => red8_exp b (.appL u s) (h u hu)

theorem red8_neut {bs : Basis8} {Γ : Nat → Ty} :
    ∀ (τ : Ty), Flat τ → ∀ {t : KTerm},
      (∃ m, KSteps bs t m ∧ NoComb8 m ∧ HasTyV8 bs Γ m τ) → Red8 bs Γ τ t
  | .atom _, _, _, h => h
  | .arr (.atom _) b, hf, _, ⟨m, hm, hnc, hty⟩ => fun u hu => by
    obtain ⟨u', hu', hunc, huty⟩ := hu
    exact red8_neut b hf ⟨m ◦ u', (KSteps.appL u hm).trans (KSteps.appR m hu'), ⟨hnc, hunc⟩,
      .app hty huty⟩
  | .arr (.arr _ _) _, hf, _, _ => hf.elim

theorem red8_comb {bs : Basis8} {Γ : Nat → Ty} (X : Comb8) (a b c : Ty) (h : bs X = true) :
    Red8 bs Γ (pt8 X a b c) (.comb X) := by
  cases X
  · exact fun x hx y hy z hz => red8_exp c (.rule .S x y z k0 h) (hx z hz (y ◦ z) (hy z hz))
  · exact fun x hx y hy z hz => red8_exp c (.rule .B x y z k0 h) (hx (y ◦ z) (hy z hz))
  · exact fun x hx y hy z hz => red8_exp c (.rule .C x y z k0 h) (hx z hz y hy)
  · exact fun x hx y hy => red8_exp b (.rule .W x y k0 k0 h) (hx y hy y hy)
  · exact fun x hx y hy => red8_exp b (.rule .T x y k0 k0 h) (hy x hx)
  · exact fun x hx => red8_exp a (.rule .I x k0 k0 k0 h) hx
  · exact fun x hx y hy z hz w hw =>
      red8_exp b (.rule .J x y z w h) (hx y hy (x ◦ w ◦ z) (hx w hw z hz))
  · exact fun x hx y _ => red8_exp a (.rule .K x y k0 k0 h) hx

theorem red8_of_ty {bs : Basis8} {Γ : Nat → Ty} (hΓ : ∀ n, Flat (Γ n)) {t : KTerm} {τ : Ty}
    (h : HasTyV8 bs Γ t τ) : Red8 bs Γ τ t := by
  induction h with
  | comb X a b c h => exact red8_comb X a b c h
  | var n => exact red8_neut _ (hΓ n) ⟨.var n, .refl _, trivial, .var n⟩
  | app _ _ ihf ihx => exact ihf _ ihx

/-- A typed term of atomic type, in a context of flat types, reduces to a typed term with no
combinators. -/
theorem normalize8 {bs : Basis8} {Γ : Nat → Ty} (hΓ : ∀ n, Flat (Γ n)) {t : KTerm} {k : Nat}
    (h : HasTyV8 bs Γ t (.atom k)) :
    ∃ n, KSteps bs t n ∧ NoComb8 n ∧ HasTyV8 bs Γ n (.atom k) := red8_of_ty hΓ h

/-! ## Terms with no combinators, by way of the old calculus -/

theorem noComb_unl : ∀ {t : KTerm}, NoComb8 t → NoComb (unl t)
  | .comb _, h => h.elim
  | .var _, _ => trivial
  | .app _ _, ⟨hf, ha⟩ => ⟨noComb_unl hf, noComb_unl ha⟩

theorem lift_unl : ∀ {t : KTerm}, NoComb8 t → lift (unl t) = t
  | .comb _, h => h.elim
  | .var _, _ => rfl
  | .app _ _, ⟨hf, ha⟩ => by simp only [unl, lift, lift_unl hf, lift_unl ha]

theorem hasTyV_unl {bs : Basis8} (bs' : Basis) {Γ : Nat → Ty} {t : KTerm} {τ : Ty}
    (h : HasTyV8 bs Γ t τ) : NoComb8 t → HasTyV bs' Γ (unl t) τ := by
  induction h with
  | comb => exact fun hn => hn.elim
  | var n => exact fun _ => .var n
  | app _ _ ihf ihx => exact fun hn => .app (ihf hn.1) (ihx hn.2)

abbrev ΓK : Nat → Ty := ctx4 (.atom 0) (.atom 1) dflt dflt

theorem K_a {bs : Basis} {t : BTerm} (h : HasTyV bs ΓK t (.atom 0)) (hn : NoComb t) : t = vx := by
  nc_leaf h hn

/-- A closed term over `bs` with the principal type of `X`, at distinct atoms, defines `X` with
types (`X` other than `J`). -/
theorem tdef8_of_gen {bs : Basis8} {X : Comb8} (hX : X ≠ .J) {F : KTerm} (hF : KIn bs F)
    (h : HasTy8 F (gen8 X)) : TDef8 X bs := by
  refine ⟨F, hF, tyAs8_of_gen h, beh_of_vars hF ?_⟩
  cases X
  · have hv := hasTyV8_of (bs := bs) ΓS h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓS)
      (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    have e := S_c (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · have hv := hasTyV8_of (bs := bs) ΓB h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓB)
      (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    have e := B_c (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · have hv := hasTyV8_of (bs := bs) ΓC h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓC)
      (ctx4_flat (by trivial) (by trivial) (by trivial) flat_dflt)
      (.app (.app (.app hv (.var 0)) (.var 1)) (.var 2))
    have e := C_c (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · have hv := hasTyV8_of (bs := bs) ΓW h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓW)
      (ctx4_flat (by trivial) (by trivial) flat_dflt flat_dflt)
      (.app (.app hv (.var 0)) (.var 1))
    have e := W_b (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · have hv := hasTyV8_of (bs := bs) ΓT h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓT)
      (ctx4_flat (by trivial) (by trivial) flat_dflt flat_dflt)
      (.app (.app hv (.var 0)) (.var 1))
    have e := T_b (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · have hv := hasTyV8_of (bs := bs) ΓI h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓI)
      (ctx4_flat (by trivial) flat_dflt flat_dflt flat_dflt) (.app hv (.var 0))
    have e := I_a (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs
  · exact absurd rfl hX
  · have hv := hasTyV8_of (bs := bs) ΓK h hF
    obtain ⟨n, hs, hnc, hty⟩ := normalize8 (Γ := ΓK)
      (ctx4_flat (by trivial) (by trivial) flat_dflt flat_dflt)
      (.app (.app hv (.var 0)) (.var 1))
    have e := K_a (hasTyV_unl basisAll hty hnc) (noComb_unl hnc)
    rw [← lift_unl hnc, e] at hs
    exact hs

/-! ## With `K`, the axiom `J` is redundant -/

/-- `K (K K)` has every instance of the type of `J`. -/
theorem J_kkk_ty (a b : Ty) : HasTy8 (kK ◦ (kK ◦ kK)) (ptJ a b) :=
  .app (HasTy8.K (a ⟶ b ⟶ a ⟶ b) (a ⟶ b ⟶ b)) (.app (HasTy8.K (b ⟶ a ⟶ b) a) (HasTy8.K b a))

/-- The basis without `J`. -/
def noJ (bs : Basis8) : Basis8
  | .J => false
  | c => bs c

theorem thm8_dropJ {bs : Basis8} (hK : bs .K = true) {τ : Ty} : Thm8 bs τ → Thm8 (noJ bs) τ := by
  rintro ⟨F, hF, h⟩
  let D : Comb8 → KTerm := fun Y => match Y with
    | .J => kK ◦ (kK ◦ kK)
    | c => .comb c
  refine ⟨csub D F, kin_csub D (H := bs) ?_ hF, hasTy8_csub D (H := bs) ?_ h hF⟩
  · intro Y hY
    cases Y <;> first | exact hY | exact ⟨hK, hK, hK⟩
  · intro Y _ a b c
    cases Y <;> first | exact .comb _ a b c | exact J_kkk_ty a b

theorem thmJ_of_K {bs : Basis8} (hK : bs .K = true) : Thm8 bs (gen8 .J) :=
  ⟨kK ◦ (kK ◦ kK), ⟨hK, hK, hK⟩, J_kkk_ty _ _⟩

/-! ## The typed table and the table of logics -/

/-- With `K` in the basis and `X` other than `J`: condition under which the type of `X` is shown
not to be a theorem. -/
def lk8 (X : Comb8) (s b c w t i : Bool) : Bool :=
  uneg8 X s b c w t i false true ||
    (match X with
     | .S | .C | .T => !s && !c && !t
     | _ => false)

/-- Condition under which the type of `X` is shown not to be a theorem. -/
def lneg8 (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match k with
  | false =>
    match X with
    | .S => !tpos7 .S s b c w t i j | .B => !tpos7 .B s b c w t i j | .C => !tpos7 .C s b c w t i j
    | .W => !tpos7 .W s b c w t i j | .T => !tpos7 .T s b c w t i j | .I => !tpos7 .I s b c w t i j
    | .J => !tpos7 .J s b c w t i j | .K => true
  | true =>
    match X with
    | .J => false
    | X => lk8 X s b c w t i

/-- Condition under which the type of `X` is shown to be a theorem. -/
def lpos8 (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match X with
  | .J => k || tpos8 .J s b c w t i j k
  | X => tpos8 X s b c w t i j k

theorem lpos8_sound {bs : Basis8} (X : Comb8)
    (h : lpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    Thm8 bs (gen8 X) := by
  cases X <;> simp only [lpos8, Bool.or_eq_true] at h
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)
  · rcases h with h | h
    · exact thmJ_of_K h
    · exact thm8_of_tdef8 (tpos8_sound _ h)
  · exact thm8_of_tdef8 (tpos8_sound _ h)

theorem gen8_e8 (X : Comb) : gen8 (e8 X) = gen X := pt8_e8 X _ _ _

theorem lk8_sound {bs : Basis8} (hK : bs .K = true) (X : Comb8) (hX : X ≠ .J)
    (h : lk8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) = true) : ¬ Thm8 bs (gen8 X) := by
  intro ht
  simp only [lk8, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨F', hF', hty'⟩ := thm8_dropJ hK ht
    have hd := def8_of_tdef8 (tdef8_of_gen hX hF' hty')
    refine uneg8_sound (bs := noJ bs) X ?_ hd
    have : noJ bs .K = true := hK
    rw [this]
    exact h
  · cases X <;> simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    · exact not_thm_BWIJK h.1.1 h.1.2 h.2 .S (.inl rfl) ht
    · cases h
    · exact not_thm_BWIJK h.1.1 h.1.2 h.2 .C (.inr (.inl rfl)) ht
    · cases h
    · exact not_thm_BWIJK h.1.1 h.1.2 h.2 .T (.inr (.inr rfl)) ht
    · cases h
    · cases h
    · cases h

theorem lneg8_sound {bs : Basis8} (X : Comb8)
    (h : lneg8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ Thm8 bs (gen8 X) := by
  intro ht
  cases hK : bs .K with
  | false =>
    rw [hK] at h
    have old : ∀ Y : Comb, Thm8 bs (gen8 (e8 Y)) →
        tpos7 Y (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true := by
      intro Y hY
      rw [gen8_e8] at hY
      exact (thm7_iff (dn bs) Y).1 (thm_of_thm8 hK hY)
    cases X
    · have := old .S ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .B ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .C ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .W ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .T ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .I ht; simp only [lneg8] at h; rw [this] at h; cases h
    · have := old .J ht; simp only [lneg8] at h; rw [this] at h; cases h
    · obtain ⟨F, hF, hty⟩ := ht
      exact no_K_without_K hK (def8_of_tdef8 (tdef8_of_gen (by decide) hF hty))
  | true =>
    rw [hK] at h
    cases X
    · exact lk8_sound hK .S (by decide) h ht
    · exact lk8_sound hK .B (by decide) h ht
    · exact lk8_sound hK .C (by decide) h ht
    · exact lk8_sound hK .W (by decide) h ht
    · exact lk8_sound hK .T (by decide) h ht
    · exact lk8_sound hK .I (by decide) h ht
    · cases h
    · exact lk8_sound hK .K (by decide) h ht

/-- **The table of logics for eight combinators.**  The principal type of `X` is a theorem of
the logic of `bs` if and only if `lpos8 X` holds of the membership bits. -/
theorem thm8_iff (bs : Basis8) (X : Comb8) :
    Thm8 bs (gen8 X) ↔
      lpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true := by
  constructor
  · intro h
    cases hp : lpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) with
    | true => rfl
    | false =>
      have hn : lneg8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true := by
        revert hp
        cases X <;> cases bs .S <;> cases bs .B <;> cases bs .C <;> cases bs .W <;>
          cases bs .T <;> cases bs .I <;> cases bs .J <;> cases bs .K <;> decide
      exact absurd h (lneg8_sound X hn)
  · exact lpos8_sound X

/-- **The table of logics**, for the Hilbert system. -/
theorem hil8_table (bs : Basis8) (X : Comb8) :
    Hil8 bs (gen8 X) ↔
      lpos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true :=
  (hil8_iff bs (gen8 X)).trans (thm8_iff bs X)

/-- Condition under which `X` is shown not definable with types. -/
def tneg8 (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match X with
  | .J => uneg8 .J s b c w t i j k
  | X => lneg8 X s b c w t i j k

theorem tneg8_sound {bs : Basis8} (X : Comb8)
    (h : tneg8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ TDef8 X bs := by
  intro hd
  cases X
  · exact lneg8_sound .S h (thm8_of_tdef8 hd)
  · exact lneg8_sound .B h (thm8_of_tdef8 hd)
  · exact lneg8_sound .C h (thm8_of_tdef8 hd)
  · exact lneg8_sound .W h (thm8_of_tdef8 hd)
  · exact lneg8_sound .T h (thm8_of_tdef8 hd)
  · exact lneg8_sound .I h (thm8_of_tdef8 hd)
  · exact uneg8_sound .J h (def8_of_tdef8 hd)
  · exact lneg8_sound .K h (thm8_of_tdef8 hd)

/-- The pairs of the typed table that these criteria do not decide (settled negatively in
`Ski.KInter`): `J` from `{B, W, K}` and from `{B, W, I, K}`. -/
def topen8 (X : Comb8) (s b c w t _i j k : Bool) : Bool :=
  match X with
  | .J => !s && b && !c && w && !t && !j && k
  | _ => false

set_option maxRecDepth 1000000 in
/-- In the typed table every pair is positive, negative or one of the two that these criteria
leave undecided, and only one of the three. -/
theorem topen8_iff :
    bases8.all (fun (s, b, c, w, t, i, j, k) => combs8.all fun X =>
      (tpos8 X s b c w t i j k || tneg8 X s b c w t i j k) == !topen8 X s b c w t i j k &&
        !(tpos8 X s b c w t i j k && tneg8 X s b c w t i j k)) = true := by
  decide

set_option maxRecDepth 1000000 in
/-- Counts over the 1024 pairs, for these criteria (`ttable8'_counts` in `Ski.KInter` has the
final typed counts, 346 and 678).  Typed criteria: 346 positive, 676 negative (2 undecided).  Criteria
for the logics: 372 positive, 652 negative.  The positive criteria differ at 26 pairs (all for
`J`, by the definition of `lpos8`); at 24 of them these typed criteria are negative, and the
other 2 are the undecided pairs. -/
theorem ttable8_counts :
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && tpos8 X s b c w t i j k).length = 346 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && tneg8 X s b c w t i j k).length = 676 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && lpos8 X s b c w t i j k).length = 372 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && lneg8 X s b c w t i j k).length = 652 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => lpos8 X s b c w t i j k != tpos8 X s b c w t i j k).length = 26 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => lpos8 X s b c w t i j k && tneg8 X s b c w t i j k).length = 24 := by
  decide

end KTable
