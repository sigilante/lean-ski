import Ski.FullTable

/-!
# Definability with types

Simple types over atoms with one constructor `⟶`.  Each of the seven combinators has every
substitution instance of its principal type, and application is modus ponens (`HasTy`).

`TDef X bs`: some closed term over the basis `bs` reduces as `X` does on all arguments and has
every instance of the principal type of `X`.

* Positive results (`tpos7_sound`): typed witnesses.  `C` from `B`, `T`; `T` from `C`, `I`;
  `W` from `S`, `C` and from `S`, `T`; `S` from `B`, `C`, `W`; `J` from `B`, `S`, `C`.
* Negative results (`mneg7_sound`): `TDef X bs` implies `Def7 X bs`, so every untyped negative is
  a typed one; and a finite matrix `(V, ⟶, D)` with `D` closed under modus ponens in which the
  types of the basis are valid and the type of `X` is not (`Mat.valid_of_tdef`).  The matrix
  argument shows more than the statement: no closed term over the basis has the type at all.

Only `matL3` is used for the final table (`tdef7_iff` in `Ski.TypedWeight`); the other three
give `mneg7_sound`.  The matrices: `matIJ` (valid: `I`, `J`), `matSWIJ` (valid: `S`, `W`, `I`, `J`), `matL3`, the
Łukasiewicz three-element chain (valid: `B`, `C`, `T`, `I`, `J`), and `matBIJ`, a four-element
chain with a product that does not commute (valid: `B`, `I`, `J`).
-/

set_option autoImplicit false

namespace TypedTable
open WeakBases HelperComplete HelperTable FullTable

/-! ## Types and typing -/

/-- Simple types. -/
inductive Ty
  | atom (n : Nat)
  | arr (a b : Ty)
  deriving DecidableEq, Repr

infixr:60 " ⟶ " => Ty.arr

abbrev ptS (a b c : Ty) : Ty := (a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c
abbrev ptB (a b c : Ty) : Ty := (b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c
abbrev ptC (a b c : Ty) : Ty := (a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c
abbrev ptW (a b : Ty) : Ty := (a ⟶ a ⟶ b) ⟶ a ⟶ b
abbrev ptT (a b : Ty) : Ty := a ⟶ (a ⟶ b) ⟶ b
abbrev ptI (a : Ty) : Ty := a ⟶ a
abbrev ptJ (a b : Ty) : Ty := (a ⟶ b ⟶ b) ⟶ a ⟶ b ⟶ a ⟶ b

/-- The principal type of `X` at the instance `a b c` (unused arguments are ignored). -/
def pt (X : Comb) (a b c : Ty) : Ty :=
  match X with
  | .S => ptS a b c | .B => ptB a b c | .C => ptC a b c | .W => ptW a b | .T => ptT a b
  | .I => ptI a | .J => ptJ a b

/-- Typing of closed terms: a combinator has every instance of its principal type; application
is modus ponens.  Variables have no type. -/
inductive HasTy : BTerm → Ty → Prop
  | comb (X : Comb) (a b c : Ty) : HasTy (.comb X) (pt X a b c)
  | app {f x : BTerm} {a b : Ty} : HasTy f (a ⟶ b) → HasTy x a → HasTy (f ⋄ x) b

theorem HasTy.S (a b c : Ty) : HasTy cS (ptS a b c) := .comb .S a b c
theorem HasTy.B (a b c : Ty) : HasTy cB (ptB a b c) := .comb .B a b c
theorem HasTy.C (a b c : Ty) : HasTy cC (ptC a b c) := .comb .C a b c
theorem HasTy.W (a b : Ty) : HasTy cW (ptW a b) := .comb .W a b a
theorem HasTy.T (a b : Ty) : HasTy cT (ptT a b) := .comb .T a b a
theorem HasTy.I (a : Ty) : HasTy cI (ptI a) := .comb .I a a a
theorem HasTy.J (a b : Ty) : HasTy cJ (ptJ a b) := .comb .J a b a

/-- `F` has every instance of the principal type of `X`. -/
def TyAs (X : Comb) (F : BTerm) : Prop := ∀ a b c, HasTy F (pt X a b c)

/-- `F` reduces as `X` does, on all arguments. -/
def Beh (X : Comb) (bs : Basis) (F : BTerm) : Prop :=
  match X with
  | .S => ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | .B => ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | .C => ∀ x y z, BSteps bs (F ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)
  | .W => ∀ x y, BSteps bs (F ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | .T => ∀ x y, BSteps bs (F ⋄ x ⋄ y) (y ⋄ x)
  | .I => ∀ x, BSteps bs (F ⋄ x) x
  | .J => ∀ x y z w, BSteps bs (F ⋄ x ⋄ y ⋄ z ⋄ w) ((x ⋄ y) ⋄ ((x ⋄ w) ⋄ z))

/-- `F` is a typed definition of `X` over `bs`. -/
structure Impl (X : Comb) (bs : Basis) (F : BTerm) : Prop where
  inB : InBasis bs F
  ty : TyAs X F
  beh : Beh X bs F

/-- Typed definability: a closed term over `bs` that reduces as `X` and has every instance of
the principal type of `X`. -/
def TDef (X : Comb) (bs : Basis) : Prop := ∃ F, Impl X bs F

/-- Typed definability implies definability. -/
theorem def7_of_tdef {X : Comb} {bs : Basis} : TDef X bs → Def7 X bs := by
  rintro ⟨F, hF, -, hb⟩
  cases X <;> exact ⟨F, hF, hb⟩

/-! ## Typed witnesses -/

theorem impl_self {bs : Basis} (X : Comb) (h : bs X = true) : Impl X bs (.comb X) := by
  refine ⟨h, fun a b c => .comb X a b c, ?_⟩
  cases X
  · exact fun x y z => .single (.S x y z h)
  · exact fun x y z => .single (.B x y z h)
  · exact fun x y z => .single (.C x y z h)
  · exact fun x y => .single (.W x y h)
  · exact fun x y => .single (.T x y h)
  · exact fun x => .single (.I x h)
  · exact fun x y z w => .single (.J x y z w h)

/-- `C I` has the type of `T`. -/
theorem T_ci_ty (a b : Ty) : HasTy (cC ⋄ cI) (ptT a b) := .app (.C _ _ _) (.I _)

/-- `R = B B T`, with `R x y z →* y z x`. -/
theorem R_bt_ty (a b c : Ty) : HasTy R_bt (a ⟶ (b ⟶ a ⟶ c) ⟶ b ⟶ c) :=
  .app (.app (.B _ _ _) (.B _ _ _)) (.T _ _)

/-- `B (T (B B T)) (B B T)` has the type of `C`. -/
theorem C_bt_ty (a b c : Ty) : HasTy C_bt (ptC a b c) :=
  .app (.app (.B _ _ _) (.app (.T _ _) (R_bt_ty _ _ _))) (R_bt_ty _ _ _)

/-- `C (S (C C) (C C))` has the type of `W`. -/
theorem W_sc_ty (a b : Ty) : HasTy W_sc (ptW a b) :=
  .app (.C _ _ _) (.app (.app (.S _ _ _) (.app (.C _ _ _) (.C _ _ _))) (.app (.C _ _ _) (.C _ _ _)))

/-- `S T` has the type of `W`. -/
theorem W_st_ty (a b : Ty) : HasTy W_st (ptW a b) := .app (.S _ _ _) (.T _ _)

/-- `B (B (B w) c) (B B)` has the type of `S` when `c`, `w` have the types of `C`, `W`. -/
theorem S_of_ty {c w : BTerm} (hc : ∀ a b c', HasTy c (ptC a b c'))
    (hw : ∀ a b, HasTy w (ptW a b)) (a b c' : Ty) : HasTy (S_of c w) (ptS a b c') :=
  .app (.app (.B _ _ _) (.app (.app (.B _ _ _) (.app (.B _ _ _) (hw _ _))) (hc _ _ _)))
    (.app (.B _ _ _) (.B _ _ _))

/-- `s (B c (B (B B) (B B))) c` has the type of `J` when `s`, `c` have the types of `S`, `C`. -/
theorem J_of2_ty {s c : BTerm} (hs : ∀ a b c', HasTy s (ptS a b c'))
    (hc : ∀ a b c', HasTy c (ptC a b c')) (a b : Ty) : HasTy (J_of2 s c) (ptJ a b) :=
  .app (.app (hs _ _ _) (.app (.app (.B _ _ _) (hc _ _ _))
    (.app (.app (.B _ _ _) (.app (.B _ _ _) (.B _ _ _))) (.app (.B _ _ _) (.B _ _ _))))) (hc _ _ _)

/-! ## The matrix method -/

/-- A matrix on `n` values: an implication and a set of designated values. -/
structure Mat (n : Nat) where
  imp : Fin n → Fin n → Fin n
  des : Fin n → Bool

namespace Mat
variable {n : Nat} (M : Mat n)

/-- The value of a type under a valuation of the atoms. -/
def ev (v : Nat → Fin n) : Ty → Fin n
  | .atom k => v k
  | .arr a b => M.imp (ev v a) (ev v b)

/-- The designated values are closed under modus ponens. -/
def MP : Prop := ∀ x y, M.des x = true → M.des (M.imp x y) = true → M.des y = true

/-- The value of the principal type of `X` at the values `x y z`. -/
def val (X : Comb) (x y z : Fin n) : Fin n :=
  match X with
  | .S => M.imp (M.imp x (M.imp y z)) (M.imp (M.imp x y) (M.imp x z))
  | .B => M.imp (M.imp y z) (M.imp (M.imp x y) (M.imp x z))
  | .C => M.imp (M.imp x (M.imp y z)) (M.imp y (M.imp x z))
  | .W => M.imp (M.imp x (M.imp x y)) (M.imp x y)
  | .T => M.imp x (M.imp (M.imp x y) y)
  | .I => M.imp x x
  | .J => M.imp (M.imp x (M.imp y y)) (M.imp x (M.imp y (M.imp x y)))

/-- The principal type of `X` is valid: designated at all values. -/
def Valid (X : Comb) : Prop := ∀ x y z, M.des (M.val X x y z) = true

theorem ev_pt (v : Nat → Fin n) (X : Comb) (a b c : Ty) :
    M.ev v (pt X a b c) = M.val X (M.ev v a) (M.ev v b) (M.ev v c) := by
  cases X <;> rfl

/-- Soundness: every type of a closed term over `bs` is designated under every valuation. -/
theorem sound {bs : Basis} (hmp : M.MP) (hbs : ∀ Y, bs Y = true → M.Valid Y) :
    ∀ {F : BTerm} {τ : Ty}, HasTy F τ → InBasis bs F → ∀ v, M.des (M.ev v τ) = true := by
  intro F τ h
  induction h with
  | comb X a b c =>
    intro hF v
    rw [ev_pt]
    exact hbs X hF _ _ _
  | app _ _ ihf ihx =>
    intro hF v
    exact hmp _ _ (ihx hF.2 v) (ihf hF.1 v)

/-- The valuation sending atoms `0`, `1`, `2` to `x`, `y`, `z`. -/
def val3 (x y z : Fin n) : Nat → Fin n
  | 0 => x
  | 1 => y
  | _ => z

/-- If a closed term over `bs` has the principal type of `X` at three distinct atoms, and the
types of `bs` are valid in `M`, then the type of `X` is valid in `M`. -/
theorem valid_of_hasTy {bs : Basis} (hmp : M.MP) (hbs : ∀ Y, bs Y = true → M.Valid Y)
    {X : Comb} {F : BTerm} (hF : InBasis bs F)
    (h : HasTy F (pt X (.atom 0) (.atom 1) (.atom 2))) : M.Valid X := by
  intro x y z
  have := M.sound hmp hbs h hF (val3 x y z)
  rw [ev_pt] at this
  exact this

theorem valid_of_tdef {bs : Basis} (hmp : M.MP) (hbs : ∀ Y, bs Y = true → M.Valid Y)
    {X : Comb} : TDef X bs → M.Valid X := by
  rintro ⟨F, hF, hty, -⟩
  exact M.valid_of_hasTy hmp hbs hF (hty _ _ _)

end Mat

/-- A matrix from a table of rows: `imp x y` is entry `y` of row `x`. -/
def tbl (n : Nat) (h : 0 < n) (t : List (List Nat)) : Fin n → Fin n → Fin n :=
  fun x y => ⟨((t.getD x.val []).getD y.val 0) % n, Nat.mod_lt _ h⟩

/-- Values `0 = ⊥`, `1 = u`, `2 = e`, designated `e`.  `⊥ ⟶ y = e`, `e ⟶ y = y`, `u ⟶ u = e`,
`u ⟶ e = ⊥`, `u ⟶ ⊥ = e`. -/
def matIJ : Mat 3 := ⟨tbl 3 (by decide) [[2, 2, 2], [2, 2, 0], [0, 1, 2]], fun x => x.val == 2⟩

/-- As `matIJ` with `u ⟶ ⊥ = ⊥`. -/
def matSWIJ : Mat 3 := ⟨tbl 3 (by decide) [[2, 2, 2], [0, 2, 0], [0, 1, 2]], fun x => x.val == 2⟩

/-- The Łukasiewicz three-element chain. -/
def matL3 : Mat 3 := ⟨tbl 3 (by decide) [[2, 2, 2], [1, 2, 2], [0, 1, 2]], fun x => x.val == 2⟩

/-- The chain `0 < a < b < 1` with the product `b·b = b`, `b·a = a`, `a·b = a·a = 0`:
`y ⟶ z` is the largest `x` with `x·y ≤ z`. -/
def matBIJ : Mat 4 :=
  ⟨tbl 4 (by decide) [[3, 3, 3, 3], [1, 3, 3, 3], [1, 1, 3, 3], [0, 1, 2, 3]], fun x => x.val == 3⟩

/-- The combinators whose types are valid in each matrix. -/
def vIJ : Comb → Bool | .I | .J => true | _ => false
def vSWIJ : Comb → Bool | .S | .W | .I | .J => true | _ => false
def vL3 : Comb → Bool | .B | .C | .T | .I | .J => true | _ => false
def vBIJ : Comb → Bool | .B | .I | .J => true | _ => false

theorem matIJ_mp : matIJ.MP := by unfold Mat.MP; decide
theorem matSWIJ_mp : matSWIJ.MP := by unfold Mat.MP; decide
theorem matL3_mp : matL3.MP := by unfold Mat.MP; decide
theorem matBIJ_mp : matBIJ.MP := by unfold Mat.MP; decide

theorem matIJ_valid (X : Comb) : matIJ.Valid X ↔ vIJ X = true := by
  cases X <;> unfold Mat.Valid <;> decide
theorem matSWIJ_valid (X : Comb) : matSWIJ.Valid X ↔ vSWIJ X = true := by
  cases X <;> unfold Mat.Valid <;> decide
theorem matL3_valid (X : Comb) : matL3.Valid X ↔ vL3 X = true := by
  cases X <;> unfold Mat.Valid <;> decide
theorem matBIJ_valid (X : Comb) : matBIJ.Valid X ↔ vBIJ X = true := by
  cases X <;> unfold Mat.Valid <;> decide

/-! ## The positive criterion -/

/-- Condition under which `X` is shown definable with types. -/
def tpos7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  match X with
  | .S => s || (b && w && (c || t))
  | .B => b
  | .C => c || (b && t)
  | .W => w || (s && (c || t))
  | .T => t || (c && i)
  | .I => i
  | .J => j || (b && (s || w) && (c || t))

theorem implC {bs : Basis} (h : bs .C = true ∨ (bs .B = true ∧ bs .T = true)) :
    ∃ c, Impl .C bs c := by
  rcases h with hC | ⟨hB, hT⟩
  · exact ⟨_, impl_self .C hC⟩
  · exact ⟨C_bt, C_bt_inBasis hB hT, fun a b c => C_bt_ty a b c, C_bt_spec hB hT⟩

theorem implW {bs : Basis}
    (h : bs .W = true ∨ (bs .S = true ∧ (bs .C = true ∨ bs .T = true))) : ∃ w, Impl .W bs w := by
  rcases h with hW | ⟨hS, hC | hT⟩
  · exact ⟨_, impl_self .W hW⟩
  · exact ⟨W_sc, ⟨hC, ⟨⟨hS, ⟨hC, hC⟩⟩, ⟨hC, hC⟩⟩⟩, fun a b _ => W_sc_ty a b, W_sc_spec hS hC⟩
  · have hsub := sub_ST hS hT
    exact ⟨W_st, inBasis_mono hsub W_st_inBasis, fun a b _ => W_st_ty a b,
      fun x y => bsteps_mono hsub (W_st_spec x y)⟩

theorem implS {bs : Basis}
    (h : bs .S = true ∨ (bs .B = true ∧ bs .W = true ∧ (bs .C = true ∨ (bs .B = true ∧ bs .T = true)))) :
    ∃ s, Impl .S bs s := by
  rcases h with hS | ⟨hB, hW, hCT⟩
  · exact ⟨_, impl_self .S hS⟩
  · obtain ⟨c, hc⟩ := implC hCT
    exact ⟨S_of c cW, S_of_inBasis hB hc.inB hW,
      fun a b c' => S_of_ty (fun a b c' => hc.ty a b c') (fun a b => HasTy.W a b) a b c',
      S_of_spec hB hc.beh (fun x y => .single (.W x y hW))⟩

theorem tpos7_sound {bs : Basis} (X : Comb)
    (h : tpos7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) : TDef X bs := by
  cases X <;> simp only [tpos7, Bool.or_eq_true, Bool.and_eq_true] at h
  · -- S
    rcases h with hS | ⟨⟨hB, hW⟩, hCT⟩
    · exact implS (.inl hS)
    · exact implS (.inr ⟨hB, hW, hCT.imp id fun hT => ⟨hB, hT⟩⟩)
  · exact ⟨_, impl_self .B h⟩
  · -- C
    exact implC h
  · -- W
    exact implW h
  · -- T
    rcases h with hT | ⟨hC, hI⟩
    · exact ⟨_, impl_self .T hT⟩
    · exact ⟨cC ⋄ cI, ⟨hC, hI⟩, fun a b _ => T_ci_ty a b, fun x y =>
        .step (.C cI x y hC) (.step (.appL x (.I y hI)) (.refl _))⟩
  · exact ⟨_, impl_self .I h⟩
  · -- J
    rcases h with hJ | ⟨⟨hB, hSW⟩, hCT⟩
    · exact ⟨_, impl_self .J hJ⟩
    · have hCT' : bs .C = true ∨ (bs .B = true ∧ bs .T = true) := hCT.imp id fun hT => ⟨hB, hT⟩
      obtain ⟨c, hc⟩ := implC hCT'
      obtain ⟨s, hs⟩ : ∃ s, Impl .S bs s :=
        implS (hSW.imp id fun hW => ⟨hB, hW, hCT'⟩)
      exact ⟨J_of2 s c, J_of2_inBasis hB hs.inB hc.inB,
        fun a b _ => J_of2_ty (fun a b c' => hs.ty a b c') (fun a b c' => hc.ty a b c') a b,
        J_of2_spec hB hs.beh hc.beh⟩

/-! ## The negative criterion -/

/-- Every member of the basis `s b c w t i j` lies in the set `v`. -/
def inside (v : Comb → Bool) (s b c w t i j : Bool) : Bool :=
  (!s || v .S) && (!b || v .B) && (!c || v .C) && (!w || v .W) && (!t || v .T) && (!i || v .I) &&
    (!j || v .J)

/-- The basis lies in the valid set `v` of a matrix and `X` does not. -/
def mneg (v : Comb → Bool) (X : Comb) (s b c w t i j : Bool) : Bool :=
  inside v s b c w t i j && !v X

theorem mneg_sound {n : Nat} (M : Mat n) (hmp : M.MP) (v : Comb → Bool)
    (hv : ∀ X, M.Valid X ↔ v X = true) {bs : Basis} (X : Comb)
    (h : mneg v X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) :
    ¬ TDef X bs := by
  simp only [mneg, inside, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hb⟩, hc⟩, hw⟩, ht⟩, hi⟩, hj⟩, hX⟩ := h
  have hbs : ∀ Y, bs Y = true → M.Valid Y := by
    intro Y hY
    rw [hv]
    cases Y
    · exact hs.resolve_left (by simp [hY])
    · exact hb.resolve_left (by simp [hY])
    · exact hc.resolve_left (by simp [hY])
    · exact hw.resolve_left (by simp [hY])
    · exact ht.resolve_left (by simp [hY])
    · exact hi.resolve_left (by simp [hY])
    · exact hj.resolve_left (by simp [hY])
  intro hd
  have := (hv X).1 (M.valid_of_tdef hmp hbs hd)
  rw [hX] at this
  exact Bool.noConfusion this

/-- Not definable with types by the matrices alone: `X` is not definable at all (`neg7`), or one
of the four matrices separates it from the basis.  (The full negative criterion is `tneg7` in
`Ski.TypedWeight`.) -/
def mneg7 (X : Comb) (s b c w t i j : Bool) : Bool :=
  neg7 X s b c w t i j || mneg vIJ X s b c w t i j || mneg vSWIJ X s b c w t i j ||
    mneg vL3 X s b c w t i j || mneg vBIJ X s b c w t i j

theorem mneg7_sound {bs : Basis} (X : Comb)
    (h : mneg7 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) = true) :
    ¬ TDef X bs := by
  simp only [mneg7, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact fun hd => neg7_sound X h (def7_of_tdef hd)
  · exact mneg_sound matIJ matIJ_mp vIJ matIJ_valid X h
  · exact mneg_sound matSWIJ matSWIJ_mp vSWIJ matSWIJ_valid X h
  · exact mneg_sound matL3 matL3_mp vL3 matL3_valid X h
  · exact mneg_sound matBIJ matBIJ_mp vBIJ matBIJ_valid X h

/-- The two criteria never hold together, and `tpos7` implies `pos7`. -/
theorem tpos7_mneg7 :
    bases7.all (fun (s, b, c, w, t, i, j) => combs7.all fun X =>
      !(tpos7 X s b c w t i j && mneg7 X s b c w t i j) &&
        (!tpos7 X s b c w t i j || pos7 X s b c w t i j)) = true := by
  set_option maxRecDepth 100000 in
  decide

/-- Counts over the 448 pairs (basis, combinator outside it): `tpos7` holds in 86, `mneg7` in 319,
neither in 43; of the 170 pairs where `pos7` holds, `mneg7` holds in 41. -/
theorem mtable7_counts :
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j && tpos7 X s b c w t i j).length = 86 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j && mneg7 X s b c w t i j).length = 319 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => !member7 X s b c w t i j && !tpos7 X s b c w t i j &&
        !mneg7 X s b c w t i j).length = 43 ∧
    (bases7.flatMap fun (s, b, c, w, t, i, j) =>
      combs7.filter fun X => pos7 X s b c w t i j && mneg7 X s b c w t i j).length = 41 := by
  set_option maxRecDepth 100000 in
  decide

end TypedTable
