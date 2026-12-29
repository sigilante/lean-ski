import Ski.KNeg

/-!
# Eight combinators: the untyped table

`upos8_sound` (in `Ski.KTable`) and `uneg8_sound` decide 1015 of the 1024 pairs of a basis and a
combinator outside it; `utable8_counts` counts them, and `uopen8_iff` lists the nine left open:
`S`, `C`, `T`, `J` from `{B, W, K}` and from `{B, W, I, K}`, and `B` from `{J, K}`.
(`Ski.KInter` closes the first eight, `not_def_BWIK`, and `Ski.KJK` the last, `not_defB_JK`;
the complete table is `def8_iff_upos8'` in `Ski.KJK`.)
-/

set_option autoImplicit false

namespace KTable
open WeakBases HelperComplete HelperTable FullTable TypedTable

/-- With `K` in the basis, `W` gives `I`; likewise `C` gives `I` and `S` gives `W` below. -/
theorem defI_of_W {bs : Basis8} (hK : bs .K = true) (h : Def8 .W bs) : Def8 .I bs :=
  Def8.trans (H := ofList [.W, .K]) (fun Y hY => by
    cases Y <;> first | exact h | exact Def8.self hK | exact absurd hY (by decide)) I_wk

theorem defI_of_C {bs : Basis8} (hK : bs .K = true) (h : Def8 .C bs) : Def8 .I bs :=
  Def8.trans (H := ofList [.C, .K]) (fun Y hY => by
    cases Y <;> first | exact h | exact Def8.self hK | exact absurd hY (by decide)) I_ck

theorem defW_of_S {bs : Basis8} (hK : bs .K = true) (h : Def8 .S bs) : Def8 .W bs :=
  Def8.trans (H := ofList [.S, .K]) (fun Y hY => by
    cases Y <;> first | exact h | exact Def8.self hK | exact absurd hY (by decide)) W_sk

theorem defC_of_TJ {bs : Basis8} (hJ : bs .J = true) (h : Def8 .T bs) : Def8 .C bs :=
  Def8.trans (H := ofList [.T, .J]) (fun Y hY => by
    cases Y <;> first | exact h | exact Def8.self hJ | exact absurd hY (by decide))
    (old_rule .C bTJ (by decide) _ (by intro c; cases c <;> decide))

/-- Inside `{B, J, K}`, with `K` present, none of `S`, `C`, `W`, `T`, `I` is defined. -/
theorem not_def_BJK {bs : Basis8} (hS : bs .S = false) (hC : bs .C = false)
    (hW : bs .W = false) (hT : bs .T = false) (hI : bs .I = false) (hK : bs .K = true)
    (X : Comb8) (hX : X = .S ∨ X = .C ∨ X = .W ∨ X = .T ∨ X = .I) : ¬ Def8 X bs := by
  have nI := not_defI_BJK hS hC hW hT hI
  rcases hX with rfl | rfl | rfl | rfl | rfl
  · exact fun h => nI (defI_of_W hK (defW_of_S hK h))
  · exact fun h => nI (defI_of_C hK h)
  · exact fun h => nI (defI_of_W hK h)
  · cases hJ : bs .J with
    | true => exact fun h => nI (defI_of_C hK (defC_of_TJ hJ h))
    | false => exact not_def_BIK hS hC hW hT hJ .T (.inl rfl)
  · exact nI

/-- Condition under which `X` is shown not definable. -/
def uneg8 (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match k with
  | false =>
    match X with
    | .S => !pos7 .S s b c w t i j | .B => !pos7 .B s b c w t i j | .C => !pos7 .C s b c w t i j
    | .W => !pos7 .W s b c w t i j | .T => !pos7 .T s b c w t i j | .I => !pos7 .I s b c w t i j
    | .J => !pos7 .J s b c w t i j | .K => true
  | true =>
    match X with
    | .S => (!s && !b && !j) || (!s && !w && !j) || (!s && !c && !w && !t && !i)
    | .B => !s && !b && !j
    | .C => (!s && !c && !w && !t && !j) || (!s && !b && !c && !j) ||
        (!s && !c && !w && !t && !i)
    | .W => (!s && !w && !j) || (!s && !c && !w && !t && !i)
    | .T => (!s && !c && !w && !t && !j) || (!s && !b && !c && !t && !j) ||
        (!s && !c && !w && !t && !i)
    | .I => (!s && !c && !w && !t && !i) || (!s && !b && !c && !w && !i && !j)
    | .J => (!s && !b && !j) || (!s && !w && !j)
    | .K => false

theorem uneg8_sound {bs : Basis8} (X : Comb8)
    (h : uneg8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    ¬ Def8 X bs := by
  intro hd
  cases hK : bs .K with
  | false =>
    rw [hK] at h
    cases X
    · have := pos7_of_def8 hK .S hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .B hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .C hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .W hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .T hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .I hd; simp only [uneg8] at h; rw [this] at h; cases h
    · have := pos7_of_def8 hK .J hd; simp only [uneg8] at h; rw [this] at h; cases h
    · exact no_K_without_K hK hd
  | true =>
    rw [hK] at h
    cases X <;>
      simp only [uneg8, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    · rcases h with (⟨⟨hS, hB⟩, hJ⟩ | ⟨⟨hS, hW⟩, hJ⟩) | ⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hI⟩
      · exact not_def_noSBJ hS hB hJ .S (.inl rfl) hd
      · exact not_def_noSWJ hS hW hJ .S (.inl rfl) hd
      · exact not_def_BJK hS hC hW hT hI hK .S (.inl rfl) hd
    · obtain ⟨⟨hS, hB⟩, hJ⟩ := h
      exact not_def_noSBJ hS hB hJ .B (.inr (.inl rfl)) hd
    · rcases h with (⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hJ⟩ | ⟨⟨⟨hS, hB⟩, hC⟩, hJ⟩) | ⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hI⟩
      · exact not_def_BIK hS hC hW hT hJ .C (.inr rfl) hd
      · exact not_defC_WTIK hS hB hC hJ hd
      · exact not_def_BJK hS hC hW hT hI hK .C (.inr (.inl rfl)) hd
    · rcases h with ⟨⟨hS, hW⟩, hJ⟩ | ⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hI⟩
      · exact not_def_noSWJ hS hW hJ .W (.inr (.inl rfl)) hd
      · exact not_def_BJK hS hC hW hT hI hK .W (.inr (.inr (.inl rfl))) hd
    · rcases h with (⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hJ⟩ | ⟨⟨⟨⟨hS, hB⟩, hC⟩, hT⟩, hJ⟩) |
        ⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hI⟩
      · exact not_def_BIK hS hC hW hT hJ .T (.inl rfl) hd
      · exact not_defT_WIK hS hB hC hT hJ hd
      · exact not_def_BJK hS hC hW hT hI hK .T (.inr (.inr (.inr (.inl rfl)))) hd
    · rcases h with ⟨⟨⟨⟨hS, hC⟩, hW⟩, hT⟩, hI⟩ | ⟨⟨⟨⟨⟨hS, hB⟩, hC⟩, hW⟩, hI⟩, hJ⟩
      · exact not_defI_BJK hS hC hW hT hI hd
      · exact not_defI_TK hS hB hC hW hI hJ hd
    · rcases h with ⟨⟨hS, hB⟩, hJ⟩ | ⟨⟨hS, hW⟩, hJ⟩
      · exact not_def_noSBJ hS hB hJ .J (.inr (.inr rfl)) hd
      · exact not_def_noSWJ hS hW hJ .J (.inr (.inr rfl)) hd
    · cases h

/-! ## The table -/

def mk8 (s b c w t i j k : Bool) : Basis8
  | .S => s | .B => b | .C => c | .W => w | .T => t | .I => i | .J => j | .K => k

def combs8 : List Comb8 := [.S, .B, .C, .W, .T, .I, .J, .K]

/-- The criterion for the positive half: membership in the closure under `urules`. -/
def upos8 (X : Comb8) (s b c w t i j k : Bool) : Bool := clo urules (mk8 s b c w t i j k) X

theorem upos8_sound' {bs : Basis8} (X : Comb8)
    (h : upos8 X (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = true) :
    Def8 X bs := by
  have e : mk8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K) = bs := by
    funext c; cases c <;> rfl
  have := upos8_sound (mk8 (bs .S) (bs .B) (bs .C) (bs .W) (bs .T) (bs .I) (bs .J) (bs .K)) X h
  rw [e] at this
  exact this

/-- The pairs that these criteria do not decide (all settled negatively in `Ski.KInter` and
`Ski.KJK`): `S`, `C`, `T`, `J` from `{B, W, K}` and `{B, W, I, K}`; `B` from
`{J, K}`. -/
def uopen8 (X : Comb8) (s b c w t i j k : Bool) : Bool :=
  match X with
  | .S | .C | .T | .J => !s && b && !c && w && !t && !j && k
  | .B => !s && !b && !c && !w && !t && !i && j && k
  | _ => false

/-- All 256 bases as bit tuples `(s, b, c, w, t, i, j, k)`. -/
def bases8 : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  bools.flatMap fun s => bools.flatMap fun b => bools.flatMap fun c => bools.flatMap fun w =>
    bools.flatMap fun t => bools.flatMap fun i => bools.flatMap fun j => bools.map fun k =>
      (s, b, c, w, t, i, j, k)

/-- Every pair is positive, negative or one of the nine that these criteria leave undecided, and
only one of the three. -/
theorem uopen8_iff :
    bases8.all (fun (s, b, c, w, t, i, j, k) => combs8.all fun X =>
      (upos8 X s b c w t i j k || uneg8 X s b c w t i j k) == !uopen8 X s b c w t i j k &&
        !(upos8 X s b c w t i j k && uneg8 X s b c w t i j k)) = true := by
  set_option maxRecDepth 1000000 in
  decide

/-- Counts for these criteria (superseded for the negatives by `utable8''_counts` in `Ski.KJK`)
over the 1024 pairs of a basis and a combinator outside it: 500 positive, 515 negative,
9 open. -/
theorem utable8_counts :
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X).length = 1024 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && upos8 X s b c w t i j k).length = 500 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => !mk8 s b c w t i j k X && uneg8 X s b c w t i j k).length = 515 ∧
    (bases8.flatMap fun (s, b, c, w, t, i, j, k) =>
      combs8.filter fun X => uopen8 X s b c w t i j k).length = 9 := by
  set_option maxRecDepth 1000000 in
  decide

end KTable
