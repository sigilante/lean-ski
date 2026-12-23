import Ski.FireDecidable
open Term

/-!
# Unbounded-Depth `TreeAut` Observers on Block 36 (`Univwild.Fire`)

This module extends `Ski.FireDecidable` beyond depth-bounded (`InfNF.cut d`) and `S`-model
observers to **unbounded-depth, non-`S`-model** rational observers on `fold t = 36`:

1. **Right-Action Semigroup Collapse (`collapseAut`, `witnesses_needs_non_collapsing_eternal`,
   `no_package_of_eventual_outconst`, `no_package_of_resetting_right`)**:
   * For any `A : TreeAut α` and frozen right-argument list `L : List Term`, define the right
     action `actL A L : Fin A.N → Fin A.N` (`A.eval (apps g L) = actL A L (A.eval g)`) and say
     `OutConst A L` when `A.out ∘ actL A L` is constant on `Fin A.N`.
   * We construct a finite bottom-up automaton `collapseAut A : TreeAut Bool` (with
     `1 + 38 * A.N + A.N * A.N ^ A.N` states) that accepts `t` iff
     `PureS t ∧ ∃ f L, t = apps f L ∧ fold f = 36 ∧ OutConst A L`.
   * Feeding `orAut pureHnfAut (collapseAut A)` into `FireDecidable.Cert` proves:
     - **`witnesses_needs_non_collapsing_eternal`** (unconditional for EVERY `p : Package α`):
       any witnessing `Package` must admit an eternal `fold = 36` pure-`S` term `t` whose frozen
       right-argument list `L` NEVER satisfies `OutConst p.aut L` at any step `K`.
     - **`no_package_of_eventual_outconst`**: if every eternal `fold = 36` pure-`S` term
       eventually reaches `apps f L` with `fold f = 36` and `OutConst A L`, then `(A, a)` cannot
       witness pure-`S` universality.
     - **`no_package_of_resetting_right`** / **`no_package_of_bounded_collapse`**: every
       right-resetting or uniformly collapsing `TreeAut` (generalizing all depth-bounded and
       nilpotent right-semigroup observers) cannot witness pure-`S` universality.

2. **Unbounded-Depth Pure-Permutation Impossibility (`spine_len_parity_both`,
   `no_package_of_spine_mod2`)**:
   * We prove unconditionally by strong induction on `size t` that for **every** closed pure-`S`
     term `t` with `fold t = 36`, the head-run left-spine length `spineLen (orb n t)` hits **both**
     even and odd parities (`spine_len_parity_both`).
   * Consequently, **no `Univwild.Package` whose observer on `PureS` factors through
     `spineLen v % 2`** (including the 2-state pure-permutation automaton `spineMod2Aut`,
     `app x y = 1 - x`) can witness pure-`S` universality (`no_package_of_spine_mod2`).
-/

namespace FireUnbounded
open HnfS HnfSound Conv Ncfp Univwild Requote FireSemidec FireDecidable
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

/-! ## Section 1: Constructive Finite-Function Encoding & `allFin` -/

/-- Constructive universal quantifier over `Fin m`. -/
def allFin : ∀ (m : Nat), (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f ⟨m, Nat.lt_succ_self m⟩ && allFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_eq_true : ∀ (m : Nat) (f : Fin m → Bool),
    allFin m f = true ↔ ∀ i : Fin m, f i = true := by
  intro m
  induction m with
  | zero =>
    intro f
    constructor
    · intro _ i; exact absurd i.isLt (Nat.not_lt_zero _)
    · intro _; rfl
  | succ m ih =>
    intro f
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hm, hlt⟩ i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h1 | h2
      · exact hlt ⟨i.val, h1⟩
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h2
        rw [this]; exact hm
    · intro hall
      exact ⟨hall ⟨m, Nat.lt_succ_self m⟩, fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

/-- Encode `f : Fin m → Fin N` as a `Nat < N ^ m` in base `N`. -/
def encFn (N : Nat) : ∀ (m : Nat), (Fin m → Fin N) → Fin (N ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
    let tail := encFn N m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let head := f ⟨m, Nat.lt_succ_self m⟩
    ⟨head.val * (N ^ m) + tail.val, by
      have h1 := head.isLt
      have h2 := tail.isLt
      have h3 : head.val * N ^ m + tail.val < (head.val + 1) * N ^ m := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left h2 _
      have h4 : (head.val + 1) * N ^ m ≤ N * N ^ m :=
        Nat.mul_le_mul_right (N ^ m) h1
      rw [Nat.pow_succ, Nat.mul_comm (N ^ m) N]
      exact Nat.lt_of_lt_of_le h3 h4⟩

/-- Decode `c : Fin (N ^ m)` back to `Fin m → Fin N` (requiring `0 < N`). -/
def decFn (N : Nat) (hN : 0 < N) : ∀ (m : Nat), Fin (N ^ m) → (Fin m → Fin N)
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | m + 1, c, i =>
    if h : i.val = m then
      ⟨c.val / (N ^ m), by
        have hpos : 0 < N ^ m := Nat.pow_pos hN
        have hlt : c.val < N ^ m * N := by rw [← Nat.pow_succ]; exact c.isLt
        exact (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.mul_comm]; exact hlt)⟩
    else
      decFn N hN m ⟨c.val % (N ^ m), Nat.mod_lt _ (Nat.pow_pos hN)⟩
        ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h⟩

theorem decFn_encFn (N : Nat) (hN : 0 < N) :
    ∀ (m : Nat) (f : Fin m → Fin N) (i : Fin m), decFn N hN m (encFn N m f) i = f i := by
  intro m
  induction m with
  | zero => intro _ i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ m ih =>
    intro f i
    have hpos : 0 < N ^ m := Nat.pow_pos hN
    let tail := encFn N m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let head := f ⟨m, Nat.lt_succ_self m⟩
    dsimp only [decFn, encFn]
    split
    · rename_i hm
      apply Fin.ext
      show (head.val * N ^ m + tail.val) / N ^ m = (f i).val
      rw [Nat.mul_comm head.val (N ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt tail.isLt, Nat.add_zero]
      have ei : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
      rw [ei]
    · rename_i hne
      have hmod : (head.val * N ^ m + tail.val) % N ^ m = tail.val := by
        rw [Nat.mul_comm head.val (N ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt tail.isLt]
      have ec : (⟨(head.val * N ^ m + tail.val) % N ^ m, Nat.mod_lt _ hpos⟩ : Fin (N ^ m)) = tail :=
        Fin.ext hmod
      show decFn N hN m ⟨(head.val * N ^ m + tail.val) % N ^ m, Nat.mod_lt _ hpos⟩
          ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne⟩ = f i
      rw [ec]
      exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne⟩

/-! ## Section 2: Right-Action Semigroup & `collapseAut A` -/

/-- Right-action of an argument list `L` on states of `A`. -/
def actL {α : Type} (A : TreeAut α) (L : List Term) (q : Fin A.N) : Fin A.N :=
  L.foldl (fun acc w => A.app acc (A.eval w)) q

theorem actL_nil {α : Type} (A : TreeAut α) (q : Fin A.N) : actL A [] q = q := rfl

theorem actL_snoc {α : Type} (A : TreeAut α) (L : List Term) (x : Term) (q : Fin A.N) :
    actL A (L ++ [x]) q = A.app (actL A L q) (A.eval x) := by
  simp [actL, List.foldl_append]

theorem eval_apps {α : Type} (A : TreeAut α) (g : Term) :
    ∀ (L : List Term), A.eval (apps g L) = actL A L (A.eval g) := by
  intro L
  induction L generalizing g with
  | nil => rfl
  | cons w L ih =>
    show A.eval (apps (g ⬝ w) L) = actL A (w :: L) (A.eval g)
    rw [ih (g ⬝ w)]
    rfl

/-- `OutConst A L`: the right-action `actL A L` makes `A.out` constant on all states of `A`. -/
def OutConst {α : Type} (A : TreeAut α) (L : List Term) : Prop :=
  ∀ q₁ q₂ : Fin A.N, A.out (actL A L q₁) = A.out (actL A L q₂)

theorem outConst_comp {α : Type} (A : TreeAut α) (L₁ L₂ : List Term)
    (h : OutConst A L₂) : OutConst A (L₁ ++ L₂) := by
  intro q₁ q₂
  simp only [actL, List.foldl_append]
  exact h _ _

/-- Every `TreeAut` has `0 < A.N` (witnessed by `A.qS : Fin A.N`). -/
theorem aut_N_pos {α : Type} (A : TreeAut α) : 0 < A.N :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) A.qS.isLt

section CollapseAut
variable {α : Type} (A : TreeAut α)

/-- State space size of `collapseAut A`:
- `0`: non-`PureS` sink
- `1 + b * A.N + q` (`b < 38`, `q < A.N`): `PureS`, `fold = b`, `A.eval = q`
- `1 + 38 * A.N + q * A.N^A.N + c` (`q < A.N`, `c < A.N^A.N`):
  `PureS`, `fold = 36`, `A.eval = q`, and `∃ f L, t = apps f L ∧ fold f = 36 ∧ actL A L = decFn c`. -/
def colN : Nat := 1 + 38 * A.N + A.N * (A.N ^ A.N)

theorem colN_pos : 0 < colN A := by unfold colN; omega

def colSink : Fin (colN A) := ⟨0, colN_pos A⟩

def colBelow (b : Nat) (hb : b < 38) (q : Fin A.N) : Fin (colN A) :=
  ⟨1 + b * A.N + q.val, by
    unfold colN
    have h1 : b * A.N + q.val < (b + 1) * A.N := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left q.isLt _
    have h2 : (b + 1) * A.N ≤ 38 * A.N := Nat.mul_le_mul_right A.N hb
    omega⟩

def colBot (q : Fin A.N) (Φ : Fin A.N → Fin A.N) : Fin (colN A) :=
  let c := encFn A.N A.N Φ
  ⟨1 + 38 * A.N + q.val * (A.N ^ A.N) + c.val, by
    unfold colN
    have h1 : q.val * (A.N ^ A.N) + c.val < (q.val + 1) * (A.N ^ A.N) := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left c.isLt _
    have h2 : (q.val + 1) * (A.N ^ A.N) ≤ A.N * (A.N ^ A.N) :=
      Nat.mul_le_mul_right (A.N ^ A.N) q.isLt
    omega⟩

/-- Extract `(fold_val, eval_q)` from a non-sink state `s : Fin (colN A)`. -/
def colFold (s : Fin (colN A)) : Nat :=
  if s.val = 0 then 38
  else if s.val < 1 + 38 * A.N then (s.val - 1) / A.N
  else 36

def colEval (s : Fin (colN A)) : Fin A.N :=
  if h1 : s.val = 0 then A.qS
  else if h2 : s.val < 1 + 38 * A.N then
    ⟨(s.val - 1) % A.N, Nat.mod_lt _ (aut_N_pos A)⟩
  else
    let off := s.val - (1 + 38 * A.N)
    ⟨off / (A.N ^ A.N), by
      have hpos : 0 < A.N ^ A.N := Nat.pow_pos (aut_N_pos A)
      have hlt : off < A.N * (A.N ^ A.N) := by
        have := s.isLt; unfold colN at this; omega
      exact (Nat.div_lt_iff_lt_mul hpos).2 hlt⟩

def colPhi (s : Fin (colN A)) : Fin A.N → Fin A.N :=
  if s.val < 1 + 38 * A.N then id
  else
    let off := s.val - (1 + 38 * A.N)
    let c : Fin (A.N ^ A.N) := ⟨off % (A.N ^ A.N), Nat.mod_lt _ (Nat.pow_pos (aut_N_pos A))⟩
    decFn A.N (aut_N_pos A) A.N c

theorem colBelow_ne_zero (b : Nat) (hb : b < 38) (q : Fin A.N) : (colBelow A b hb q).val ≠ 0 := by
  dsimp only [colBelow]; omega

theorem colBelow_lt (b : Nat) (hb : b < 38) (q : Fin A.N) :
    (colBelow A b hb q).val < 1 + 38 * A.N := by
  dsimp only [colBelow]
  have h1 : b * A.N + q.val < (b + 1) * A.N := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left q.isLt _
  have h2 : (b + 1) * A.N ≤ 38 * A.N := Nat.mul_le_mul_right A.N hb
  omega

theorem colFold_below (b : Nat) (hb : b < 38) (q : Fin A.N) :
    colFold A (colBelow A b hb q) = b := by
  have h0 := colBelow_ne_zero A b hb q
  have h1 := colBelow_lt A b hb q
  unfold colFold
  rw [if_neg h0, if_pos h1]
  have e : (colBelow A b hb q).val - 1 = b * A.N + q.val := by dsimp only [colBelow]; omega
  rw [e, Nat.mul_comm b A.N, Nat.mul_add_div (aut_N_pos A), Nat.div_eq_of_lt q.isLt, Nat.add_zero]

theorem colEval_below (b : Nat) (hb : b < 38) (q : Fin A.N) :
    colEval A (colBelow A b hb q) = q := by
  have h0 := colBelow_ne_zero A b hb q
  have h1 := colBelow_lt A b hb q
  unfold colEval
  rw [dif_neg h0, dif_pos h1]
  apply Fin.ext
  have e : (colBelow A b hb q).val - 1 = b * A.N + q.val := by dsimp only [colBelow]; omega
  show ((colBelow A b hb q).val - 1) % A.N = q.val
  rw [e, Nat.mul_comm b A.N, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]

theorem colBot_ge (q : Fin A.N) (Φ : Fin A.N → Fin A.N) :
    1 + 38 * A.N ≤ (colBot A q Φ).val := by
  dsimp only [colBot]; omega

theorem colBot_ne_zero (q : Fin A.N) (Φ : Fin A.N → Fin A.N) : (colBot A q Φ).val ≠ 0 := by
  have := colBot_ge A q Φ; omega

theorem colBot_not_lt (q : Fin A.N) (Φ : Fin A.N → Fin A.N) :
    ¬ ((colBot A q Φ).val < 1 + 38 * A.N) := by
  have := colBot_ge A q Φ; omega

theorem colFold_bot (q : Fin A.N) (Φ : Fin A.N → Fin A.N) :
    colFold A (colBot A q Φ) = 36 := by
  unfold colFold
  rw [if_neg (colBot_ne_zero A q Φ), if_neg (colBot_not_lt A q Φ)]

theorem colEval_bot (q : Fin A.N) (Φ : Fin A.N → Fin A.N) :
    colEval A (colBot A q Φ) = q := by
  unfold colEval
  rw [dif_neg (colBot_ne_zero A q Φ), dif_neg (colBot_not_lt A q Φ)]
  apply Fin.ext
  have hpos : 0 < A.N ^ A.N := Nat.pow_pos (aut_N_pos A)
  let c := encFn A.N A.N Φ
  have e : (colBot A q Φ).val - (1 + 38 * A.N) = q.val * (A.N ^ A.N) + c.val := by
    dsimp only [colBot]; omega
  show ((colBot A q Φ).val - (1 + 38 * A.N)) / (A.N ^ A.N) = q.val
  rw [e, Nat.mul_comm q.val (A.N ^ A.N), Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]

theorem colPhi_bot (q : Fin A.N) (Φ : Fin A.N → Fin A.N) (x : Fin A.N) :
    colPhi A (colBot A q Φ) x = Φ x := by
  unfold colPhi
  rw [if_neg (colBot_not_lt A q Φ)]
  have hpos : 0 < A.N ^ A.N := Nat.pow_pos (aut_N_pos A)
  let c := encFn A.N A.N Φ
  have e : (colBot A q Φ).val - (1 + 38 * A.N) = q.val * (A.N ^ A.N) + c.val := by
    dsimp only [colBot]; omega
  have hmod : ((colBot A q Φ).val - (1 + 38 * A.N)) % (A.N ^ A.N) = c.val := by
    rw [e, Nat.mul_comm q.val (A.N ^ A.N), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have ec : (⟨((colBot A q Φ).val - (1 + 38 * A.N)) % (A.N ^ A.N), Nat.mod_lt _ hpos⟩ : Fin (A.N ^ A.N)) = c :=
    Fin.ext hmod
  show decFn A.N (aut_N_pos A) A.N ⟨((colBot A q Φ).val - (1 + 38 * A.N)) % (A.N ^ A.N), Nat.mod_lt _ hpos⟩ x = Φ x
  rw [ec]
  exact decFn_encFn A.N (aut_N_pos A) A.N Φ x

variable [DecidableEq α]

/-- Check constructively whether `A.out ∘ Φ` is constant on `Fin A.N`. -/
def isOutConstB (Φ : Fin A.N → Fin A.N) : Bool :=
  allFin A.N (fun q => decide (A.out (Φ q) = A.out (Φ A.qS)))

theorem isOutConstB_eq_true (Φ : Fin A.N → Fin A.N) :
    isOutConstB A Φ = true ↔ ∀ q₁ q₂ : Fin A.N, A.out (Φ q₁) = A.out (Φ q₂) := by
  unfold isOutConstB
  rw [allFin_eq_true]
  constructor
  · intro h q₁ q₂
    have h1 := of_decide_eq_true (h q₁)
    have h2 := of_decide_eq_true (h q₂)
    exact h1.trans h2.symm
  · intro h q
    exact decide_eq_true (h q A.qS)

/-- Finite bottom-up `TreeAut Bool` recognizing
`PureS t ∧ ∃ f L, t = apps f L ∧ fold f = 36 ∧ OutConst A L`. -/
def collapseAut : TreeAut Bool where
  N := colN A
  qS := colBelow A 0 (by decide) A.qS
  qK := colSink A
  qI := colSink A
  app := fun sf sx =>
    if sf.val = 0 ∨ sx.val = 0 then colSink A
    else
      let qf := colEval A sf
      let qx := colEval A sx
      let qfx := A.app qf qx
      if sf.val < 1 + 38 * A.N then
        let bf := colFold A sf
        let bx := colFold A sx
        if bf = 36 then
          colBot A qfx (fun q => A.app q qx)
        else
          let r := β bf bx
          if hr : r < 38 then colBelow A r hr qfx else colSink A
      else
        let Φ := colPhi A sf
        colBot A qfx (fun q => A.app (Φ q) qx)
  out := fun s =>
    if s.val = 0 then false
    else if s.val < 1 + 38 * A.N then
      if colFold A s = 36 then isOutConstB A id else false
    else
      isOutConstB A (colPhi A s)

/-- Exact state-invariant of `collapseAut A` on every `Term`. -/
theorem collapseAut_spec : ∀ t : Term,
    let s := (collapseAut A).eval t
    (s = colSink A ∧ ¬ PureS t) ∨
    (∃ (b : Nat) (hb : b < 38), s = colBelow A b hb (A.eval t) ∧ PureS t ∧ fold t = b) ∨
    (∃ (Φ : Fin A.N → Fin A.N), s = colBot A (A.eval t) Φ ∧ PureS t ∧ fold t = 36 ∧
      ∃ f L, t = apps f L ∧ fold f = 36 ∧ ∀ q, actL A L q = Φ q) := by
  intro t
  induction t with
  | S =>
    exact .inr (.inl ⟨0, by decide, rfl, .S, rfl⟩)
  | K =>
    exact .inl ⟨rfl, PureS.not_K⟩
  | I =>
    exact .inl ⟨rfl, PureS.not_I⟩
  | app f x ihf ihx =>
    have eval_step : (collapseAut A).eval (f ⬝ x) =
        (collapseAut A).app ((collapseAut A).eval f) ((collapseAut A).eval x) := rfl
    rcases ihx with ⟨ex, hnx⟩ | ⟨bx, hbx, ex, hpx, efx⟩ | ⟨Φx, ex, hpx, efx, _, _, _, _, _⟩
    · left
      refine ⟨?_, fun h => hnx h.app_inv.2⟩
      rw [eval_step, ex]
      dsimp only [collapseAut]
      exact if_pos (.inr rfl)
    · rcases ihf with ⟨ef, hnf⟩ | ⟨bf, hbf, ef, hpf, eff⟩ | ⟨Φf, ef, hpf, eff, g, L, eg, hg36, hact⟩
      · left
        refine ⟨?_, fun h => hnf h.app_inv.1⟩
        rw [eval_step, ef]
        dsimp only [collapseAut]
        exact if_pos (.inl rfl)
      · have hne : ¬ ((colBelow A bf hbf (A.eval f)).val = 0 ∨ (colBelow A bx hbx (A.eval x)).val = 0) := by
          rintro (h1 | h2)
          · exact colBelow_ne_zero A bf hbf (A.eval f) h1
          · exact colBelow_ne_zero A bx hbx (A.eval x) h2
        by_cases h36 : bf = 36
        · right; right
          rw [h36] at eff
          refine ⟨fun q => A.app q (A.eval x), ?_, .app hpf hpx, Full.fold_frame hpx eff, f, [x], rfl, eff, fun _ => rfl⟩
          rw [eval_step, ef, ex]
          dsimp only [collapseAut]
          rw [if_neg hne, if_pos (colBelow_lt A bf hbf (A.eval f)),
              colEval_below, colEval_below, colFold_below, if_pos h36]
          rfl
        · right; left
          have hr : β bf bx < 38 := β_lt hbf hbx
          refine ⟨β bf bx, hr, ?_, .app hpf hpx, by show β (fold f) (fold x) = β bf bx; rw [eff, efx]⟩
          rw [eval_step, ef, ex]
          dsimp only [collapseAut]
          rw [if_neg hne, if_pos (colBelow_lt A bf hbf (A.eval f)),
              colEval_below, colEval_below, colFold_below, colFold_below, if_neg h36, dif_pos hr]
          rfl
      · right; right
        have hne : ¬ ((colBot A (A.eval f) Φf).val = 0 ∨ (colBelow A bx hbx (A.eval x)).val = 0) := by
          rintro (h1 | h2)
          · exact colBot_ne_zero A (A.eval f) Φf h1
          · exact colBelow_ne_zero A bx hbx (A.eval x) h2
        refine ⟨fun q => A.app (Φf q) (A.eval x), ?_, .app hpf hpx, Full.fold_frame hpx eff,
          g, L ++ [x], by rw [apps_snoc, eg], hg36, fun q => by rw [actL_snoc, hact q]⟩
        rw [eval_step, ef, ex]
        dsimp only [collapseAut]
        rw [if_neg hne, if_neg (colBot_not_lt A (A.eval f) Φf),
            colEval_bot, colEval_below]
        congr 1
        funext q
        rw [colPhi_bot]
    · rcases ihf with ⟨ef, hnf⟩ | ⟨bf, hbf, ef, hpf, eff⟩ | ⟨Φf, ef, hpf, eff, g, L, eg, hg36, hact⟩
      · left
        refine ⟨?_, fun h => hnf h.app_inv.1⟩
        rw [eval_step, ef]
        dsimp only [collapseAut]
        exact if_pos (.inl rfl)
      · have hne : ¬ ((colBelow A bf hbf (A.eval f)).val = 0 ∨ (colBot A (A.eval x) Φx).val = 0) := by
          rintro (h1 | h2)
          · exact colBelow_ne_zero A bf hbf (A.eval f) h1
          · exact colBot_ne_zero A (A.eval x) Φx h2
        by_cases h36 : bf = 36
        · right; right
          rw [h36] at eff
          refine ⟨fun q => A.app q (A.eval x), ?_, .app hpf hpx, Full.fold_frame hpx eff, f, [x], rfl, eff, fun _ => rfl⟩
          rw [eval_step, ef, ex]
          dsimp only [collapseAut]
          rw [if_neg hne, if_pos (colBelow_lt A bf hbf (A.eval f)),
              colEval_below, colEval_bot, colFold_below, if_pos h36]
          rfl
        · right; left
          have hr : β bf 36 < 38 := β_lt hbf (by decide)
          refine ⟨β bf 36, hr, ?_, .app hpf hpx, by show β (fold f) (fold x) = β bf 36; rw [eff, efx]⟩
          rw [eval_step, ef, ex]
          dsimp only [collapseAut]
          rw [if_neg hne, if_pos (colBelow_lt A bf hbf (A.eval f)),
              colEval_below, colEval_bot, colFold_below, colFold_bot, if_neg h36, dif_pos hr]
          rfl
      · right; right
        have hne : ¬ ((colBot A (A.eval f) Φf).val = 0 ∨ (colBot A (A.eval x) Φx).val = 0) := by
          rintro (h1 | h2)
          · exact colBot_ne_zero A (A.eval f) Φf h1
          · exact colBot_ne_zero A (A.eval x) Φx h2
        refine ⟨fun q => A.app (Φf q) (A.eval x), ?_, .app hpf hpx, Full.fold_frame hpx eff,
          g, L ++ [x], by rw [apps_snoc, eg], hg36, fun q => by rw [actL_snoc, hact q]⟩
        rw [eval_step, ef, ex]
        dsimp only [collapseAut]
        rw [if_neg hne, if_neg (colBot_not_lt A (A.eval f) Φf),
            colEval_bot, colEval_bot]
        congr 1
        funext q
        rw [colPhi_bot]

theorem collapseAut_sound (t : Term) (h : (collapseAut A).obs t = true) :
    PureS t ∧ ∃ f L, t = apps f L ∧ fold f = 36 ∧ OutConst A L := by
  have h' : (collapseAut A).out ((collapseAut A).eval t) = true := h
  rcases collapseAut_spec A t with ⟨e, _⟩ | ⟨b, hb, e, hp, ef⟩ | ⟨Φ, e, hp, _, f, L, et, hf36, hact⟩
  · rw [e] at h'
    dsimp only [collapseAut] at h'
    rw [if_pos (show (colSink A).val = 0 from rfl)] at h'; cases h'
  · rw [e] at h'
    dsimp only [collapseAut] at h'
    rw [if_neg (colBelow_ne_zero A b hb (A.eval t)),
        if_pos (colBelow_lt A b hb (A.eval t)), colFold_below] at h'
    by_cases h36 : b = 36
    · rw [if_pos h36] at h'
      rw [h36] at ef
      exact ⟨hp, t, [], rfl, ef, (isOutConstB_eq_true A id).mp h'⟩
    · rw [if_neg h36] at h'; cases h'
  · rw [e] at h'
    dsimp only [collapseAut] at h'
    rw [if_neg (colBot_ne_zero A (A.eval t) Φ),
        if_neg (colBot_not_lt A (A.eval t) Φ)] at h'
    have hoc := (isOutConstB_eq_true A _).mp h'
    refine ⟨hp, f, L, et, hf36, fun q₁ q₂ => ?_⟩
    rw [hact q₁, hact q₂]
    have h1 := hoc q₁ q₂
    rw [colPhi_bot, colPhi_bot] at h1
    exact h1

/-- Exact `colPhi` tracking on `apps f L` when `fold f = 36`. -/
theorem collapseAut_complete_aux : ∀ (n : Nat) (L : List Term) {f : Term}, L.length ≤ n →
    PureS (apps f L) → fold f = 36 →
    (L = [] ∧ (collapseAut A).eval f = colBelow A 36 (by decide) (A.eval f)) ∨
    (∃ (Φ : Fin A.N → Fin A.N), (collapseAut A).eval (apps f L) = colBot A (A.eval (apps f L)) Φ ∧
      ∃ (Ψ : Fin A.N → Fin A.N), ∀ q, Φ q = actL A L (Ψ q)) := by
  intro n
  induction n with
  | zero =>
    intro L f hlen hp hf36
    cases L with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [apps] at hp ⊢
      rcases collapseAut_spec A f with ⟨_, hnf⟩ | ⟨b, hb, ef, _, efb⟩ | ⟨Φ, ef, _, _, _, _, _, _, _⟩
      · exact absurd hp hnf
      · left
        have eb : b = 36 := by omega
        subst eb
        exact ⟨trivial, ef⟩
      · right
        exact ⟨Φ, ef, Φ, fun _ => rfl⟩
  | succ n ih =>
    intro L f hlen hp hf36
    rcases snoc_cases L with rfl | ⟨L₀, x, rfl⟩
    · simp only [apps] at hp ⊢
      rcases collapseAut_spec A f with ⟨_, hnf⟩ | ⟨b, hb, ef, _, efb⟩ | ⟨Φ, ef, _, _, _, _, _, _, _⟩
      · exact absurd hp hnf
      · left
        have eb : b = 36 := by omega
        subst eb
        exact ⟨trivial, ef⟩
      · right
        exact ⟨Φ, ef, Φ, fun _ => rfl⟩
    · rw [apps_snoc] at hp ⊢
      have hpL₀ := hp.app_inv.1
      have hpx := hp.app_inv.2
      have hlen₀ : L₀.length ≤ n := by simp only [List.length_append, List.length_singleton] at hlen; omega
      have hxs : ((collapseAut A).eval x).val ≠ 0 ∧ colEval A ((collapseAut A).eval x) = A.eval x := by
        rcases collapseAut_spec A x with ⟨_, hnx⟩ | ⟨bx, hbx, ex, _, _⟩ | ⟨Φx, ex, _, _, _, _, _, _, _⟩
        · exact absurd hpx hnx
        · rw [ex]; exact ⟨colBelow_ne_zero A bx hbx (A.eval x), colEval_below A bx hbx (A.eval x)⟩
        · rw [ex]; exact ⟨colBot_ne_zero A (A.eval x) Φx, colEval_bot A (A.eval x) Φx⟩
      have eval_step : (collapseAut A).eval (apps f L₀ ⬝ x) =
          (collapseAut A).app ((collapseAut A).eval (apps f L₀)) ((collapseAut A).eval x) := rfl
      rcases ih L₀ hlen₀ hpL₀ hf36 with ⟨rfl, e36⟩ | ⟨Φ₀, eΦ₀, Ψ, hΨ⟩
      · right
        refine ⟨fun q => A.app q (A.eval x), ?_, id, fun _ => rfl⟩
        rw [eval_step, apps, e36]
        generalize (collapseAut A).eval x = sx at hxs ⊢
        have hne : ¬ ((colBelow A 36 (by decide) (A.eval f)).val = 0 ∨ sx.val = 0) := by
          rintro (h1 | h2)
          · exact colBelow_ne_zero A 36 (by decide) (A.eval f) h1
          · exact hxs.1 h2
        dsimp only [collapseAut]
        rw [if_neg hne, if_pos (colBelow_lt A 36 (by decide) (A.eval f)),
            colEval_below, hxs.2, colFold_below, if_pos rfl]
        rfl
      · right
        refine ⟨fun q => A.app (Φ₀ q) (A.eval x), ?_, Ψ, fun q => by dsimp only; rw [actL_snoc, hΨ q]⟩
        rw [eval_step, eΦ₀]
        generalize (collapseAut A).eval x = sx at hxs ⊢
        have hne : ¬ ((colBot A (A.eval (apps f L₀)) Φ₀).val = 0 ∨ sx.val = 0) := by
          rintro (h1 | h2)
          · exact colBot_ne_zero A (A.eval (apps f L₀)) Φ₀ h1
          · exact hxs.1 h2
        dsimp only [collapseAut]
        rw [if_neg hne, if_neg (colBot_not_lt A (A.eval (apps f L₀)) Φ₀),
            colEval_bot, hxs.2]
        congr 1
        funext q
        rw [colPhi_bot]

theorem collapseAut_complete (L : List Term) {f : Term}
    (hp : PureS (apps f L)) (hf36 : fold f = 36) (hoc : OutConst A L) :
    (collapseAut A).obs (apps f L) = true := by
  show (collapseAut A).out ((collapseAut A).eval (apps f L)) = true
  rcases collapseAut_complete_aux A L.length L (Nat.le_refl _) hp hf36 with ⟨rfl, e36⟩ | ⟨Φ, eΦ, Ψ, hΨ⟩
  · simp only [apps]
    rw [e36]
    dsimp only [collapseAut]
    rw [if_neg (colBelow_ne_zero A 36 (by decide) (A.eval f)),
        if_pos (colBelow_lt A 36 (by decide) (A.eval f)), colFold_below, if_pos rfl]
    exact (isOutConstB_eq_true A id).mpr hoc
  · rw [eΦ]
    dsimp only [collapseAut]
    rw [if_neg (colBot_ne_zero A (A.eval (apps f L)) Φ),
        if_neg (colBot_not_lt A (A.eval (apps f L)) Φ)]
    rw [isOutConstB_eq_true]
    intro q₁ q₂
    rw [colPhi_bot, colPhi_bot, hΨ q₁, hΨ q₂]
    exact hoc (Ψ q₁) (Ψ q₂)

/-- Combined stopping automaton: accepts `PureS` terms that are either HNFs or have a `fold = 36`
head under a frozen argument list `L` with `OutConst A L`. -/
def stopCollapseAut : TreeAut Bool := orAut pureHnfAut (collapseAut A) (colN_pos A)

theorem cert_stopCollapse_sound (a : α) :
    SoundCert A.obs a (Cert A a (stopCollapseAut A)) := by
  refine ⟨cert_semidec A a (stopCollapseAut A), ?_⟩
  rintro t ⟨K, hBK, hAK⟩ hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  rcases Nat.lt_or_ge K n with hgt | hle
  · have eorb : orb n t = orb (n - K) (orb K t) := by
      rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
    rw [stopCollapseAut, orAut_obs, Bool.or_eq_true] at hBK
    rcases hBK with hhnf | hcol
    · obtain ⟨_, hH⟩ := (pureHnfAut_iff _).mp hhnf
      rw [eorb, orb_const_of_hnf hH] at hn
      exact hAK K (Nat.le_refl K) hn
    · obtain ⟨hpK, f, L, eK, hf36, hoc⟩ := collapseAut_sound A _ hcol
      rw [eK] at hpK
      obtain ⟨g', eg', _, _, _⟩ :=
        steps_bot_apps L.length L (Nat.le_refl _) hpK hf36 (orb_to_steps hpK (n - K))
      have hobs : A.obs (orb n t) = A.obs (orb K t) := by
        show A.out (A.eval (orb n t)) = A.out (A.eval (orb K t))
        rw [eorb, eK, eg', eval_apps, eval_apps]
        exact hoc (A.eval g') (A.eval f)
      rw [hobs] at hn
      exact hAK K (Nat.le_refl K) hn
  · exact hAK n hle hn

end CollapseAut

/-- **Unconditional Semigroup-Barrier Theorem**:
Every witnessing `Univwild.Package` `p` must admit an eternal `fold = 36` closed pure-`S` term `t`
whose frozen right-argument list `L` NEVER satisfies `OutConst p.aut L` at any step `K`. -/
theorem witnesses_needs_non_collapsing_eternal {α : Type} [DecidableEq α] {p : Package α}
    (hw : p.Witnesses) :
    ∃ t, PureS t ∧ fold t = 36 ∧ Eternal p.ω p.a t ∧
      ∀ K f L, orb K t = apps f L → fold f = 36 → ¬ OutConst p.aut L := by
  have hsound : SoundCert p.ω p.a (Cert p.aut p.a (stopCollapseAut p.aut)) :=
    cert_stopCollapse_sound p.aut p.a
  obtain ⟨t, hp, het, hnc⟩ := uncertifiable hw hsound
  refine ⟨t, hp, ?_, het, ?_⟩
  · rcases Nat.decEq (fold t) 36 with hne | h36
    · exfalso
      obtain ⟨K, H, hK, hH, _, _⟩ := fire_bounded_of_hnf p.ω hp hne
      apply hnc
      refine ⟨K, ?_, fun n _ hfire => het ((fire_iff p.ω p.a t).mpr ⟨n, hfire⟩)⟩
      rw [stopCollapseAut, orAut_obs, Bool.or_eq_true]
      exact .inl ((pureHnfAut_iff _).mpr ⟨orb_pure hp K, (orb_of_hd hK).symm ▸ hH⟩)
    · exact h36
  · intro K f L eK hf36 hoc
    apply hnc
    refine ⟨K, ?_, fun n _ hfire => het ((fire_iff p.ω p.a t).mpr ⟨n, hfire⟩)⟩
    rw [stopCollapseAut, orAut_obs, Bool.or_eq_true]
    right
    have hpK := orb_pure hp K
    rw [eK] at hpK ⊢
    exact collapseAut_complete p.aut L hpK hf36 hoc

/-- **Semigroup / Image-Collapse Impossibility**:
If every eternal `fold = 36` pure-`S` term for `(A, a)` eventually reaches `apps f L` with
`fold f = 36` and `OutConst A L`, then no `Package` with `(A, a)` can witness universality. -/
theorem no_package_of_eventual_outconst {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hcol : ∀ t, PureS t → fold t = 36 → Eternal A.obs a t →
      ∃ K f L, orb K t = apps f L ∧ fold f = 36 ∧ OutConst A L) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  obtain ⟨t, ht, h36, het, hno⟩ := witnesses_needs_non_collapsing_eternal hw
  have het' : Eternal A.obs a t := by
    show ¬ Fire A.obs a t
    rw [← hA, ← ha]; exact het
  obtain ⟨K, f, L, eK, hf36, hoc⟩ := hcol t ht h36 het'
  have hoc' : OutConst p.aut L := by rw [hA]; exact hoc
  exact hno K f L eK hf36 hoc'

/-- **Bounded-Collapse / Nilpotent-Semigroup Impossibility**:
If every argument list `L` of length `≥ d` makes `A.out ∘ actL A L` constant (generalizing
depth-`d` observers, right-only observers, and nilpotent/synchronizing right-semigroups), then
no `Package` with `A` can witness pure-`S` universality. -/
theorem no_package_of_bounded_collapse {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (d : Nat) (hbd : ∀ L : List Term, d ≤ L.length → OutConst A L) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  refine no_package_of_eventual_outconst A a (fun t ht h36 _ => ?_)
  obtain ⟨K, f, L, hK, _, hf36, hlen, _⟩ := reach_bot_depth d ht h36
  exact ⟨K, f, L, orb_of_hd hK, hf36, hbd L (by omega)⟩

/-- **Right-Resetting Observer Impossibility**:
If every single right-application `q ↦ A.app q r` makes `A.out` constant (rank-1 right action),
then no `Package` with `A` can witness pure-`S` universality. -/
theorem no_package_of_resetting_right {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hreset : ∀ r q₁ q₂ : Fin A.N, A.out (A.app q₁ r) = A.out (A.app q₂ r)) :
    ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  refine no_package_of_bounded_collapse A a 1 (fun L hlen => ?_)
  rcases snoc_cases L with rfl | ⟨L₀, x, rfl⟩
  · simp at hlen
  · intro q₁ q₂
    rw [actL_snoc, actL_snoc]
    exact hreset (A.eval x) _ _

/-! ## Section 3: Unbounded-Depth Pure-Permutation Impossibility (`spineLen % 2`) -/

/-- Left-spine application depth of a term (`S ↦ 0`, `f ⬝ x ↦ spineLen f + 1`). -/
def spineLen : Term → Nat
  | .S => 0
  | .K => 0
  | .I => 0
  | .app f _ => spineLen f + 1

theorem spineLen_apps (f : Term) : ∀ L : List Term, spineLen (apps f L) = spineLen f + L.length
  | [] => by simp [apps]
  | x :: L => by
    show spineLen (apps (f ⬝ x) L) = spineLen f + (L.length + 1)
    rw [spineLen_apps (f ⬝ x) L]
    show (spineLen f + 1) + L.length = spineLen f + (L.length + 1)
    omega

/-- Term size (number of leaves). -/
def tsize : Term → Nat
  | .S => 1
  | .K => 1
  | .I => 1
  | .app f x => tsize f + tsize x

theorem tsize_pos : ∀ t : Term, 0 < tsize t
  | .S => Nat.zero_lt_one
  | .K => Nat.zero_lt_one
  | .I => Nat.zero_lt_one
  | .app f x => Nat.add_pos_left (tsize_pos f) (tsize x)

theorem tsize_apps_ge (f : Term) : ∀ L : List Term, tsize f ≤ tsize (apps f L)
  | [] => Nat.le_refl _
  | x :: L =>
    Nat.le_trans (Nat.le_add_right (tsize f) (tsize x)) (tsize_apps_ge (f ⬝ x) L)

/-- Every head `S`-step produces a term with `spineLen ≥ 2` (it can NEVER produce `S` or `S u`). -/
theorem spineLen_step_ge_two {u v : Term} (hu : PureS u) (s : Step u v) : 2 ≤ spineLen v := by
  induction s with
  | S x y z =>
    show 2 ≤ spineLen x + 1 + 1
    omega
  | K _ _ => exact absurd hu.app_inv.1.app_inv.1 PureS.not_K
  | I _ => exact absurd hu.app_inv.1 PureS.not_I
  | left z _ ih =>
    have h := ih hu.app_inv.1
    show 2 ≤ spineLen _ + 1
    omega

theorem spineLen_steps_pos_ge_two {u v : Term} (hu : PureS u) (h : Steps u v) (hne : u ≠ v) :
    2 ≤ spineLen v := by
  induction h with
  | refl => exact absurd rfl hne
  | @step a b c s rest ih =>
    cases rest with
    | refl => exact spineLen_step_ge_two hu s
    | @step _ d _ s' rest' =>
      have hb : PureS b := (wstep_pure s.weak hu).1
      have hd : PureS d := (wstep_pure s'.weak hb).1
      -- Re-prove by taking the last step of `Steps`
      have last_step : ∀ {p q : Term}, PureS p → Steps p q → 2 ≤ spineLen p → 2 ≤ spineLen q := by
        intro p q hp hs h2
        induction hs with
        | refl => exact h2
        | step s₁ _ ih₁ => exact ih₁ (wstep_pure s₁.weak hp).1 (spineLen_step_ge_two hp s₁)
      exact last_step hd rest' (spineLen_step_ge_two hb s')

/-- Decompose a non-HNF `PureS` term as `apps (S a b c) L`. -/
theorem decompose_non_hnf : ∀ {t : Term}, PureS t → ¬ IsHnf t →
    ∃ a b c L, t = apps (S ⬝ a ⬝ b ⬝ c) L ∧ PureS a ∧ PureS b ∧ PureS c := by
  intro t ht hnh
  induction t with
  | S => exact absurd (.inl rfl) hnh
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf _ =>
    have hf := ht.app_inv.1
    have hx := ht.app_inv.2
    cases f with
    | S => exact absurd (.inr (.inl ⟨x, rfl⟩)) hnh
    | K => exact absurd hf PureS.not_K
    | I => exact absurd hf PureS.not_I
    | app f₁ y =>
      cases f₁ with
      | S => exact absurd (.inr (.inr ⟨y, x, rfl⟩)) hnh
      | K => exact absurd hf.app_inv.1 PureS.not_K
      | I => exact absurd hf.app_inv.1 PureS.not_I
      | app f₂ z =>
        cases f₂ with
        | S => exact ⟨z, y, x, [], rfl, hf.app_inv.1.app_inv.2, hf.app_inv.2, hx⟩
        | K => exact absurd hf.app_inv.1.app_inv.1 PureS.not_K
        | I => exact absurd hf.app_inv.1.app_inv.1 PureS.not_I
        | app f₃ w =>
          have hnhf : ¬ IsHnf (f₃ ⬝ w ⬝ z ⬝ y) := by
            rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
            · cases e
            · cases e
            · injection e with e1 _; injection e1 with e2 _; cases e2
          obtain ⟨a, b, c, L, ef, ha, hb, hc⟩ := ihf hf hnhf
          exact ⟨a, b, c, L ++ [x], by rw [apps_snoc, ef], ha, hb, hc⟩

/-- Strip leading `S`'s from `a`: any `PureS a` is `S^k v` where `v` is not `S w`, with `tsize v ≤ tsize a`. -/
def iterS : Nat → Term → Term
  | 0, v => v
  | k + 1, v => S ⬝ iterS k v

theorem strip_leading_S : ∀ (a : Term), PureS a →
    ∃ k v, a = iterS k v ∧ PureS v ∧ (∀ w, v ≠ S ⬝ w) ∧ tsize v ≤ tsize a := by
  intro a ha
  induction a with
  | S => exact ⟨0, S, rfl, .S, (fun _ h => by cases h), Nat.le_refl _⟩
  | K => exact absurd ha PureS.not_K
  | I => exact absurd ha PureS.not_I
  | app f x _ ihx =>
    cases f with
    | S =>
      obtain ⟨k, v, ex, hv, hnv, hsz⟩ := ihx ha.app_inv.2
      refine ⟨k + 1, v, by rw [ex]; rfl, hv, hnv, ?_⟩
      show tsize v ≤ 1 + tsize x; omega
    | K => exact absurd ha.app_inv.1 PureS.not_K
    | I => exact absurd ha.app_inv.1 PureS.not_I
    | app _ _ =>
      exact ⟨0, _ ⬝ x, rfl, ha, (fun _ h => by cases h), Nat.le_refl _⟩

/-- `k` head steps peel `iterS k v` from the first argument of `S (iterS k v) b c · L`,
producing `apps (S v B C) L`. -/
theorem strip_S_steps : ∀ (k : Nat) (v b c : Term) (L : List Term),
    ∃ B C, Steps (apps (S ⬝ iterS k v ⬝ b ⬝ c) L) (apps (S ⬝ v ⬝ B ⬝ C) L) := by
  intro k
  induction k with
  | zero => intro v b c L; exact ⟨b, c, .refl _⟩
  | succ k ih =>
    intro v b c L
    have s1 : Steps (apps (S ⬝ (S ⬝ iterS k v) ⬝ b ⬝ c) L)
                    (apps (S ⬝ iterS k v ⬝ c ⬝ (b ⬝ c)) L) :=
      steps_apps L (.step (.S (S ⬝ iterS k v) b c) (.refl _))
    obtain ⟨B, C, hrest⟩ := ih v c (b ⬝ c) L
    exact ⟨B, C, s1.trans hrest⟩

/-- **Left-Spine Parity Theorem**:
For EVERY closed pure-`S` term `t` with `fold t = 36`, `spineLen (orb n t)` hits BOTH even and
odd parities along its head orbit! -/
theorem spine_len_parity_both : ∀ (N : Nat) {t : Term}, tsize t ≤ N → PureS t → fold t = 36 →
    (∃ n, spineLen (orb n t) % 2 = 0) ∧ (∃ n, spineLen (orb n t) % 2 = 1) := by
  intro N
  induction N with
  | zero =>
    intro t hsz _ _
    have := tsize_pos t; exfalso; omega
  | succ N ih =>
    intro t hsz ht h36
    have hnh : ¬ IsHnf t := fun hh => fold_hnf ht hh h36
    obtain ⟨a, b, c, L, et, ha, hb, hc⟩ := decompose_non_hnf ht hnh
    obtain ⟨k, v, ea, hv, hnv, hszv⟩ := strip_leading_S a ha
    have hv_lt : tsize v ≤ N := by
      have h1 : tsize (S ⬝ a ⬝ b ⬝ c) ≤ tsize t := by rw [et]; exact tsize_apps_ge _ L
      have h2 : tsize a < tsize (S ⬝ a ⬝ b ⬝ c) := by
        show tsize a < ((1 + tsize a) + tsize b) + tsize c
        have := tsize_pos b; have := tsize_pos c; omega
      omega
    obtain ⟨B, C, hstrip⟩ := strip_S_steps k v b c L
    rw [← ea, ← et] at hstrip
    have hstep1 : Steps t (apps (v ⬝ C ⬝ (B ⬝ C)) L) :=
      hstrip.trans (steps_apps L (.step (.S v B C) (.refl _)))
    obtain ⟨m0, hm0⟩ := steps_to_hd ht hstrip
    obtain ⟨m1, hm1⟩ := steps_to_hd ht hstep1
    have esp0 : spineLen (orb m0 t) = 3 + L.length := by
      rw [orb_of_hd hm0, spineLen_apps]; rfl
    -- Case split on whether `v` is HNF (`S`, `S x y`) or non-HNF (`spineLen v ≥ 3`)
    rcases v with _ | _ | _ | ⟨vf, vx⟩
    · -- v = S: spineLen (orb m1 t) = 2 + L.length (opposite parity to 3 + L.length!)
      have esp1 : spineLen (orb m1 t) = 2 + L.length := by
        rw [orb_of_hd hm1, spineLen_apps]; rfl
      rcases Nat.mod_two_eq_zero_or_one L.length with hL | hL
      · exact ⟨⟨m1, by omega⟩, ⟨m0, by omega⟩⟩
      · exact ⟨⟨m0, by omega⟩, ⟨m1, by omega⟩⟩
    · exact absurd hv PureS.not_K
    · exact absurd hv PureS.not_I
    · cases vf with
      | S => exact absurd rfl (hnv vx)
      | K => exact absurd hv.app_inv.1 PureS.not_K
      | I => exact absurd hv.app_inv.1 PureS.not_I
      | app vf₁ vy =>
        cases vf₁ with
        | S =>
          -- v = S vy vx: spineLen (orb m1 t) = 4 + L.length (opposite parity to 3 + L.length!)
          have esp1 : spineLen (orb m1 t) = 4 + L.length := by
            rw [orb_of_hd hm1, spineLen_apps]; rfl
          rcases Nat.mod_two_eq_zero_or_one L.length with hL | hL
          · exact ⟨⟨m1, by omega⟩, ⟨m0, by omega⟩⟩
          · exact ⟨⟨m0, by omega⟩, ⟨m1, by omega⟩⟩
        | K => exact absurd hv.app_inv.1.app_inv.1 PureS.not_K
        | I => exact absurd hv.app_inv.1.app_inv.1 PureS.not_I
        | app vf₂ vz =>
          -- v = vf₂ ⬝ vz ⬝ vy ⬝ vx is NOT an HNF!
          have hnhv : ¬ IsHnf (vf₂ ⬝ vz ⬝ vy ⬝ vx) := by
            rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
            · cases e
            · cases e
            · injection e with e1 _; injection e1 with e2 _; cases e2
          rcases Nat.decEq (fold (vf₂ ⬝ vz ⬝ vy ⬝ vx)) 36 with hvne | hv36
          · -- fold v ≠ 36: v head-reduces in ≥ 1 steps to an HNF H, which MUST have spineLen H = 2!
            obtain ⟨H, hsH, hT⟩ := Conv.reach_frame hv
            have hH : IsHnf H := by
              rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
              · exact hH
              · have h1 := InfNF.steps_fold hv hsH
                have h2 := Full.fold_frame (InfNF.steps_pure hv hsH).app_inv.2 hf₁36
                exact absurd (h1.symm.trans h2) hvne
            have hneH : vf₂ ⬝ vz ⬝ vy ⬝ vx ≠ H := fun e => hnhv (e ▸ hH)
            have hge2 : 2 ≤ spineLen H := spineLen_steps_pos_ge_two hv hsH hneH
            have hspH : spineLen H = 2 := by
              rcases hH with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
              · simp [spineLen] at hge2
              · simp [spineLen] at hge2
              · rfl
            have hsAll : Steps t (apps H (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) hsH)
            obtain ⟨m2, hm2⟩ := steps_to_hd ht hsAll
            have esp2 : spineLen (orb m2 t) = 4 + L.length := by
              rw [orb_of_hd hm2, spineLen_apps, hspH]
              simp only [List.length_cons]; omega
            rcases Nat.mod_two_eq_zero_or_one L.length with hL | hL
            · exact ⟨⟨m2, by omega⟩, ⟨m0, by omega⟩⟩
            · exact ⟨⟨m0, by omega⟩, ⟨m2, by omega⟩⟩
          · -- fold v = 36: apply strong IH to v (since tsize v ≤ N)!
            obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := ih hv_lt hv hv36
            have hs0 : Steps t (apps (orb j0 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j0))
            have hs1 : Steps t (apps (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) (C :: (B ⬝ C) :: L)) :=
              hstep1.trans (steps_apps (C :: (B ⬝ C) :: L) (orb_to_steps hv j1))
            obtain ⟨n0, hn0⟩ := steps_to_hd ht hs0
            obtain ⟨n1, hn1⟩ := steps_to_hd ht hs1
            have esp0' : spineLen (orb n0 t) = spineLen (orb j0 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn0, spineLen_apps]; simp only [List.length_cons]
            have esp1' : spineLen (orb n1 t) = spineLen (orb j1 (vf₂ ⬝ vz ⬝ vy ⬝ vx)) + (L.length + 2) := by
              rw [orb_of_hd hn1, spineLen_apps]; simp only [List.length_cons]
            rcases Nat.mod_two_eq_zero_or_one L.length with hL | hL
            · exact ⟨⟨n0, by omega⟩, ⟨n1, by omega⟩⟩
            · exact ⟨⟨n1, by omega⟩, ⟨n0, by omega⟩⟩

/-- The 2-state unbounded-depth pure-permutation `TreeAut Bool` computing `spineLen t % 2 == 1`. -/
def spineMod2Aut : TreeAut Bool where
  N := 2
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x _ => if x.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  out := fun x => decide (x.val = 1)

theorem spineMod2Aut_eval : ∀ t : Term, PureS t → (spineMod2Aut.eval t).val = spineLen t % 2 := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f _ ihf _ =>
    have h := ihf ht.app_inv.1
    change (if (spineMod2Aut.eval f).val = 0 then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val =
      (spineLen f + 1) % 2
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one (spineLen f) with h0 | h1
    · rw [if_pos h0]; show 1 = (spineLen f + 1) % 2; omega
    · rw [if_neg (by omega)]; show 0 = (spineLen f + 1) % 2; omega

theorem spineMod2Aut_obs (t : Term) (ht : PureS t) :
    spineMod2Aut.obs t = decide (spineLen t % 2 = 1) := by
  change decide ((spineMod2Aut.eval t).val = 1) = decide (spineLen t % 2 = 1)
  rw [spineMod2Aut_eval t ht]

/-- **Unbounded-Depth Pure-Permutation Impossibility (`spineLen % 2`)**:
No `Univwild.Package` whose observer on `PureS` factors through `spineLen v % 2` (including
`spineMod2Aut` for either target bit `true` or `false`) can witness pure-`S` universality. -/
theorem no_package_of_spine_mod2 {α : Type} [DecidableEq α] (g : Nat → α) :
    ¬ ∃ p : Package α, (∀ v, PureS v → p.ω v = g (spineLen v % 2)) ∧ p.Witnesses := by
  rintro ⟨p, hω, hw⟩
  obtain ⟨t, ht, h36, het⟩ := witnesses_needs_bot_eternal hw
  obtain ⟨⟨n0, hn0⟩, ⟨n1, hn1⟩⟩ := spine_len_parity_both (tsize t) (Nat.le_refl _) ht h36
  have hne0 : g 0 ≠ p.a := by
    intro h0
    apply het
    rw [fire_iff]
    refine ⟨n0, ?_⟩
    rw [hω (orb n0 t) (orb_pure ht n0), hn0, h0]
  have hne1 : g 1 ≠ p.a := by
    intro h1
    apply het
    rw [fire_iff]
    refine ⟨n1, ?_⟩
    rw [hω (orb n1 t) (orb_pure ht n1), hn1, h1]
  -- Now p.ω v ≠ p.a for EVERY PureS v, contradicting p.Witnesses (non-emptiness of Fire)!
  -- Even simpler: `Cert p.aut p.a pureSAut` is a complete SoundCert because `Fire p.ω p.a` is empty on PureS!
  have hno_fire : ∀ v, PureS v → p.ω v ≠ p.a := by
    intro v hv
    rw [hω v hv]
    rcases Nat.mod_two_eq_zero_or_one (spineLen v) with h0 | h1
    · rw [h0]; exact hne0
    · rw [h1]; exact hne1
  have hsound : SoundCert p.ω p.a (Cert p.aut p.a pureSAut) := by
    refine ⟨cert_semidec p.aut p.a pureSAut, ?_⟩
    rintro u ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    have hpK : PureS (orb K u) := (pureSAut_iff _).mp hBK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n u = orb (n - K) (orb K u) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [eorb] at hn
      exact hno_fire _ (orb_pure hpK (n - K)) hn
    · exact hAK n hle hn
  have hcomp : ∀ u, PureS u → Eternal p.ω p.a u → Cert p.aut p.a pureSAut u := by
    intro u hu _
    refine ⟨0, (pureSAut_iff u).mpr hu, fun n hn => ?_⟩
    rw [Nat.le_zero.mp hn]
    exact hno_fire u hu
  exact not_universal_of_certifiable p.ω p.a hsound hcomp ⟨p, rfl, rfl, hw⟩

/-- Concrete corollary: the 2-state pure-permutation automaton `spineMod2Aut` cannot witness
pure-`S` universality for either target bit `a : Bool`. -/
theorem no_package_of_spineMod2Aut (a : Bool) :
    ¬ ∃ p : Package Bool, p.aut = spineMod2Aut ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, _, hw⟩
  apply no_package_of_spine_mod2 (fun r => decide (r = 1))
  refine ⟨p, fun v hv => ?_, hw⟩
  show p.aut.obs v = decide (spineLen v % 2 = 1)
  rw [hA]
  exact spineMod2Aut_obs v hv

end FireUnbounded
