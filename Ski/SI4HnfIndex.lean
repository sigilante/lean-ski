import Ski.SI3Decidability

/-!
# SI4 — `{S, I}` HNF Myhill–Nerode Lower Bound (`≥ 43 > 38`) & `{S, B, W, I}` Binary Church-Function Additive Bound (`m + n - 1 ≤ k`)

This module extends `Ski.WeakBases` (#212), `Ski.CubeInterior` (#213), and `Ski.SI3Decidability`
(#214) on the two flagship SI-series frontiers:

## Part 1 — `{S, I}` (`PureSI`) HNF Algebra Lower-Bound Framework & Kernel-Certified `≥ 43` Bound
Pure `S` has a 38-state finite applicative HNF-deciding algebra (`HnfS.fold`, 35 Dance states).
We formalize:
- `HnfAlg N`: any `N`-state applicative homomorphism `Term → Fin N` deciding `HasWhnf` on closed
  `{S, I}` (`PureSI`).
- `SICtx`: 1-hole `{S, I}` contexts with constructive congruence (`HnfAlg.val_plug_congr`) and
  constructive pigeonhole lower bound (`HnfAlg.card_ge_of_pairwise_sep`, zero `Classical.choice`).
- `certWhnfB`: a sound, kernel-verifiable `{S, I}` HNF certifier combining pure-`S` `HnfS.fold`,
  bounded head reduction to `Whnf`, and `SI3Decidability.SIState 2` (`DivSI`) head-divergence.
- **`si_hnf_index_ge_43`**: Every applicative HNF-deciding algebra for closed `{S, I}` has at
  least **43** states (kernel-certified via 43 `PureSI` terms and 16 `PureSICtx` contexts).
- **`no_38_state_hnf_algebra_SI`**: No 38-state (pure-`S`-sized) applicative algebra can decide
  closed `{S, I}` HNF existence.
- **`dupSI`**: The `k`-fold `{S, I}` duplicator `dupSI k B ⬝ x →* appsL (B ⬝ x) (replicate k (I ⬝ x))`.

## Part 2 — `{S, B, W, I}` Binary Church-Function Additive Lower Bound (`m + n - 1 ≤ k`)
Using two abstract iterator atoms (`cmAtom := cJ`, `cnAtom := cT`, both unused in `basisSBWI`) and
the additive weight `weight2 m n t := (m - 1) * cmCount t + (n - 1) * cn2Count t + varCount 0 t`:
- **`sbwi_binary_church_lower_bound`**: For every closed `{S, B, W, I}` term `F` and all
  `m ≥ 2, n ≥ 2`, if `F ⋄ c_m ⋄ c_n ⋄ f ⋄ x →* f^k x`, then **`m + n - 1 ≤ k`**.
- Immediate corollaries (all impossible in `{S, B, W, I}`, even with `W` and Turing's `Θ`):
  - **`no_max_in_SBWI`** (even `max(m, n)` is impossible: `max 2 2 = 2 < 2 + 2 - 1 = 3`!),
  - **`no_min_in_SBWI`**, **`no_sub_in_SBWI`**, **`no_proj1_in_SBWI`**, **`no_proj2_in_SBWI`**,
    and **`no_bounded_binary_test_in_SBWI`** (ruling out `le`, `lt`, `eq`, and all bounded binary
    comparisons on Church numerals).
-/

namespace SI4HnfIndex
open Term HnfS WeakBases CubeInterior SI3Decidability

/-! ## Part 1: `{S, I}` HNF Algebra Lower-Bound Framework (`≥ 43 > 38`) -/

section Part1SIHnfIndex

/-- Weak head normal form existence (`HasWhnf t`). -/
def HasWhnf (t : Term) : Prop := ∃ w, Eval t w

/-- An `N`-state applicative HNF-deciding algebra for closed `{S, I}` (`PureSI`). -/
structure HnfAlg (N : Nat) where
  mul : Fin N → Fin N → Fin N
  val : Term → Fin N
  val_app : ∀ a b, val (a ⬝ b) = mul (val a) (val b)
  acc : Fin N → Bool
  decides : ∀ t, PureSI t → (HasWhnf t ↔ acc (val t) = true)

/-- 1-hole applicative contexts for `{S, I}`. -/
inductive SICtx where
  | hole : SICtx
  | appL : SICtx → Term → SICtx
  | appR : Term → SICtx → SICtx
  deriving DecidableEq, Repr

/-- Plug a term into a 1-hole context. -/
def SICtx.plug : SICtx → Term → Term
  | .hole, t => t
  | .appL c r, t => c.plug t ⬝ r
  | .appR l c, t => l ⬝ c.plug t

/-- Context built purely from `S` and `I`. -/
def PureSICtx : SICtx → Prop
  | .hole => True
  | .appL c r => PureSICtx c ∧ PureSI r
  | .appR l c => PureSI l ∧ PureSICtx c

theorem pureSI_plug {c : SICtx} {t : Term} (hc : PureSICtx c) (ht : PureSI t) :
    PureSI (c.plug t) := by
  induction c with
  | hole => exact ht
  | appL c r ih => exact ⟨ih hc.1, hc.2⟩
  | appR l c ih => exact ⟨hc.1, ih hc.2⟩

theorem HnfAlg.val_plug_congr {N : Nat} (A : HnfAlg N) (c : SICtx) {u v : Term}
    (h : A.val u = A.val v) : A.val (c.plug u) = A.val (c.plug v) := by
  induction c with
  | hole => exact h
  | appL c r ih => simp only [SICtx.plug, A.val_app, ih]
  | appR l c ih => simp only [SICtx.plug, A.val_app, ih]

theorem HnfAlg.not_eq_of_sep {N : Nat} (A : HnfAlg N) {u v : Term} {c : SICtx}
    (hu : PureSI u) (hv : PureSI v) (hc : PureSICtx c)
    (hsep : (HasWhnf (c.plug u) ∧ ¬ HasWhnf (c.plug v)) ∨
            (¬ HasWhnf (c.plug u) ∧ HasWhnf (c.plug v))) :
    A.val u ≠ A.val v := by
  intro heq
  have hplug := A.val_plug_congr c heq
  have hiff : HasWhnf (c.plug u) ↔ HasWhnf (c.plug v) := by
    rw [A.decides _ (pureSI_plug hc hu), A.decides _ (pureSI_plug hc hv), hplug]
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

/-- Constructive pigeonhole on `List Nat` bounded by `N`: a duplicate-free list of numbers `< N`
has length `≤ N`. -/
theorem nodup_lt_length_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N := by
  intro N
  induction N with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact False.elim (Nat.not_lt_zero x (hlt x (by simp)))
  | succ N ih =>
    intro xs hnd hlt
    let ys := xs.filter (fun x => decide (x < N))
    have hys_nd : ys.Nodup := hnd.filter _
    have hys_lt : ∀ x ∈ ys, x < N := by
      intro x hx
      have hmem := List.mem_filter.mp hx
      exact of_decide_eq_true hmem.2
    have hys_le : ys.length ≤ N := ih ys hys_nd hys_lt
    -- At most one element of `xs` equals `N` (since `xs.Nodup` and all elements `< N + 1`).
    have hsplit : ∀ (ls : List Nat), ls.Nodup → (∀ x ∈ ls, x < N + 1) →
        ls.length ≤ (ls.filter (fun x => decide (x < N))).length + 1 := by
      intro ls
      induction ls with
      | nil => intro _ _; simp
      | cons a tl iht =>
        intro hnd' hlt'
        have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd').2
        have ha_notin : a ∉ tl := (List.nodup_cons.mp hnd').1
        have hlt_tl : ∀ x ∈ tl, x < N + 1 := fun x hx => hlt' x (List.mem_cons_of_mem a hx)
        have ha_lt : a < N + 1 := hlt' a (List.mem_cons_self ..)
        cases Nat.lt_or_ge a N with
        | inl haN =>
          have hda : decide (a < N) = true := decide_eq_true haN
          have hfc : (a :: tl).filter (fun x => decide (x < N)) =
              a :: tl.filter (fun x => decide (x < N)) := by
            simp [hda]
          rw [hfc, List.length_cons, List.length_cons]
          have := iht hnd_tl hlt_tl
          omega
        | inr haGe =>
          have haEq : a = N := by omega
          have hda : decide (a < N) = false := decide_eq_false (by omega)
          have hall_lt : ∀ x ∈ tl, decide (x < N) = true := by
            intro x hx
            have hxlt := hlt_tl x hx
            have hxne : x ≠ N := by intro h; exact ha_notin (haEq ▸ h ▸ hx)
            exact decide_eq_true (by omega)
          have hfilt_eq : tl.filter (fun x => decide (x < N)) = tl :=
            List.filter_eq_self.mpr hall_lt
          have hfc : (a :: tl).filter (fun x => decide (x < N)) = tl := by
            simp [hda, hfilt_eq]
          rw [hfc, List.length_cons]
          omega
    have h1 := hsplit xs hnd hlt
    show xs.length ≤ N + 1
    have hys_def : ys.length = (xs.filter (fun x => decide (x < N))).length := rfl
    omega

theorem nodup_map_of_pairwise_ne {α β : Type} (f : α → β) :
    ∀ (L : List α),
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → f L[i] ≠ f L[j]) →
      (L.map f).Nodup
  | [], _ => .nil
  | a :: tl, hne => by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_pairwise_ne f tl (fun i j hi hj hlt => ?_)⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
      have hj1 : j + 1 < (a :: tl).length := by simp; omega
      have h0 : f (a :: tl)[0] ≠ f (a :: tl)[j + 1] :=
        hne 0 (j + 1) (by simp) hj1 (by omega)
      exact h0 hfb.symm
    · exact hne (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)

/-- Constructive `HnfAlg` lower bound from a pairwise HNF-separated list of `PureSI` terms. -/
theorem HnfAlg.card_ge_of_pairwise_sep {N : Nat} (A : HnfAlg N) (L : List Term)
    (hPure : ∀ t ∈ L, PureSI t)
    (hSep : ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j →
      ∃ c : SICtx, PureSICtx c ∧
        ((HasWhnf (c.plug L[i]) ∧ ¬ HasWhnf (c.plug L[j])) ∨
         (¬ HasWhnf (c.plug L[i]) ∧ HasWhnf (c.plug L[j])))) :
    L.length ≤ N := by
  let xs : List Nat := L.map (fun t => (A.val t).val)
  have hlen : xs.length = L.length := List.length_map ..
  have hlt : ∀ x ∈ xs, x < N := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact (A.val t).isLt
  have hnd : xs.Nodup := by
    apply nodup_map_of_pairwise_ne (fun t => (A.val t).val) L
    intro i j hi hj hltij heq
    rcases hSep i j hi hj hltij with ⟨c, hc, hcs⟩
    exact A.not_eq_of_sep (hPure _ (List.getElem_mem hi))
      (hPure _ (List.getElem_mem hj)) hc hcs (Fin.ext heq)
  have := nodup_lt_length_le N xs hnd hlt
  omega

/-! ### Sound Kernel-Verifiable `{S, I}` HNF Certifier (`certWhnfB`) -/

/-- Decidable check for pure-`S` terms (`S` and `app` only). -/
def isPureSB : Term → Bool
  | .S => true
  | .K => false
  | .I => false
  | .app a b => isPureSB a && isPureSB b

theorem pureS_of_isPureSB : ∀ {t : Term}, isPureSB t = true → PureS t
  | .S, _ => .S
  | .K, h => by simp [isPureSB] at h
  | .I, h => by simp [isPureSB] at h
  | .app a b, h => by
    simp only [isPureSB, Bool.and_eq_true] at h
    exact .app (pureS_of_isPureSB h.1) (pureS_of_isPureSB h.2)

/-- Decidable check for `PureSI` terms (`S`, `I`, and `app` only). -/
def isPureSIB : Term → Bool
  | .S => true
  | .K => false
  | .I => true
  | .app a b => isPureSIB a && isPureSIB b

theorem pureSI_of_isPureSIB : ∀ {t : Term}, isPureSIB t = true → PureSI t
  | .S, _ => trivial
  | .K, h => by simp [isPureSIB] at h
  | .I, _ => trivial
  | .app a b, h => by
    simp only [isPureSIB, Bool.and_eq_true] at h
    exact ⟨pureSI_of_isPureSIB h.1, pureSI_of_isPureSIB h.2⟩

/-- Decidable check for `PureSICtx`. -/
def isPureSICtxB : SICtx → Bool
  | .hole => true
  | .appL c r => isPureSICtxB c && isPureSIB r
  | .appR l c => isPureSIB l && isPureSICtxB c

theorem pureSICtx_of_isPureSICtxB : ∀ {c : SICtx}, isPureSICtxB c = true → PureSICtx c
  | .hole, _ => trivial
  | .appL c r, h => by
    simp only [isPureSICtxB, Bool.and_eq_true] at h
    exact ⟨pureSICtx_of_isPureSICtxB h.1, pureSI_of_isPureSIB h.2⟩
  | .appR l c, h => by
    simp only [isPureSICtxB, Bool.and_eq_true] at h
    exact ⟨pureSI_of_isPureSIB h.1, pureSICtx_of_isPureSICtxB h.2⟩

/-- Boolean check: some left-spine prefix of `t` is pure `S` with `fold = 36`. -/
def hasPureSBotHeadB : Term → Bool
  | .app a b => (isPureSB (a ⬝ b) && decide (HnfS.fold (a ⬝ b) = 36)) || hasPureSBotHeadB a
  | t => isPureSB t && decide (HnfS.fold t = 36)

theorem pureS_fold36_no_whnf {t : Term} (hp : PureS t) (hf : HnfS.fold t = 36) :
    ¬ HasWhnf t :=
  no_eval_of_wsteps_bot (.refl t) hp hf

theorem no_whnf_app_left_aux :
    ∀ {u w : Term}, Steps u w → Whnf w → ∀ a b, u = a ⬝ b → HasWhnf a := by
  intro u w hst hw
  induction hst with
  | refl t =>
    intro a b heq
    subst heq
    cases hw with
    | S1 => exact ⟨S, .refl S, .S⟩
    | S2 => exact ⟨_, .refl _, .S1 _⟩
    | K1 => exact ⟨K, .refl K, .K⟩
  | step s _ ih =>
    intro a b heq
    subst heq
    cases s with
    | I _ => exact ⟨I, .refl I, .I⟩
    | K => exact ⟨_, .refl _, .K1 _⟩
    | S x y _ => exact ⟨S ⬝ x ⬝ y, .refl (S ⬝ x ⬝ y), .S2 x y⟩
    | @left a' a'' _ s' =>
      rcases ih hw a'' b rfl with ⟨wa, hsta, hwa⟩
      exact ⟨wa, .step s' hsta, hwa⟩

theorem no_whnf_app_left {a b : Term} (ha : ¬ HasWhnf a) : ¬ HasWhnf (a ⬝ b) := by
  rintro ⟨w, hst, hw⟩
  exact ha (no_whnf_app_left_aux hst hw a b rfl)

theorem hasPureSBotHeadB_sound : ∀ {t : Term}, hasPureSBotHeadB t = true → ¬ HasWhnf t
  | .S, h => by simp [hasPureSBotHeadB, isPureSB, HnfS.fold] at h
  | .K, h => by simp [hasPureSBotHeadB, isPureSB] at h
  | .I, h => by simp [hasPureSBotHeadB, isPureSB] at h
  | .app a b, h => by
    simp only [hasPureSBotHeadB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, hf⟩ | ha
    · exact pureS_fold36_no_whnf (pureS_of_isPureSB hp) hf
    · exact no_whnf_app_left (hasPureSBotHeadB_sound ha)

/-- One-step deterministic head reduction for `{S, I}` (`none` iff `Whnf` on `PureSI`). -/
def headStepSI? : Term → Option Term
  | .app .I x => some x
  | .app (.app (.app .S x) y) z => some ((x ⬝ z) ⬝ (y ⬝ z))
  | .app f x =>
    match headStepSI? f with
    | some f' => some (f' ⬝ x)
    | none => none
  | _ => none

theorem headStepSI?_sound : ∀ {t u : Term}, headStepSI? t = some u → Step t u
  | .S, _, h => by simp [headStepSI?] at h
  | .K, _, h => by simp [headStepSI?] at h
  | .I, _, h => by simp [headStepSI?] at h
  | .app .I x, u, h => by
    simp only [headStepSI?, Option.some.injEq] at h
    subst h; exact .I x
  | .app .S x, u, h => by simp [headStepSI?] at h
  | .app .K x, u, h => by simp [headStepSI?] at h
  | .app (.app .S x) y, u, h => by simp [headStepSI?] at h
  | .app (.app .K x) y, u, h => by simp [headStepSI?] at h
  | .app (.app .I x) y, u, h => by
    simp only [headStepSI?, Option.some.injEq] at h
    subst h; exact .left y (.I x)
  | .app (.app (.app .S x) y) z, u, h => by
    simp only [headStepSI?, Option.some.injEq] at h
    subst h; exact .S x y z
  | .app (.app (.app .K x) y) z, u, h => by simp [headStepSI?] at h
  | .app (.app (.app .I x) y) z, u, h => by
    simp only [headStepSI?, Option.some.injEq] at h
    subst h; exact .left z (.left y (.I x))
  | .app (.app (.app (.app a b) c) d) e, u, h => by
    simp only [headStepSI?] at h
    cases hf : headStepSI? (((a ⬝ b) ⬝ c) ⬝ d) with
    | none => simp [hf] at h
    | some f' =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact .left e (headStepSI?_sound hf)

/-- Boolean `Whnf` check for `PureSI` terms. -/
def isWhnfSIB : Term → Bool
  | .S => true
  | .I => true
  | .app .S _ => true
  | .app (.app .S _) _ => true
  | _ => false

theorem whnf_of_isWhnfSIB : ∀ {t : Term}, isWhnfSIB t = true → Whnf t
  | .S, _ => .S
  | .I, _ => .I
  | .app .S _, _ => .S1 _
  | .app (.app .S _) _, _ => .S2 _ _
  | .K, h => by simp [isWhnfSIB] at h
  | .app .K _, h => by simp [isWhnfSIB] at h
  | .app .I _, h => by simp [isWhnfSIB] at h
  | .app (.app .K _) _, h => by simp [isWhnfSIB] at h
  | .app (.app .I _) _, h => by simp [isWhnfSIB] at h
  | .app (.app (.app _ _) _) _, h => by simp [isWhnfSIB] at h

/-- Bounded check that `t` head-reduces to `S ⬝ I` (`OneSI t`). -/
def isOneSIB : Nat → Term → Bool
  | _, .app .S .I => true
  | 0, _ => false
  | k + 1, t =>
    match headStepSI? t with
    | some t' => isOneSIB k t'
    | none => false

theorem isOneSIB_sound : ∀ (k : Nat) {t : Term}, isOneSIB k t = true → OneSI t
  | _, .app .S .I, _ => .refl (S ⬝ I)
  | 0, .S, h => by simp [isOneSIB] at h
  | 0, .K, h => by simp [isOneSIB] at h
  | 0, .I, h => by simp [isOneSIB] at h
  | 0, .app .S .S, h => by simp [isOneSIB] at h
  | 0, .app .S .K, h => by simp [isOneSIB] at h
  | 0, .app .S (.app _ _), h => by simp [isOneSIB] at h
  | 0, .app .K _, h => by simp [isOneSIB] at h
  | 0, .app .I _, h => by simp [isOneSIB] at h
  | 0, .app (.app _ _) _, h => by simp [isOneSIB] at h
  | k + 1, .S, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .K, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .I, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .app .S .S, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .app .S .K, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .app .S (.app a b), h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .app .K x, h => by simp [isOneSIB, headStepSI?] at h
  | k + 1, .app .I x, h => by
    simp only [isOneSIB, headStepSI?] at h
    exact .step (.I x) (isOneSIB_sound k h)
  | k + 1, .app (.app a b) c, h => by
    simp only [isOneSIB] at h
    cases hs : headStepSI? ((a ⬝ b) ⬝ c) with
    | none => simp [hs] at h
    | some t' =>
      simp only [hs] at h
      exact .step (headStepSI?_sound hs) (isOneSIB_sound k h)

/-- Leaf count of a `Term`. -/
def leafCnt : Term → Nat
  | .app a b => leafCnt a + leafCnt b
  | _ => 1

/-- Bottom-up boolean recognizer for `SIState` (`0 = OneSI`, `1 = TwoSI`, `2 = DivSI`). -/
def siStateB (t : Term) : Option (Fin 3) :=
  if leafCnt t ≤ 6 && isOneSIB 2 t then some 0
  else match t with
  | .app a b =>
    match siStateB a, siStateB b with
    | some 0, some _ => some 1
    | some 1, some 1 => some 2
    | some 1, some 2 => some 2
    | some 2, some _ => some 2
    | _, _ => none
  | _ => none

theorem siStateB_sound : ∀ {t : Term} {k : Fin 3}, siStateB t = some k → SIState k t := by
  intro t
  induction t with
  | S | K | I =>
    intro k h
    unfold siStateB at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      exact .one (isOneSIB_sound 2 hc.2)
    · cases h
  | app a b iha ihb =>
    intro k h
    unfold siStateB at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      exact .one (isOneSIB_sound 2 hc.2)
    · dsimp only at h
      cases ha : siStateB a with
      | none => simp [ha] at h
      | some ka =>
        cases hb : siStateB b with
        | none => simp [ha, hb] at h
        | some kb =>
          simp only [ha, hb] at h
          match ka, kb with
          | ⟨0, _⟩, ⟨0, _⟩ => cases h; exact .two (by cases iha ha; assumption) (ihb hb)
          | ⟨0, _⟩, ⟨1, _⟩ => cases h; exact .two (by cases iha ha; assumption) (ihb hb)
          | ⟨0, _⟩, ⟨2, _⟩ => cases h; exact .two (by cases iha ha; assumption) (ihb hb)
          | ⟨1, _⟩, ⟨0, _⟩ => simp at h
          | ⟨1, _⟩, ⟨1, _⟩ => cases h; exact .divBase1 (iha ha) (ihb hb)
          | ⟨1, _⟩, ⟨2, _⟩ => cases h; exact .divBase2 (iha ha) (ihb hb)
          | ⟨2, _⟩, ⟨0, _⟩ => cases h; exact .divApp (iha ha) (ihb hb)
          | ⟨2, _⟩, ⟨1, _⟩ => cases h; exact .divApp (iha ha) (ihb hb)
          | ⟨2, _⟩, ⟨2, _⟩ => cases h; exact .divApp (iha ha) (ihb hb)

/-- Boolean check: some left-spine prefix of `t` satisfies `SIState 2` (`DivSI`). -/
def hasSI2HeadB : Term → Bool
  | .app a b => (siStateB (a ⬝ b) == some 2) || hasSI2HeadB a
  | t => siStateB t == some 2

theorem hasSI2HeadB_sound : ∀ {t : Term}, hasSI2HeadB t = true → ¬ HasWhnf t
  | .S, h => by
    simp only [hasSI2HeadB, beq_iff_eq] at h
    exact divSI_no_whnf S (siStateB_sound h) []
  | .K, h => by
    simp only [hasSI2HeadB, beq_iff_eq] at h
    exact divSI_no_whnf K (siStateB_sound h) []
  | .I, h => by
    simp only [hasSI2HeadB, beq_iff_eq] at h
    exact divSI_no_whnf I (siStateB_sound h) []
  | .app a b, h => by
    simp only [hasSI2HeadB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h2 | ha
    · exact divSI_no_whnf (a ⬝ b) (siStateB_sound h2) []
    · exact no_whnf_app_left (hasSI2HeadB_sound ha)

/-- Sound kernel-verifiable `{S, I}` HNF certifier:
- `some true` ⇒ `HasWhnf t`,
- `some false` ⇒ `¬ HasWhnf t`,
- `none` ⇒ inconclusive. -/
def certWhnfLoop (maxLeaves : Nat) : Nat → Term → Option Bool
  | 0, cur =>
    if isWhnfSIB cur then some true
    else if hasPureSBotHeadB cur || hasSI2HeadB cur then some false
    else none
  | fuel + 1, cur =>
    if isWhnfSIB cur then some true
    else if maxLeaves < leafCnt cur then
      if hasPureSBotHeadB cur || hasSI2HeadB cur then some false else none
    else match headStepSI? cur with
      | some nxt => certWhnfLoop maxLeaves fuel nxt
      | none => none

def certWhnfB (fuel maxLeaves : Nat) (t : Term) : Option Bool :=
  if isPureSB t then some (!decide (HnfS.fold t = 36))
  else certWhnfLoop maxLeaves fuel t

theorem certWhnfLoop_sound_true (maxLeaves : Nat) :
    ∀ (fuel : Nat) {t : Term}, certWhnfLoop maxLeaves fuel t = some true → HasWhnf t
  | 0, t, h => by
    simp only [certWhnfLoop] at h
    split at h
    · rename_i hw; exact ⟨t, .refl t, whnf_of_isWhnfSIB hw⟩
    · split at h <;> simp at h
  | fuel + 1, t, h => by
    simp only [certWhnfLoop] at h
    split at h
    · rename_i hw; exact ⟨t, .refl t, whnf_of_isWhnfSIB hw⟩
    · split at h
      · split at h <;> simp at h
      · cases hs : headStepSI? t with
        | none => simp [hs] at h
        | some nxt =>
          simp only [hs] at h
          rcases certWhnfLoop_sound_true maxLeaves fuel h with ⟨w, hst, hw⟩
          exact ⟨w, .step (headStepSI?_sound hs) hst, hw⟩

theorem certWhnfLoop_sound_false (maxLeaves : Nat) :
    ∀ (fuel : Nat) {t : Term}, certWhnfLoop maxLeaves fuel t = some false → ¬ HasWhnf t
  | 0, t, h => by
    simp only [certWhnfLoop] at h
    split at h
    · simp at h
    · split at h
      · rename_i hdiv
        simp only [Bool.or_eq_true] at hdiv
        rcases hdiv with hp | hsi
        · exact hasPureSBotHeadB_sound hp
        · exact hasSI2HeadB_sound hsi
      · simp at h
  | fuel + 1, t, h => by
    simp only [certWhnfLoop] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · rename_i hdiv
          simp only [Bool.or_eq_true] at hdiv
          rcases hdiv with hp | hsi
          · exact hasPureSBotHeadB_sound hp
          · exact hasSI2HeadB_sound hsi
        · simp at h
      · cases hs : headStepSI? t with
        | none => simp [hs] at h
        | some nxt =>
          simp only [hs] at h
          have hno := certWhnfLoop_sound_false maxLeaves fuel h
          rintro ⟨w, hst, hw⟩
          exact hno ⟨w, steps_of_step_eval (headStepSI?_sound hs) hst hw, hw⟩

theorem whnf_of_isHnf : ∀ {t : Term}, IsHnf t → Whnf t
  | .S, _ => .S
  | .app .S _, _ => .S1 _
  | .app (.app .S _) _, _ => .S2 _ _

theorem wstep_of_step_si : ∀ {a b : Term}, Step a b → WStep a b
  | _, _, .S x y z => .S x y z
  | _, _, .K x y => .K x y
  | _, _, .I x => .I x
  | _, _, .left r s => .left r (wstep_of_step_si s)

theorem wsteps_of_steps_si : ∀ {a b : Term}, Steps a b → WSteps a b
  | _, _, .refl t => .refl t
  | _, _, .step s hs => .step (wstep_of_step_si s) (wsteps_of_steps_si hs)

theorem beta_bot_left_si (b : Nat) : HnfS.β 36 b = 36 := by
  cases Nat.lt_or_ge b 38 with
  | inl hlt =>
    have hall : ∀ k < 38, HnfS.β 36 k = 36 := by decide
    exact hall b hlt
  | inr hge =>
    simp only [HnfS.β]
    have hlen : (HnfS.blockTable.getD 36 []).length = 38 := by decide
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem certWhnfB_sound_true (fuel maxLeaves : Nat) {t : Term}
    (h : certWhnfB fuel maxLeaves t = some true) : HasWhnf t := by
  unfold certWhnfB at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hps := pureS_of_isPureSB hp
    rcases Conv.reach_frame hps with ⟨T, hst, hT | ⟨f, w, rfl, hfb⟩⟩
    · exact ⟨T, hst, whnf_of_isHnf hT⟩
    · exfalso
      have hbot_fw : fold (f ⬝ w) = 36 := by
        show HnfS.β (fold f) (fold w) = 36
        rw [hfb]
        exact beta_bot_left_si (fold w)
      have hbot_t : fold t = 36 :=
        (HnfS.fold_wsteps (wsteps_of_steps_si hst) hps).2.symm.trans hbot_fw
      exact h hbot_t
  · exact certWhnfLoop_sound_true maxLeaves fuel h

theorem certWhnfB_sound_false (fuel maxLeaves : Nat) {t : Term}
    (h : certWhnfB fuel maxLeaves t = some false) : ¬ HasWhnf t := by
  unfold certWhnfB at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at h
    exact pureS_fold36_no_whnf (pureS_of_isPureSB hp) h
  · exact certWhnfLoop_sound_false maxLeaves fuel h

/-! ### Kernel-Certified 43-Class `{S, I}` HNF Clique (`≥ 43 > 38`) -/

/-- 43 closed `{S, I}` terms pairwise HNF-separated by `siCtxs16`
(all 35 pure-`S` Dance states + 8 genuinely new `{S, I}` classes). -/
def siClique43 : List Term := [
  S,
  (S ⬝ S),
  (S ⬝ (S ⬝ S)),
  (S ⬝ (S ⬝ (S ⬝ S))),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))),
  ((S ⬝ S) ⬝ S),
  (S ⬝ ((S ⬝ S) ⬝ S)),
  (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))),
  (S ⬝ (S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))))),
  ((S ⬝ S) ⬝ (S ⬝ S)),
  (S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))),
  ((S ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ (S ⬝ S)) ⬝ S),
  (S ⬝ ((S ⬝ (S ⬝ S)) ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)),
  ((S ⬝ (S ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S),
  (S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))),
  (S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))),
  (((S ⬝ S) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)),
  (((S ⬝ S) ⬝ S) ⬝ (S ⬝ ((S ⬝ S) ⬝ S))),
  ((S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) ⬝ S),
  ((S ⬝ (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S)))) ⬝ S),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S),
  (S ⬝ ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S)),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ ((S ⬝ S) ⬝ S)),
  ((S ⬝ ((S ⬝ S) ⬝ (S ⬝ S))) ⬝ S),
  ((S ⬝ ((S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)) ⬝ S),
  ((S ⬝ (((S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) ⬝ S),
  (((S ⬝ ((S ⬝ S) ⬝ S)) ⬝ S) ⬝ ((S ⬝ S) ⬝ S)),
  (S ⬝ (S ⬝ I)),
  ((S ⬝ I) ⬝ (S ⬝ S)),
  (S ⬝ (S ⬝ ((S ⬝ I) ⬝ S))),
  (S ⬝ ((S ⬝ I) ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ (S ⬝ (S ⬝ S))),
  ((S ⬝ I) ⬝ ((S ⬝ I) ⬝ S)),
  ((S ⬝ (S ⬝ I)) ⬝ (S ⬝ S)),
  ((S ⬝ ((S ⬝ I) ⬝ S)) ⬝ S)
]

/-- 16 separating `{S, I}` contexts witnessing all `43 * 42 / 2 = 903` pairwise separations. -/
def siCtxs16 : List SICtx := [
  (.appL (.appL (.appL .hole S) S) S),
  (.appL (.appL .hole (S ⬝ ((S ⬝ S) ⬝ S))) S),
  (.appL (.appL .hole S) ((S ⬝ S) ⬝ S)),
  (.appL .hole ((S ⬝ S) ⬝ S)),
  (.appL (.appL (.appL .hole (S ⬝ S)) S) S),
  (.appL (.appL .hole S) S),
  (.appL (.appL (.appL .hole S) S) ((S ⬝ S) ⬝ S)),
  (.appL (.appL (.appL (.appL .hole S) (S ⬝ S)) S) S),
  (.appL .hole (S ⬝ (S ⬝ S))),
  (.appL (.appL .hole S) (S ⬝ S)),
  (.appL (.appL (.appL (.appL .hole S) S) S) S),
  .hole,
  (.appL .hole S),
  (.appL (.appR (S ⬝ (S ⬝ ((S ⬝ S) ⬝ S))) .hole) S),
  (.appL (.appL .hole (S ⬝ S)) S),
  (.appL .hole (S ⬝ S))
]

def sigsSepB : List (Option Bool) → List (Option Bool) → Bool
  | [], _ => false
  | _, [] => false
  | some true :: _, some false :: _ => true
  | some false :: _, some true :: _ => true
  | _ :: xs, _ :: ys => sigsSepB xs ys

theorem exists_ctx_sep_of_sigsSepB (fuel maxLeaves : Nat) (u v : Term) :
    ∀ (ctxs : List SICtx),
      sigsSepB (ctxs.map (fun c => certWhnfB fuel maxLeaves (c.plug u)))
               (ctxs.map (fun c => certWhnfB fuel maxLeaves (c.plug v))) = true →
      ∃ c ∈ ctxs,
        (HasWhnf (c.plug u) ∧ ¬ HasWhnf (c.plug v)) ∨
        (¬ HasWhnf (c.plug u) ∧ HasWhnf (c.plug v))
  | [], h => by simp [sigsSepB] at h
  | c :: cs, h => by
    simp only [List.map_cons] at h
    cases hu : certWhnfB fuel maxLeaves (c.plug u) with
    | none =>
      simp only [hu, sigsSepB] at h
      rcases exists_ctx_sep_of_sigsSepB fuel maxLeaves u v cs h with ⟨c', hc', hsep⟩
      exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
    | some bu =>
      cases hv : certWhnfB fuel maxLeaves (c.plug v) with
      | none =>
        simp only [hu, hv, sigsSepB] at h
        rcases exists_ctx_sep_of_sigsSepB fuel maxLeaves u v cs h with ⟨c', hc', hsep⟩
        exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
      | some bv =>
        cases bu <;> cases bv
        · simp only [hu, hv, sigsSepB] at h
          rcases exists_ctx_sep_of_sigsSepB fuel maxLeaves u v cs h with ⟨c', hc', hsep⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩
        · exact ⟨c, List.mem_cons_self .., .inr ⟨certWhnfB_sound_false fuel maxLeaves hu,
            certWhnfB_sound_true fuel maxLeaves hv⟩⟩
        · exact ⟨c, List.mem_cons_self .., .inl ⟨certWhnfB_sound_true fuel maxLeaves hu,
            certWhnfB_sound_false fuel maxLeaves hv⟩⟩
        · simp only [hu, hv, sigsSepB] at h
          rcases exists_ctx_sep_of_sigsSepB fuel maxLeaves u v cs h with ⟨c', hc', hsep⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hsep⟩

def allPairsSepB : List (List (Option Bool)) → Bool
  | [] => true
  | s :: rest => rest.all (fun s' => sigsSepB s s') && allPairsSepB rest

theorem allPairsSepB_getElem :
    ∀ (ss : List (List (Option Bool))),
      allPairsSepB ss = true →
      ∀ i j (hi : i < ss.length) (hj : j < ss.length), i < j →
        sigsSepB ss[i] ss[j] = true
  | [], _, i, _, hi, _, _ => by simp at hi
  | s :: rest, h, i, j, hi, hj, hlt => by
    simp only [allPairsSepB, Bool.and_eq_true, List.all_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact h.1 rest[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact allPairsSepB_getElem rest h.2 i' j' (by simp at hi; omega)
          (by simp at hj; omega) (by omega)

def siClique43CertB : Bool :=
  siClique43.all isPureSIB &&
  siCtxs16.all isPureSICtxB &&
  allPairsSepB (siClique43.map (fun t => siCtxs16.map (fun c => certWhnfB 16 60 (c.plug t))))

theorem siClique43CertB_eq : siClique43CertB = true := by decide +kernel

/-- **Kernel-Certified `{S, I}` HNF Index Lower Bound (`≥ 43 > 38`)**:
Every applicative HNF-deciding algebra for closed `{S, I}` has at least **43** states. -/
theorem si_hnf_index_ge_43 (N : Nat) (A : HnfAlg N) : 43 ≤ N := by
  have hcert := siClique43CertB_eq
  simp only [siClique43CertB, Bool.and_eq_true, List.all_eq_true] at hcert
  have hPure : ∀ t ∈ siClique43, PureSI t := fun t ht => pureSI_of_isPureSIB (hcert.1.1 t ht)
  have hPureCtx : ∀ c ∈ siCtxs16, PureSICtx c := fun c hc => pureSICtx_of_isPureSICtxB (hcert.1.2 c hc)
  have hSep : ∀ i j (hi : i < siClique43.length) (hj : j < siClique43.length), i < j →
      ∃ c : SICtx, PureSICtx c ∧
        ((HasWhnf (c.plug siClique43[i]) ∧ ¬ HasWhnf (c.plug siClique43[j])) ∨
         (¬ HasWhnf (c.plug siClique43[i]) ∧ HasWhnf (c.plug siClique43[j]))) := by
    intro i j hi hj hlt
    let ss := siClique43.map (fun t => siCtxs16.map (fun c => certWhnfB 16 60 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hi
    have hj' : j < ss.length := by simpa [ss] using hj
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss hcert.2 i j hi' hj' hlt
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB 16 60 siClique43[i] siClique43[j] siCtxs16 hpair with
      ⟨c, hc, hcs⟩
    exact ⟨c, hPureCtx c hc, hcs⟩
  have hle := A.card_ge_of_pairwise_sep siClique43 hPure hSep
  have hlen : siClique43.length = 43 := rfl
  omega

/-- **No 38-State (Pure-`S`-Sized) Applicative Algebra Decides `{S, I}` HNF**:
Adding `I` strictly breaks pure `S`'s 38-state `HnfS.fold` bound. -/
theorem no_38_state_hnf_algebra_SI (A : HnfAlg 38) : False := by
  have := si_hnf_index_ge_43 38 A
  omega

/-! ### The `k`-Fold `{S, I}` Duplicator `dupSI` -/

/-- `k`-fold `{S, I}` duplicator: `dupSI k B ⬝ x →* B ⬝ x ⬝ (I ⬝ x)^k`. -/
def dupSI : Nat → Term → Term
  | 0, B => B
  | k + 1, B => S ⬝ dupSI k B ⬝ I

theorem dupSI_pureSI : ∀ (k : Nat) {B : Term}, PureSI B → PureSI (dupSI k B)
  | 0, _, hB => hB
  | k + 1, _, hB => ⟨⟨trivial, dupSI_pureSI k hB⟩, trivial⟩

theorem appsL_append_si : ∀ (t : Term) (L₁ L₂ : List Term),
    appsL t (L₁ ++ L₂) = appsL (appsL t L₁) L₂
  | _, [], _ => rfl
  | t, a :: L₁, L₂ => appsL_append_si (t ⬝ a) L₁ L₂

theorem dupSI_steps : ∀ (k : Nat) (B x : Term),
    Steps (dupSI k B ⬝ x) (appsL (B ⬝ x) (List.replicate k (I ⬝ x)))
  | 0, B, x => .refl (B ⬝ x)
  | k + 1, B, x => by
    have h1 : Step (S ⬝ dupSI k B ⬝ I ⬝ x) ((dupSI k B ⬝ x) ⬝ (I ⬝ x)) :=
      .S (dupSI k B) I x
    have h2 : Steps ((dupSI k B ⬝ x) ⬝ (I ⬝ x))
        (appsL (B ⬝ x) (List.replicate k (I ⬝ x)) ⬝ (I ⬝ x)) :=
      Steps.left (I ⬝ x) (dupSI_steps k B x)
    have hrep : appsL (B ⬝ x) (List.replicate (k + 1) (I ⬝ x)) =
        appsL (B ⬝ x) (List.replicate k (I ⬝ x)) ⬝ (I ⬝ x) := by
      rw [List.replicate_succ', appsL_append_si]
      rfl
    rw [hrep]
    exact .step h1 h2

end Part1SIHnfIndex

/-! ## Part 2: `{S, B, W, I}` Binary Church-Function Additive Lower Bound (`m + n - 1 ≤ k`) -/

section Part2SBWIBinary

/-- Two abstract iterator atoms unused in `basisSBWI`: `cmAtom := cJ`, `cn2Atom := cT`. -/
abbrev cmAtom : BTerm := cJ
abbrev cn2Atom : BTerm := cT

def cmCount : BTerm → Nat
  | .comb .J => 1
  | .comb _ => 0
  | .var _ => 0
  | .app f a => cmCount f + cmCount a

def cn2Count : BTerm → Nat
  | .comb .T => 1
  | .comb _ => 0
  | .var _ => 0
  | .app f a => cn2Count f + cn2Count a

theorem cmCount_of_sbwi : ∀ {t : BTerm}, InBasis basisSBWI t → cmCount t = 0
  | .comb .S, _ => rfl
  | .comb .B, _ => rfl
  | .comb .W, _ => rfl
  | .comb .I, _ => rfl
  | .comb .C, h => by cases h
  | .comb .T, h => by cases h
  | .comb .J, h => by cases h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [cmCount, cmCount_of_sbwi hf, cmCount_of_sbwi ha]

theorem cn2Count_of_sbwi : ∀ {t : BTerm}, InBasis basisSBWI t → cn2Count t = 0
  | .comb .S, _ => rfl
  | .comb .B, _ => rfl
  | .comb .W, _ => rfl
  | .comb .I, _ => rfl
  | .comb .C, h => by cases h
  | .comb .T, h => by cases h
  | .comb .J, h => by cases h
  | .var _, h => h.elim
  | .app _ _, ⟨hf, ha⟩ => by simp [cn2Count, cn2Count_of_sbwi hf, cn2Count_of_sbwi ha]

theorem cmCount_iterApp_vars (k : Nat) : cmCount (iterApp k vx vy) = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [iterApp, cmCount, ih]

theorem cn2Count_iterApp_vars (k : Nat) : cn2Count (iterApp k vx vy) = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [iterApp, cn2Count, ih]

theorem cmCount_iterApp_general (k : Nat) (g y : BTerm) :
    cmCount (iterApp k g y) = k * cmCount g + cmCount y := by
  induction k with
  | zero => simp [iterApp]
  | succ m ih =>
    simp only [iterApp, cmCount, ih]
    rw [Nat.succ_mul]
    omega

theorem cn2Count_iterApp_general (k : Nat) (g y : BTerm) :
    cn2Count (iterApp k g y) = k * cn2Count g + cn2Count y := by
  induction k with
  | zero => simp [iterApp]
  | succ m ih =>
    simp only [iterApp, cn2Count, ih]
    rw [Nat.succ_mul]
    omega

/-- One-step full reduction for `{S, B, W, I}` together with two abstract Church iterators
`cmAtom` (`m`-fold) and `cn2Atom` (`n`-fold). -/
inductive Cn2Step (m n : Nat) : BTerm → BTerm → Prop
  | S (x y z : BTerm) : Cn2Step m n (cS ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | B (x y z : BTerm) : Cn2Step m n (cB ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | W (x y : BTerm)   : Cn2Step m n (cW ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | I (x : BTerm)     : Cn2Step m n (cI ⋄ x) x
  | Cm (g y : BTerm)  : Cn2Step m n (cmAtom ⋄ g ⋄ y) (iterApp m g y)
  | Cn (g y : BTerm)  : Cn2Step m n (cn2Atom ⋄ g ⋄ y) (iterApp n g y)
  | appL {f f' : BTerm} (a : BTerm) : Cn2Step m n f f' → Cn2Step m n (f ⋄ a) (f' ⋄ a)
  | appR (f : BTerm) {a a' : BTerm} : Cn2Step m n a a' → Cn2Step m n (f ⋄ a) (f ⋄ a')

inductive Cn2Steps (m n : Nat) : BTerm → BTerm → Prop
  | refl (t : BTerm) : Cn2Steps m n t t
  | step {t u v : BTerm} : Cn2Step m n t u → Cn2Steps m n u v → Cn2Steps m n t v

theorem cn2Step_varCount_mono {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (v : Nat) {t u : BTerm}
    (h : Cn2Step m n t u) : varCount v t ≤ varCount v u := by
  induction h with
  | S _ _ _ | B _ _ _ | W _ _ | I _ => simp only [varCount]; omega
  | Cm g y =>
    simp only [varCount, varCount_iterApp_general]
    have := Nat.mul_le_mul_right (varCount v g) hm
    simp only [Nat.one_mul] at this; omega
  | Cn g y =>
    simp only [varCount, varCount_iterApp_general]
    have := Nat.mul_le_mul_right (varCount v g) hn
    simp only [Nat.one_mul] at this; omega
  | appL _ _ ih | appR _ _ ih => simp only [varCount]; omega

/-- Active tag for binary `{S, B, W, I}` Church-function evaluation:
contains `cmAtom`, `cn2Atom`, `vx` (`f`), or `vy` (`x`). -/
def hasActive2 (t : BTerm) : Prop :=
  1 ≤ cmCount t ∨ 1 ≤ cn2Count t ∨ 1 ≤ varCount 0 t ∨ 1 ≤ varCount 1 t

/-- Rightmost-order discipline for two iterator atoms: no closed `{S, B, W, I}` term may appear
to the right of any subterm containing `cmAtom` or `cn2Atom`. -/
def NoClosedRightOfCn2 : BTerm → Prop
  | .comb _ => True
  | .var _ => True
  | .app p q =>
    NoClosedRightOfCn2 p ∧ NoClosedRightOfCn2 q ∧ (1 ≤ cmCount p + cn2Count p → hasActive2 q)

theorem noClosedRightOfCn2_of_zero :
    ∀ {t : BTerm}, cmCount t = 0 → cn2Count t = 0 → NoClosedRightOfCn2 t
  | .comb _, _, _ => trivial
  | .var _, _, _ => trivial
  | .app _ _, hm, hn => by
    simp only [cmCount] at hm
    simp only [cn2Count] at hn
    exact ⟨noClosedRightOfCn2_of_zero (by omega) (by omega),
      noClosedRightOfCn2_of_zero (by omega) (by omega),
      fun h => by exfalso; omega⟩

theorem noClosedRightOfCn2_iterApp (k : Nat) {g y : BTerm}
    (hg : NoClosedRightOfCn2 g) (hy : NoClosedRightOfCn2 y)
    (hag : hasActive2 g) (hay : hasActive2 y) :
    NoClosedRightOfCn2 (iterApp k g y) := by
  induction k with
  | zero => exact hy
  | succ r ih =>
    refine ⟨hg, ih, fun _ => ?_⟩
    cases r with
    | zero => exact hay
    | succ s =>
      rcases hag with hm | hn | h0 | h1
      · exact .inl (by simp only [iterApp, cmCount]; omega)
      · exact .inr (.inl (by simp only [iterApp, cn2Count]; omega))
      · exact .inr (.inr (.inl (by simp only [iterApp, varCount]; omega)))
      · exact .inr (.inr (.inr (by simp only [iterApp, varCount]; omega)))

theorem cn2Count_zero_step {m n : Nat} {t u : BTerm} (h : Cn2Step m n t u)
    (hz : cmCount t + cn2Count t = 0) : cmCount u + cn2Count u = 0 := by
  induction h with
  | S _ _ _ | B _ _ _ | W _ _ | I _ =>
    simp only [cmCount, cn2Count] at hz ⊢; omega
  | Cm _ _ => simp [cmCount, cn2Count] at hz
  | Cn _ _ => simp [cmCount, cn2Count] at hz
  | appL _ _ ih =>
    simp only [cmCount, cn2Count] at hz ⊢
    have := ih (by omega); omega
  | appR _ _ ih =>
    simp only [cmCount, cn2Count] at hz ⊢
    have := ih (by omega); omega

theorem hasActive2_of_noClosed_step {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {t u : BTerm}
    (hnc : NoClosedRightOfCn2 t) (ha : hasActive2 t) (h : Cn2Step m n t u) : hasActive2 u := by
  induction h with
  | S _ _ _ | B _ _ _ | W _ _ | I _ =>
    rcases ha with h1 | h2 | h3 | h4
    · exact .inl (by simp only [cmCount] at h1 ⊢; omega)
    · exact .inr (.inl (by simp only [cn2Count] at h2 ⊢; omega))
    · exact .inr (.inr (.inl (by simp only [varCount] at h3 ⊢; omega)))
    · exact .inr (.inr (.inr (by simp only [varCount] at h4 ⊢; omega)))
  | Cm g y =>
    have hag : hasActive2 g := hnc.1.2.2 (by simp [cmCount, cn2Count])
    rcases hag with h1 | h2 | h3 | h4
    · exact .inl (by
        rw [cmCount_iterApp_general]
        have := Nat.mul_le_mul_right (cmCount g) hm; simp at this; omega)
    · exact .inr (.inl (by
        rw [cn2Count_iterApp_general]
        have := Nat.mul_le_mul_right (cn2Count g) hm; simp at this; omega))
    · exact .inr (.inr (.inl (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 0 g) hm; simp at this; omega)))
    · exact .inr (.inr (.inr (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 1 g) hm; simp at this; omega)))
  | Cn g y =>
    have hag : hasActive2 g := hnc.1.2.2 (by simp [cmCount, cn2Count])
    rcases hag with h1 | h2 | h3 | h4
    · exact .inl (by
        rw [cmCount_iterApp_general]
        have := Nat.mul_le_mul_right (cmCount g) hn; simp at this; omega)
    · exact .inr (.inl (by
        rw [cn2Count_iterApp_general]
        have := Nat.mul_le_mul_right (cn2Count g) hn; simp at this; omega))
    · exact .inr (.inr (.inl (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 0 g) hn; simp at this; omega)))
    · exact .inr (.inr (.inr (by
        rw [varCount_iterApp_general]
        have := Nat.mul_le_mul_right (varCount 1 g) hn; simp at this; omega)))
  | @appL f f' a s ih =>
    rcases ha with h1 | h2 | h3 | h4
    · rcases Nat.eq_zero_or_pos (cmCount f) with hf0 | hfp
      · exact .inl (by simp only [cmCount] at h1 ⊢; omega)
      · rcases ih hnc.1 (.inl hfp) with h1' | h2' | h3' | h4'
        · exact .inl (by simp only [cmCount]; omega)
        · exact .inr (.inl (by simp only [cn2Count]; omega))
        · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
    · rcases Nat.eq_zero_or_pos (cn2Count f) with hf0 | hfp
      · exact .inr (.inl (by simp only [cn2Count] at h2 ⊢; omega))
      · rcases ih hnc.1 (.inr (.inl hfp)) with h1' | h2' | h3' | h4'
        · exact .inl (by simp only [cmCount]; omega)
        · exact .inr (.inl (by simp only [cn2Count]; omega))
        · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
    · exact .inr (.inr (.inl (Nat.le_trans h3 (cn2Step_varCount_mono hm hn 0 (.appL a s)))))
    · exact .inr (.inr (.inr (Nat.le_trans h4 (cn2Step_varCount_mono hm hn 1 (.appL a s)))))
  | @appR f a a' s ih =>
    rcases ha with h1 | h2 | h3 | h4
    · rcases Nat.eq_zero_or_pos (cmCount a) with ha0 | hap
      · exact .inl (by simp only [cmCount] at h1 ⊢; omega)
      · rcases ih hnc.2.1 (.inl hap) with h1' | h2' | h3' | h4'
        · exact .inl (by simp only [cmCount]; omega)
        · exact .inr (.inl (by simp only [cn2Count]; omega))
        · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
    · rcases Nat.eq_zero_or_pos (cn2Count a) with ha0 | hap
      · exact .inr (.inl (by simp only [cn2Count] at h2 ⊢; omega))
      · rcases ih hnc.2.1 (.inr (.inl hap)) with h1' | h2' | h3' | h4'
        · exact .inl (by simp only [cmCount]; omega)
        · exact .inr (.inl (by simp only [cn2Count]; omega))
        · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
        · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
    · exact .inr (.inr (.inl (Nat.le_trans h3 (cn2Step_varCount_mono hm hn 0 (.appR f s)))))
    · exact .inr (.inr (.inr (Nat.le_trans h4 (cn2Step_varCount_mono hm hn 1 (.appR f s)))))

theorem noClosedRightOfCn2_step {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {t u : BTerm}
    (hnc : NoClosedRightOfCn2 t) (h : Cn2Step m n t u) : NoClosedRightOfCn2 u := by
  induction h with
  | S a b c =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := hnc
    have hca : 1 ≤ cmCount a + cn2Count a → hasActive2 c := fun h0 =>
      habc (by simp only [cmCount, cn2Count]; omega)
    have hcb : 1 ≤ cmCount b + cn2Count b → hasActive2 c := fun h0 =>
      habc (by simp only [cmCount, cn2Count]; omega)
    have hba : 1 ≤ cmCount a + cn2Count a → hasActive2 b := fun h0 =>
      hab (by simp only [cmCount, cn2Count]; omega)
    refine ⟨⟨ha, hc, hca⟩, ⟨hb, hc, hcb⟩, fun hac => ?_⟩
    rcases Nat.eq_zero_or_pos (cmCount c + cn2Count c) with hc0 | hcp
    · have ha1 : 1 ≤ cmCount a + cn2Count a := by simp only [cmCount, cn2Count] at hac; omega
      rcases hba ha1 with h1 | h2 | h3 | h4
      · exact .inl (by simp only [cmCount]; omega)
      · exact .inr (.inl (by simp only [cn2Count]; omega))
      · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
      · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
    · rcases Nat.eq_zero_or_pos (cmCount c) with hcm0 | hcmp
      · exact .inr (.inl (by simp only [cn2Count]; omega))
      · exact .inl (by simp only [cmCount]; omega)
  | B a b c =>
    obtain ⟨⟨⟨_, ha, _⟩, hb, hab⟩, hc, habc⟩ := hnc
    have hcb : 1 ≤ cmCount b + cn2Count b → hasActive2 c := fun h0 =>
      habc (by simp only [cmCount, cn2Count]; omega)
    have hba : 1 ≤ cmCount a + cn2Count a → hasActive2 b := fun h0 =>
      hab (by simp only [cmCount, cn2Count]; omega)
    refine ⟨ha, ⟨hb, hc, hcb⟩, fun h0a => ?_⟩
    rcases hba h0a with h1 | h2 | h3 | h4
    · exact .inl (by simp only [cmCount]; omega)
    · exact .inr (.inl (by simp only [cn2Count]; omega))
    · exact .inr (.inr (.inl (by simp only [varCount]; omega)))
    · exact .inr (.inr (.inr (by simp only [varCount]; omega)))
  | W a b =>
    obtain ⟨⟨_, ha, _⟩, hb, hab⟩ := hnc
    have hba : 1 ≤ cmCount a + cn2Count a → hasActive2 b := fun h0 =>
      hab (by simp only [cmCount, cn2Count]; omega)
    refine ⟨⟨ha, hb, hba⟩, hb, fun hab' => ?_⟩
    rcases Nat.eq_zero_or_pos (cmCount b + cn2Count b) with hb0 | hbp
    · exact hba (by simp only [cmCount, cn2Count] at hab'; omega)
    · rcases Nat.eq_zero_or_pos (cmCount b) with hbm0 | hbmp
      · exact .inr (.inl (by omega))
      · exact .inl hbmp
  | I _ => exact hnc.2.1
  | Cm g y =>
    exact noClosedRightOfCn2_iterApp m hnc.1.2.1 hnc.2.1
      (hnc.1.2.2 (by simp [cmCount, cn2Count])) (hnc.2.2 (by simp [cmCount, cn2Count]; omega))
  | Cn g y =>
    exact noClosedRightOfCn2_iterApp n hnc.1.2.1 hnc.2.1
      (hnc.1.2.2 (by simp [cmCount, cn2Count])) (hnc.2.2 (by simp [cmCount, cn2Count]; omega))
  | @appL f f' a s ih =>
    refine ⟨ih hnc.1, hnc.2.1, fun h0 => ?_⟩
    rcases Nat.eq_zero_or_pos (cmCount f + cn2Count f) with hf0 | hfp
    · have := cn2Count_zero_step s hf0; exfalso; omega
    · exact hnc.2.2 hfp
  | @appR f a a' s ih =>
    refine ⟨hnc.1, ih hnc.2.1, fun h0 => hasActive2_of_noClosed_step hm hn hnc.2.1 (hnc.2.2 h0) s⟩

/-- Additive weight for binary `{S, B, W, I}` Church-function evaluation:
`(m - 1) * cmCount t + (n - 1) * cn2Count t + varCount 0 t`. -/
def weight2 (m n : Nat) (t : BTerm) : Nat :=
  (m - 1) * cmCount t + (n - 1) * cn2Count t + varCount 0 t

theorem weight2_app (m n : Nat) (a b : BTerm) :
    weight2 m n (a ⋄ b) = weight2 m n a + weight2 m n b := by
  simp only [weight2, cmCount, cn2Count, varCount, Nat.mul_add]; omega

theorem weight2_iterApp (m n k : Nat) (g y : BTerm) :
    weight2 m n (iterApp k g y) = k * weight2 m n g + weight2 m n y := by
  induction k with
  | zero => simp [iterApp]
  | succ r ih =>
    simp only [iterApp, weight2_app, ih]
    rw [Nat.succ_mul]
    omega

theorem mul_ge_add_pred {k w : Nat} (hk : 2 ≤ k) (hw : 1 ≤ w) :
    k - 1 + w ≤ k * w := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_left k' hw
    simp only [Nat.mul_one] at this
    omega

theorem weight2_step_mono_or_var1 {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) {t u : BTerm}
    (hnc : NoClosedRightOfCn2 t) (h : Cn2Step m n t u) :
    weight2 m n t ≤ weight2 m n u ∨ 2 ≤ varCount 1 u := by
  induction h with
  | S a b c =>
    left
    have h0 : weight2 m n cS = 0 := by simp [weight2, cmCount, cn2Count, varCount]
    simp only [weight2_app, h0]; omega
  | B a b c =>
    left
    have h0 : weight2 m n cB = 0 := by simp [weight2, cmCount, cn2Count, varCount]
    simp only [weight2_app, h0]; omega
  | W a b =>
    left
    have h0 : weight2 m n cW = 0 := by simp [weight2, cmCount, cn2Count, varCount]
    simp only [weight2_app, h0]; omega
  | I a =>
    left
    have h0 : weight2 m n cI = 0 := by simp [weight2, cmCount, cn2Count, varCount]
    simp only [weight2_app, h0]; omega
  | Cm g y =>
    have hag : hasActive2 g := hnc.1.2.2 (by simp [cmCount, cn2Count])
    have hcm : weight2 m n cmAtom = m - 1 := by
      simp [weight2, cmCount, cn2Count, varCount]
    rcases hag with h1 | h2 | h3 | h4
    · left
      have hwg : 1 ≤ weight2 m n g := by
        simp only [weight2]
        have := Nat.mul_le_mul_left (m - 1) h1
        simp only [Nat.mul_one] at this; omega
      have hmul := mul_ge_add_pred hm hwg
      simp only [weight2_app, weight2_iterApp, hcm]; omega
    · left
      have hwg : 1 ≤ weight2 m n g := by
        simp only [weight2]
        have := Nat.mul_le_mul_left (n - 1) h2
        simp only [Nat.mul_one] at this; omega
      have hmul := mul_ge_add_pred hm hwg
      simp only [weight2_app, weight2_iterApp, hcm]; omega
    · left
      have hwg : 1 ≤ weight2 m n g := by simp only [weight2]; omega
      have hmul := mul_ge_add_pred hm hwg
      simp only [weight2_app, weight2_iterApp, hcm]; omega
    · right
      rw [varCount_iterApp_general]
      have := Nat.mul_le_mul_left m h4
      simp only [Nat.mul_one] at this; omega
  | Cn g y =>
    have hag : hasActive2 g := hnc.1.2.2 (by simp [cmCount, cn2Count])
    have hcn : weight2 m n cn2Atom = n - 1 := by
      simp [weight2, cmCount, cn2Count, varCount]
    rcases hag with h1 | h2 | h3 | h4
    · left
      have hwg : 1 ≤ weight2 m n g := by
        simp only [weight2]
        have := Nat.mul_le_mul_left (m - 1) h1
        simp only [Nat.mul_one] at this; omega
      have hmul := mul_ge_add_pred hn hwg
      simp only [weight2_app, weight2_iterApp, hcn]; omega
    · left
      have hwg : 1 ≤ weight2 m n g := by
        simp only [weight2]
        have := Nat.mul_le_mul_left (n - 1) h2
        simp only [Nat.mul_one] at this; omega
      have hmul := mul_ge_add_pred hn hwg
      simp only [weight2_app, weight2_iterApp, hcn]; omega
    · left
      have hwg : 1 ≤ weight2 m n g := by simp only [weight2]; omega
      have hmul := mul_ge_add_pred hn hwg
      simp only [weight2_app, weight2_iterApp, hcn]; omega
    · right
      rw [varCount_iterApp_general]
      have := Nat.mul_le_mul_left n h4
      simp only [Nat.mul_one] at this; omega
  | appL a _ ih =>
    rcases ih hnc.1 with hw | hv1
    · left; simp only [weight2_app]; omega
    · right; simp only [varCount]; omega
  | appR f _ ih =>
    rcases ih hnc.2.1 with hw | hv1
    · left; simp only [weight2_app]; omega
    · right; simp only [varCount]; omega

def SBWI2Inv (m n : Nat) (t : BTerm) : Prop :=
  NoClosedRightOfCn2 t ∧ (m + n - 1 ≤ weight2 m n t ∨ 2 ≤ varCount 1 t)

theorem sbwi2Inv_step {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) {t u : BTerm}
    (ht : SBWI2Inv m n t) (h : Cn2Step m n t u) : SBWI2Inv m n u := by
  refine ⟨noClosedRightOfCn2_step (by omega) (by omega) ht.1 h, ?_⟩
  rcases ht.2 with hw | hv1
  · rcases weight2_step_mono_or_var1 hm hn ht.1 h with hmono | hv1'
    · exact .inl (Nat.le_trans hw hmono)
    · exact .inr hv1'
  · exact .inr (Nat.le_trans hv1 (cn2Step_varCount_mono (by omega) (by omega) 1 h))

theorem sbwi2Inv_steps {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) {t u : BTerm}
    (ht : SBWI2Inv m n t) (h : Cn2Steps m n t u) : SBWI2Inv m n u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (sbwi2Inv_step hm hn ht s)

/-- **`{S, B, W, I}` Binary Church-Function Additive Lower Bound (`m + n - 1 ≤ k`)**:
For every closed `{S, B, W, I}` term `F` and all `m ≥ 2, n ≥ 2`, if
`F ⋄ c_m ⋄ c_n ⋄ f ⋄ x →* f^k x`, then **`m + n - 1 ≤ k`**. -/
theorem sbwi_binary_church_lower_bound (F : BTerm) (hF : InBasis basisSBWI F)
    (m n k : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp k vx vy)) :
    m + n - 1 ≤ k := by
  have hFm : cmCount F = 0 := cmCount_of_sbwi hF
  have hFn : cn2Count F = 0 := cn2Count_of_sbwi hF
  have hF0 : varCount 0 F = 0 := varCount_of_inBasis 0 hF
  have hstart : SBWI2Inv m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) := by
    refine ⟨?_, .inl ?_⟩
    · refine ⟨⟨⟨⟨noClosedRightOfCn2_of_zero hFm hFn, trivial, fun h1 => by exfalso; omega⟩,
         trivial, fun _ => .inr (.inl (by simp [cn2Count]))⟩,
        trivial, fun _ => .inr (.inr (.inl (by simp [varCount])))⟩,
       trivial, fun _ => .inr (.inr (.inr (by simp [varCount])))⟩
    · simp only [weight2, cmCount, cn2Count, varCount, hFm, hFn, hF0]; omega
  have hend := sbwi2Inv_steps hm hn hstart h
  rcases hend.2 with hw | hv1
  · simp only [weight2, cmCount_iterApp_vars, cn2Count_iterApp_vars, varCount_iterApp_0] at hw
    omega
  · rw [varCount_iterApp_1] at hv1
    exfalso; omega

/-- **No `max(m, n)` in `{S, B, W, I}`**: even `max` is impossible (since `max 2 2 = 2 < 3`). -/
theorem no_max_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp (max m n) vx vy) := by
  intro hall
  have hle := sbwi_binary_church_lower_bound F hF 2 2 (max 2 2) (by omega) (by omega)
    (hall 2 2 (by omega) (by omega))
  omega

/-- **No `min(m, n)` in `{S, B, W, I}`**. -/
theorem no_min_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp (min m n) vx vy) := by
  intro hall
  have hle := sbwi_binary_church_lower_bound F hF 2 2 (min 2 2) (by omega) (by omega)
    (hall 2 2 (by omega) (by omega))
  omega

/-- **No Truncated Subtraction (`max 1 (m - n)`) in `{S, B, W, I}`**. -/
theorem no_sub_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp (max 1 (m - n)) vx vy) := by
  intro hall
  have hle := sbwi_binary_church_lower_bound F hF 3 2 (max 1 (3 - 2)) (by omega) (by omega)
    (hall 3 2 (by omega) (by omega))
  omega

/-- **No First Projection `(c_m, c_n) ↦ c_m` in `{S, B, W, I}`**. -/
theorem no_proj1_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp m vx vy) := by
  intro hall
  have hle := sbwi_binary_church_lower_bound F hF 2 2 2 (by omega) (by omega)
    (hall 2 2 (by omega) (by omega))
  omega

/-- **No Second Projection `(c_m, c_n) ↦ c_n` in `{S, B, W, I}`**. -/
theorem no_proj2_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp n vx vy) := by
  intro hall
  have hle := sbwi_binary_church_lower_bound F hF 2 2 2 (by omega) (by omega)
    (hall 2 2 (by omega) (by omega))
  omega

/-- **No Bounded Binary Test / Comparison (`le`, `lt`, `eq`, etc.) in `{S, B, W, I}`**:
No closed `{S, B, W, I}` term maps all `(c_m, c_n)` (`m, n ≥ 2`) into `{c_1, ..., c_B}`. -/
theorem no_bounded_binary_test_in_SBWI (F : BTerm) (hF : InBasis basisSBWI F) (B : Nat) :
    ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      ∃ k, k ≤ B ∧ Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp k vx vy) := by
  intro hall
  rcases hall (B + 2) 2 (by omega) (by omega) with ⟨k, hkB, hrun⟩
  have hle := sbwi_binary_church_lower_bound F hF (B + 2) 2 k (by omega) (by omega) hrun
  omega

/-- **SI4 Headline Summary Theorem**:
1. Every applicative HNF-deciding algebra for closed `{S, I}` has `≥ 43` states (`si_hnf_index_ge_43`),
2. No 38-state pure-`S`-sized applicative algebra decides closed `{S, I}` HNF (`no_38_state_hnf_algebra_SI`),
3. Every binary Church function in `{S, B, W, I}` satisfies `m + n - 1 ≤ k` for `m, n ≥ 2` (`sbwi_binary_church_lower_bound`),
4. Neither `max`, `min`, nor any bounded binary test (`le`, `eq`, ...) is definable in `{S, B, W, I}`. -/
theorem si4_summary :
    (∀ N (_ : HnfAlg N), 43 ≤ N) ∧
    (∀ _ : HnfAlg 38, False) ∧
    (∀ F, InBasis basisSBWI F → ∀ m n k, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp k vx vy) → m + n - 1 ≤ k) ∧
    (∀ F, InBasis basisSBWI F → ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp (max m n) vx vy)) ∧
    (∀ F, InBasis basisSBWI F → ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp (min m n) vx vy)) ∧
    (∀ F, InBasis basisSBWI F → ∀ B, ¬ ∀ m n, 2 ≤ m → 2 ≤ n →
      ∃ k, k ≤ B ∧ Cn2Steps m n (F ⋄ cmAtom ⋄ cn2Atom ⋄ vx ⋄ vy) (iterApp k vx vy)) :=
  ⟨si_hnf_index_ge_43,
   no_38_state_hnf_algebra_SI,
   sbwi_binary_church_lower_bound,
   no_max_in_SBWI,
   no_min_in_SBWI,
   no_bounded_binary_test_in_SBWI⟩

end Part2SBWIBinary

end SI4HnfIndex
