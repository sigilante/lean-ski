import Ski.SDynamicsSharp
import Ski.SDynamicsGrowth
open Term

/-!
# Complete 15/15 Minimal 8-Leaf `fold = 36` Non-Periodicity Atlas & `w10` Non-Periodicity

Every closed pure-`S` term of size `≤ 7` reaches a head normal form and has an eventually
constant (period-1) head-reduction orbit (`SDynamicsSharp.le_seven_eventually_periodic`).
At the exact `fold = 36` threshold of **8 leaves**, there are **15** closed pure-`S` hnf-less
terms (`SDynamicsSharp.bot8Terms`), collapsing under 1–2 head steps (`bot8_orbit_merges`) into
**8** orbit representatives:
`bot8_0, bot8_1, bot8_2, bot8_4, bot8_5, bot8_7, bot8_9, bot8_12` (`bot8_12 = SDynamicsMin.w8`).

In this module we prove spine-length delta non-periodicity for **every** remaining minimal
8-leaf orbit representative (plus `w10 := S S (S S) (S S) (S S) (S S)`), establishing
**`all_bot8_not_eventually_periodic`**: 0 out of 15 minimal 8-leaf `fold = 36` terms are
eventually periodic.
-/

namespace SDynamicsAtlas8
open HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState FireTwoStateComplete FireNonCollapsing
open HeadRec (apps)
open SDynamics (orb_app_frozen)
open SDynamicsMin (orb_S_apps spineLen_apps_add headArgs apps_headArgs IsSpike4)
open SDynamicsGrowth (apps_append DeltaLe2 deltaLe2_zero deltaLe2_step deltaLe2_add)
open SDynamicsSharp (bot8_0 bot8_1 bot8_2 bot8_3 bot8_4 bot8_5 bot8_6 bot8_7 bot8_8 bot8_9
  bot8_10 bot8_11 bot8_12 bot8_13 bot8_14 bot8Terms mem_bot8Terms bot8_orbit_merges)

/-! ## Section 0: Shared Non-Periodicity & Delta-Window Framework -/

/-- Eventual periodicity of the (truncated-`Nat`) spine-length delta sequence of `t`. -/
def EventuallyPeriodicDelta (t : Term) : Prop :=
  ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n →
    spineLen (orb (n + p + 1) t) - spineLen (orb (n + p) t) =
    spineLen (orb (n + 1) t) - spineLen (orb n t)

/-- Eventual periodicity of `spineLen (orb n t)` implies `EventuallyPeriodicDelta t`. -/
theorem eventuallyPeriodicDelta_of_spineLen {t : Term}
    (h : ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n → spineLen (orb (n + p) t) = spineLen (orb n t)) :
    EventuallyPeriodicDelta t := by
  rcases h with ⟨N, p, hp, hper⟩
  refine ⟨N, p, hp, fun n hn => ?_⟩
  rw [show n + p + 1 = (n + 1) + p by omega, hper (n + 1) (by omega), hper n hn]

/-- Positive-delta event `Δ = d` (`d ≥ 1`), detected faithfully by `Nat` subtraction. -/
def IsDelta (t : Term) (d n : Nat) : Prop :=
  spineLen (orb (n + 1) t) = spineLen (orb n t) + d

theorem isDelta_iff_sub {t : Term} {d n : Nat} (hd : 1 ≤ d) :
    IsDelta t d n ↔ spineLen (orb (n + 1) t) - spineLen (orb n t) = d := by
  unfold IsDelta
  constructor
  · intro h; omega
  · intro h; omega

/-- Polymorphic delta-predicate over a window `[0, k)`. -/
def DeltaPred (P : Nat → Nat → Prop) (t : Term) (k : Nat) : Prop :=
  ∀ i, i < k → P (spineLen (orb i t)) (spineLen (orb (i + 1) t))

theorem deltaPred_zero (P : Nat → Nat → Prop) (t : Term) : DeltaPred P t 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem deltaPred_step {P : Nat → Nat → Prop} {t : Term} {k : Nat}
    (h0 : P (spineLen t) (spineLen (orb 1 t)))
    (hrest : DeltaPred P (orb 1 t) k) : DeltaPred P t (k + 1) := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i' =>
    have h1 : orb (i' + 1 + 1) t = orb (i' + 1) (orb 1 t) := by
      rw [show i' + 1 + 1 = 1 + (i' + 1) by omega, orb_add]
    have h2 : orb (i' + 1) t = orb i' (orb 1 t) := by
      rw [show i' + 1 = 1 + i' by omega, orb_add]
    rw [h1, h2]
    exact hrest i' (by omega)

theorem deltaPred_add {P : Nat → Nat → Prop} {t : Term} {k₁ k₂ : Nat}
    (h1 : DeltaPred P t k₁) (h2 : DeltaPred P (orb k₁ t) k₂) : DeltaPred P t (k₁ + k₂) := by
  intro i hi
  rcases Nat.lt_or_ge i k₁ with hlt | hge
  · exact h1 i hlt
  · have heq1 : orb (i + 1) t = orb ((i - k₁) + 1) (orb k₁ t) := by
      rw [← orb_add]; congr 1; omega
    have heq2 : orb i t = orb (i - k₁) (orb k₁ t) := by
      rw [← orb_add]; congr 1; omega
    rw [heq1, heq2]
    exact h2 (i - k₁) (by omega)

/-- Master non-periodicity lemma for a single positive delta `d ≥ 1` occurring at strictly
increasing marker times `s m` with unbounded gaps and no interior occurrences. -/
theorem not_epd_of_delta_markers (t : Term) (d : Nat) (hd : 1 ≤ d) (s : Nat → Nat)
    (hs_ge : ∀ m, m ≤ s m)
    (hmark : ∀ m, IsDelta t d (s m))
    (hno : ∀ m j, 1 ≤ j → s m + j < s (m + 1) → ¬ IsDelta t d (s m + j))
    (hgap : ∀ G, ∃ m, G ≤ m ∧ s m + G < s (m + 1)) :
    ¬ EventuallyPeriodicDelta t := by
  rintro ⟨N, p, hp, hper⟩
  obtain ⟨m, hm, hlt⟩ := hgap (N + p)
  have hNm : N ≤ s m := Nat.le_trans (by omega) (hs_ge m)
  have hm1 : IsDelta t d (s m) := hmark m
  have hsub1 : spineLen (orb (s m + 1) t) - spineLen (orb (s m) t) = d :=
    (isDelta_iff_sub hd).mp hm1
  have hsub2 : spineLen (orb (s m + p + 1) t) - spineLen (orb (s m + p) t) = d := by
    rw [hper (s m) hNm, hsub1]
  have hm2 : IsDelta t d (s m + p) := (isDelta_iff_sub hd).mpr hsub2
  exact hno m p hp (by omega) hm2

/-- Master non-periodicity lemma for a two-point positive-delta pattern
`IsDelta t d₁ n ∧ IsDelta t d₂ (n + off)` (`d₁, d₂ ≥ 1`) with unbounded gaps. -/
theorem not_epd_of_pair_markers (t : Term) (d₁ d₂ off : Nat) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (s : Nat → Nat)
    (hs_ge : ∀ m, m ≤ s m)
    (hmark : ∀ m, IsDelta t d₁ (s m) ∧ IsDelta t d₂ (s m + off))
    (hno : ∀ m j, 1 ≤ j → s m + j < s (m + 1) →
      ¬ (IsDelta t d₁ (s m + j) ∧ IsDelta t d₂ (s m + j + off)))
    (hgap : ∀ G, ∃ m, G ≤ m ∧ s m + G < s (m + 1)) :
    ¬ EventuallyPeriodicDelta t := by
  rintro ⟨N, p, hp, hper⟩
  obtain ⟨m, hm, hlt⟩ := hgap (N + p)
  have hNm : N ≤ s m := Nat.le_trans (by omega) (hs_ge m)
  obtain ⟨h1, h2⟩ := hmark m
  have hsub1 : spineLen (orb (s m + p + 1) t) - spineLen (orb (s m + p) t) = d₁ := by
    rw [hper (s m) hNm, (isDelta_iff_sub hd₁).mp h1]
  have hsub2 : spineLen (orb (s m + p + off + 1) t) - spineLen (orb (s m + p + off) t) = d₂ := by
    have heq : s m + p + off = (s m + off) + p := by omega
    rw [heq, hper (s m + off) (by omega), (isDelta_iff_sub hd₂).mp h2]
  exact hno m p hp (by omega)
    ⟨(isDelta_iff_sub hd₁).mpr hsub1, (isDelta_iff_sub hd₂).mpr hsub2⟩

/-- Lifting `¬ EventuallyPeriodicDelta` backwards along `orb k u = v`. -/
theorem not_epd_of_orb {u v : Term} {k : Nat} (h : orb k u = v)
    (hv : ¬ EventuallyPeriodicDelta v) : ¬ EventuallyPeriodicDelta u := by
  rintro ⟨N, p, hp, hper⟩
  apply hv
  refine ⟨N, p, hp, fun n hn => ?_⟩
  have hshift : ∀ j, orb j v = orb (k + j) u := fun j => by
    rw [← h, ← orb_add]
  rw [hshift (n + p + 1), hshift (n + p), hshift (n + 1), hshift n]
  have e1 : k + (n + p + 1) = (k + n) + p + 1 := by omega
  have e2 : k + (n + p) = (k + n) + p := by omega
  have e3 : k + (n + 1) = (k + n) + 1 := by omega
  rw [e1, e2, e3]
  exact hper (k + n) (by omega)

/-- `orb j (apps v L) = apps (orb j v) L` whenever `PureS v`, `fold v = 36`, and `L` is `PureS`. -/
theorem orb_apps_frozen {v : Term} (hvP : PureS v) (hv36 : fold v = 36) :
    ∀ (L : List Term), (∀ x ∈ L, PureS x) → ∀ j : Nat, orb j (apps v L) = apps (orb j v) L
  | [], _, _ => rfl
  | a :: rest, hL, j => by
    have haP : PureS a := hL a (List.mem_cons_self ..)
    have hrestP : ∀ x ∈ rest, PureS x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hvaP : PureS (v ⬝ a) := .app hvP haP
    have hva36 : fold (v ⬝ a) = 36 := Full.fold_frame haP hv36
    show orb j (apps (v ⬝ a) rest) = apps (orb j v ⬝ a) rest
    rw [orb_apps_frozen hvaP hva36 rest hrestP j, orb_app_frozen hvP hv36 a haP j]

/-- Lifting `¬ EventuallyPeriodicDelta` through a frozen-tail embedding `orb k u = apps v L`. -/
theorem not_epd_of_frozen_embed {u v : Term} {k : Nat} {L : List Term}
    (hvP : PureS v) (hv36 : fold v = 36) (hL : ∀ x ∈ L, PureS x) (h : orb k u = apps v L)
    (hv : ¬ EventuallyPeriodicDelta v) : ¬ EventuallyPeriodicDelta u := by
  have happs : ¬ EventuallyPeriodicDelta (apps v L) := by
    rintro ⟨N, p, hp, hper⟩
    apply hv
    refine ⟨N, p, hp, fun n hn => ?_⟩
    have hsp : ∀ j, spineLen (orb j (apps v L)) = spineLen (orb j v) + L.length := fun j => by
      rw [orb_apps_frozen hvP hv36 L hL j, spineLen_apps_add]
    have h1 := hper n hn
    rw [hsp (n + p + 1), hsp (n + p), hsp (n + 1), hsp n] at h1
    omega
  exact not_epd_of_orb h happs

/-! ## Section 1: `bot8_0 := S (S S S) S (S S S)` (`XT`, stage gap `6 * m + 13`) -/

def T0 : Term := S ⬝ S ⬝ S
def ST0 : Term := S ⬝ T0
def X0_seed : Term := S ⬝ (S ⬝ T0) ⬝ (ST0 ⬝ ST0)

def X0 : Nat → Term
  | 0 => X0_seed
  | m + 1 => ST0 ⬝ X0 m

def stageTerm0 (m : Nat) : Term :=
  S ⬝ T0 ⬝ (ST0 ⬝ X0 m) ⬝ (ST0 ⬝ ST0 ⬝ (ST0 ⬝ X0 m))

theorem spineLen_X0 : ∀ m : Nat, spineLen (X0 m) = 2
  | 0 => rfl
  | _ + 1 => rfl

/-- Generic 6-step peel of `ST0 ⬝ Z` in `bot8_0`:
`apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ Z ⬝ (ST0 ⬝ Y))) L` reaches
`apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (Z ⬝ (ST0 ⬝ Y))) L'` in 6 steps with exact deltas
`[+1, +1, -1, +2, +1, -1]` (so `Δ = +2` ONLY at offset `3`, when `spineLen Z = 2` and `spineLen Y = 2`). -/
theorem bot8_0_peel6 (Y Z : Term) (L : List Term) (_hY : spineLen Y = 2) (_hZ : spineLen Z = 2) :
    let u := apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (ST0 ⬝ Z ⬝ (ST0 ⬝ Y))) L
    ∃ R : List Term,
      orb 6 u = apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (Z ⬝ (ST0 ⬝ Y))) (R ++ L) ∧
      (∀ i, i < 6 → (IsDelta u 2 i ↔ i = 3)) := by
  intro u
  let A := ST0 ⬝ Y
  let W := ST0 ⬝ Z ⬝ A
  have h0 : orb 0 u = apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W) L := rfl
  have h1 : orb 1 u = apps (S ⬝ T0 ⬝ Y ⬝ W) ((S ⬝ A ⬝ W) :: L) := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ S ⬝ S ⬝ W) ((Y ⬝ W) :: (S ⬝ A ⬝ W) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ W ⬝ (S ⬝ W) ⬝ (Y ⬝ W)) ((S ⬝ A ⬝ W) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ T0 ⬝ Z ⬝ A) ((Y ⬝ W) :: (S ⬝ W ⬝ (Y ⬝ W)) :: (S ⬝ A ⬝ W) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ S ⬝ S ⬝ A) ((Z ⬝ A) :: (Y ⬝ W) :: (S ⬝ W ⬝ (Y ⬝ W)) :: (S ⬝ A ⬝ W) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (Z ⬝ A)) ((Y ⬝ W) :: (S ⬝ W ⬝ (Y ⬝ W)) :: (S ⬝ A ⬝ W) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 5 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s3 : spineLen (orb 3 u) = 4 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 7 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s6 : spineLen (orb 6 u) = 6 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  refine ⟨[Y ⬝ W, S ⬝ W ⬝ (Y ⬝ W), S ⬝ A ⬝ W], h6, fun i hi => ?_⟩
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold IsDelta; simp only [Nat.reduceAdd, s0, s1, s2, s3, s4, s5, s6]; constructor <;> (intro h; first | exact True.intro | omega))

/-- Unwinding `m` layers of `ST0` in `bot8_0` (`6 * m` steps): `Δ = +2` occurs iff `i % 6 = 3`. -/
theorem bot8_0_unwind (Y : Term) (hY : spineLen Y = 2) :
    ∀ (m : Nat) (L : List Term),
      let u := apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) L
      ∃ R : List Term,
        orb (6 * m) u = apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0_seed ⬝ (ST0 ⬝ Y))) (R ++ L) ∧
        (∀ i, i < 6 * m → (IsDelta u 2 i ↔ i % 6 = 3))
  | 0, L => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, L => by
    intro u
    obtain ⟨R₁, h6, hd6⟩ := bot8_0_peel6 Y (X0 m) L hY (spineLen_X0 m)
    obtain ⟨R₂, hrest, hdrest⟩ := bot8_0_unwind Y hY m (R₁ ++ L)
    refine ⟨R₂ ++ R₁, ?_, ?_⟩
    · have h6' : orb 6 u = apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) (R₁ ++ L) := h6
      rw [show 6 * (m + 1) = 6 + 6 * m by omega, orb_add 6 (6 * m), h6', hrest]
      simp only [List.append_assoc]
    · intro i hi
      rcases Nat.lt_or_ge i 6 with hlt | hge
      · have hd6' : IsDelta u 2 i ↔ i = 3 := hd6 i hlt
        rw [hd6']
        constructor <;> (intro h; omega)
      · have h6' : orb 6 u = apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) (R₁ ++ L) := h6
        have h1 : orb i u = orb (i - 6) (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) (R₁ ++ L)) := by
          conv => lhs; rw [show i = 6 + (i - 6) by omega]
          rw [orb_add 6 (i - 6), h6']
        have h2 : orb (i + 1) u = orb ((i - 6) + 1) (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) (R₁ ++ L)) := by
          conv => lhs; rw [show i + 1 = 6 + ((i - 6) + 1) by omega]
          rw [orb_add 6 ((i - 6) + 1), h6']
        have hd_eq : IsDelta u 2 i ↔ IsDelta (apps (S ⬝ (ST0 ⬝ Y) ⬝ (S ⬝ (ST0 ⬝ Y)) ⬝ (X0 m ⬝ (ST0 ⬝ Y))) (R₁ ++ L)) 2 (i - 6) := by
          unfold IsDelta; rw [h1, h2]
        rw [hd_eq, hdrest (i - 6) (by omega)]
        constructor <;> (intro h; omega)

/-- Exact stage transition for `bot8_0`: stage `m` takes `6 * m + 13` steps and `Δ = +2` occurs
at offsets `{2, 11, 17, ..., 6 * m + 11}` (gaps `9, 6, ..., 6`, then `4` across the boundary!). -/
theorem bot8_0_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm0 m) L
    ∃ R : List Term,
      orb (6 * m + 13) u = apps (stageTerm0 (m + 1)) (R ++ L) ∧
      (∀ i, i < 6 * m + 13 → (IsDelta u 2 i ↔ i = 2 ∨ (8 ≤ i ∧ (i - 8) % 6 = 3))) := by
  intro u
  let Y := ST0 ⬝ X0 m
  let A := ST0 ⬝ Y
  let Z0 := ST0 ⬝ ST0 ⬝ Y
  have h0 : orb 0 u = apps (S ⬝ T0 ⬝ Y ⬝ Z0) L := rfl
  have h1 : orb 1 u = apps (S ⬝ S ⬝ S ⬝ Z0) ((Y ⬝ Z0) :: L) := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ Z0 ⬝ (S ⬝ Z0) ⬝ (Y ⬝ Z0)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ T0 ⬝ ST0 ⬝ Y) ((Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ S ⬝ Y) ((ST0 ⬝ Y) :: (Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ Y ⬝ (S ⬝ Y) ⬝ A) ((Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ T0 ⬝ X0 m ⬝ A) ((S ⬝ Y ⬝ A) :: (Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have h7 : orb 7 u = apps (S ⬝ S ⬝ S ⬝ A) ((X0 m ⬝ A) :: (S ⬝ Y ⬝ A) :: (Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]; rfl
  let L8 : List Term := (S ⬝ Y ⬝ A) :: (Y ⬝ Z0) :: (S ⬝ Z0 ⬝ (Y ⬝ Z0)) :: L
  have h8 : orb 8 u = apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0 m ⬝ A)) L8 := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add 7 1, h7, orb_S_apps]; rfl
  -- Spine lengths for steps 0..8:
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have s3 : spineLen (orb 3 u) = 5 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 5 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s6 : spineLen (orb 6 u) = 6 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s7 : spineLen (orb 7 u) = 7 + L.length := by rw [h7, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s8 : spineLen (orb 8 u) = 6 + L.length := by rw [h8, spineLen_apps_add]; simp only [L8, List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  -- Unwind m layers (6 * m steps):
  obtain ⟨R1, hunw, hdunw⟩ := bot8_0_unwind Y rfl m L8
  let Lmid := R1 ++ L8
  have hmid : orb (8 + 6 * m) u = apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0_seed ⬝ A)) Lmid := by
    rw [orb_add 8 (6 * m), h8]; exact hunw
  -- Final 5 steps from X0_seed ⬝ A = S (S T0) (ST0 ST0) A:
  let W0 := X0_seed ⬝ A
  have f0 : orb 0 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid := rfl
  have f1 : orb 1 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (S ⬝ T0 ⬝ Y ⬝ W0) ((S ⬝ A ⬝ W0) :: Lmid) := by
    rw [orb_S_apps]; rfl
  have f2 : orb 2 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (S ⬝ S ⬝ S ⬝ W0) ((Y ⬝ W0) :: (S ⬝ A ⬝ W0) :: Lmid) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, f1, orb_S_apps]; rfl
  have f3 : orb 3 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (S ⬝ W0 ⬝ (S ⬝ W0) ⬝ (Y ⬝ W0)) ((S ⬝ A ⬝ W0) :: Lmid) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, f2, orb_S_apps]; rfl
  have f4 : orb 4 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (S ⬝ (S ⬝ T0) ⬝ (ST0 ⬝ ST0) ⬝ A) ((Y ⬝ W0) :: (S ⬝ W0 ⬝ (Y ⬝ W0)) :: (S ⬝ A ⬝ W0) :: Lmid) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, f3, orb_S_apps]; rfl
  have f5 : orb 5 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) = apps (stageTerm0 (m + 1)) ((Y ⬝ W0) :: (S ⬝ W0 ⬝ (Y ⬝ W0)) :: (S ⬝ A ⬝ W0) :: Lmid) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, f4, orb_S_apps]; rfl
  have fs0 : spineLen (orb 0 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 3 + Lmid.length := by rw [f0, spineLen_apps_add]; rfl
  have fs1 : spineLen (orb 1 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 4 + Lmid.length := by rw [f1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (Lmid.length + 1) = 4 + Lmid.length; omega
  have fs2 : spineLen (orb 2 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 5 + Lmid.length := by rw [f2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (Lmid.length + 1 + 1) = 5 + Lmid.length; omega
  have fs3 : spineLen (orb 3 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 4 + Lmid.length := by rw [f3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (Lmid.length + 1) = 4 + Lmid.length; omega
  have fs4 : spineLen (orb 4 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 6 + Lmid.length := by rw [f4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (Lmid.length + 1 + 1 + 1) = 6 + Lmid.length; omega
  have fs5 : spineLen (orb 5 (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid)) = 6 + Lmid.length := by rw [f5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (Lmid.length + 1 + 1 + 1) = 6 + Lmid.length; omega
  refine ⟨[Y ⬝ W0, S ⬝ W0 ⬝ (Y ⬝ W0), S ⬝ A ⬝ W0] ++ R1 ++ [S ⬝ Y ⬝ A, Y ⬝ Z0, S ⬝ Z0 ⬝ (Y ⬝ Z0)], ?_, ?_⟩
  · rw [show 6 * m + 13 = (8 + 6 * m) + 5 by omega, orb_add (8 + 6 * m) 5, hmid, f5]
    simp only [Lmid, L8, List.append_assoc, List.cons_append, List.nil_append]
  · intro i hi
    rcases Nat.lt_or_ge i 8 with hlt8 | hge8
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · unfold IsDelta; rw [s0, s1]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s1, s2]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s2, s3]; exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩
      · unfold IsDelta; rw [s3, s4]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s4, s5]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s5, s6]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s6, s7]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · unfold IsDelta; rw [s7, s8]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
    · rcases Nat.lt_or_ge i (8 + 6 * m) with hltm | hgem
      · have h1 : orb i u = orb (i - 8) (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0 m ⬝ A)) L8) := by
          conv => lhs; rw [show i = 8 + (i - 8) by omega]
          rw [orb_add 8 (i - 8), h8]
        have h2 : orb (i + 1) u = orb ((i - 8) + 1) (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0 m ⬝ A)) L8) := by
          conv => lhs; rw [show i + 1 = 8 + ((i - 8) + 1) by omega]
          rw [orb_add 8 ((i - 8) + 1), h8]
        have hd_eq : IsDelta u 2 i ↔ IsDelta (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ (X0 m ⬝ A)) L8) 2 (i - 8) := by
          unfold IsDelta; rw [h1, h2]
        rw [hd_eq, hdunw (i - 8) (by omega)]
        constructor
        · intro h; exact Or.inr ⟨hge8, h⟩
        · rintro (h | ⟨_, h⟩); omega; exact h
      · have h1 : orb i u = orb (i - (8 + 6 * m)) (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) := by
          conv => lhs; rw [show i = (8 + 6 * m) + (i - (8 + 6 * m)) by omega]
          rw [orb_add (8 + 6 * m) (i - (8 + 6 * m)), hmid]
        have h2 : orb (i + 1) u = orb ((i - (8 + 6 * m)) + 1) (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) := by
          conv => lhs; rw [show i + 1 = (8 + 6 * m) + ((i - (8 + 6 * m)) + 1) by omega]
          rw [orb_add (8 + 6 * m) ((i - (8 + 6 * m)) + 1), hmid]
        have hd_eq : IsDelta u 2 i ↔ IsDelta (apps (S ⬝ A ⬝ (S ⬝ A) ⬝ W0) Lmid) 2 (i - (8 + 6 * m)) := by
          unfold IsDelta; rw [h1, h2]
        rw [hd_eq]
        have hrem : i - (8 + 6 * m) = 0 ∨ i - (8 + 6 * m) = 1 ∨ i - (8 + 6 * m) = 2 ∨
            i - (8 + 6 * m) = 3 ∨ i - (8 + 6 * m) = 4 := by omega
        rcases hrem with hr | hr | hr | hr | hr
        · unfold IsDelta; rw [hr]; simp only [Nat.reduceAdd, fs0, fs1]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
        · unfold IsDelta; rw [hr]; simp only [Nat.reduceAdd, fs1, fs2]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
        · unfold IsDelta; rw [hr]; simp only [Nat.reduceAdd, fs2, fs3]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
        · unfold IsDelta; rw [hr]; simp only [Nat.reduceAdd, fs3, fs4]; exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => by omega⟩
        · unfold IsDelta; rw [hr]; simp only [Nat.reduceAdd, fs4, fs5]; exact ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩

set_option maxRecDepth 4096 in
theorem bot8_0_init19 : ∃ L₀ : List Term, orb 19 bot8_0 = apps (stageTerm0 0) L₀ := by
  have hchk : ((headArgs (orb 19 bot8_0)).1 == S &&
      (headArgs (orb 19 bot8_0)).2.take 3 == [T0, ST0 ⬝ X0 0, ST0 ⬝ ST0 ⬝ (ST0 ⬝ X0 0)]) = true := by
    decide
  have happ := apps_headArgs (orb 19 bot8_0)
  generalize headArgs (orb 19 bot8_0) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 = [T0, ST0 ⬝ X0 0, ST0 ⬝ ST0 ⬝ (ST0 ⬝ X0 0)] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 = [T0, ST0 ⬝ X0 0, ST0 ⬝ ST0 ⬝ (ST0 ⬝ X0 0)] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep0 : Nat → Nat
  | 0 => 19
  | m + 1 => stageStep0 m + (6 * m + 13)

theorem bot8_0_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep0 m) bot8_0 = apps (stageTerm0 m) L
  | 0 => bot8_0_init19
  | m + 1 => by
    rcases bot8_0_stage_orbit m with ⟨L, hL⟩
    rcases bot8_0_stage_step m L with ⟨R, hR, _⟩
    exact ⟨R ++ L, by rw [stageStep0, orb_add, hL]; exact hR⟩

theorem bot8_0_isDelta2_in_stage (m i : Nat) (hi : i < 6 * m + 13) :
    IsDelta bot8_0 2 (stageStep0 m + i) ↔ i = 2 ∨ (8 ≤ i ∧ (i - 8) % 6 = 3) := by
  rcases bot8_0_stage_orbit m with ⟨L, hL⟩
  rcases bot8_0_stage_step m L with ⟨_, _, hd⟩
  have hdi := hd i hi
  have h1 : orb (stageStep0 m + i) bot8_0 = orb i (apps (stageTerm0 m) L) := by rw [orb_add, hL]
  have h2 : orb (stageStep0 m + i + 1) bot8_0 = orb (i + 1) (apps (stageTerm0 m) L) := by
    rw [show stageStep0 m + i + 1 = stageStep0 m + (i + 1) by omega, orb_add, hL]
  unfold IsDelta at hdi ⊢
  rw [h1, h2]
  exact hdi

/-- Marker times for `bot8_0`: `s m = stageStep0 (m + 1) - 2 = stageStep0 m + (6 * m + 11)`,
the unique positions where `IsDelta bot8_0 2 n ∧ IsDelta bot8_0 2 (n + 4)` holds! -/
def marker0 (m : Nat) : Nat := stageStep0 m + (6 * m + 11)

theorem bot8_0_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_0 := by
  apply not_epd_of_pair_markers bot8_0 2 2 4 (by omega) (by omega) marker0
  · intro m
    have hge : ∀ k, k ≤ stageStep0 k := fun k => by
      induction k with
      | zero => simp [stageStep0]
      | succ j ih => simp only [stageStep0]; omega
    exact Nat.le_trans (hge m) (by simp only [marker0]; omega)
  · intro m
    constructor
    · exact (bot8_0_isDelta2_in_stage m (6 * m + 11) (by omega)).mpr (Or.inr ⟨by omega, by omega⟩)
    · have heq : marker0 m + 4 = stageStep0 (m + 1) + 2 := by simp only [marker0, stageStep0]; omega
      rw [heq]
      exact (bot8_0_isDelta2_in_stage (m + 1) 2 (by omega)).mpr (Or.inl rfl)
  · intro m j hj1 hjlt ⟨h1, h2⟩
    rcases Nat.lt_or_ge j 2 with hlt2 | hge2
    · -- j = 1: marker0 m + 1 = stageStep0 m + (6*m + 12)
      have heq : marker0 m + j = stageStep0 m + (6 * m + 12) := by simp only [marker0]; omega
      rw [heq] at h1
      have hbad := (bot8_0_isDelta2_in_stage m (6 * m + 12) (by omega)).mp h1
      omega
    · -- 2 ≤ j < 6 * m + 19: marker0 m + j = stageStep0 (m + 1) + (j - 2), and j - 2 < 6*(m+1)+11
      have hlen : marker0 (m + 1) = stageStep0 (m + 1) + (6 * m + 17) := by simp only [marker0]; omega
      have hpos1 : marker0 m + j = stageStep0 (m + 1) + (j - 2) := by
        simp only [marker0, stageStep0]; omega
      rw [hpos1] at h1
      have hi1 := (bot8_0_isDelta2_in_stage (m + 1) (j - 2) (by omega)).mp h1
      have hpos2 : marker0 m + j + 4 = stageStep0 (m + 1) + (j + 2) := by
        simp only [marker0, stageStep0]; omega
      rcases Nat.lt_or_ge (j + 2) (6 * (m + 1) + 13) with hlt2' | hge2'
      · rw [hpos2] at h2
        have hi2 := (bot8_0_isDelta2_in_stage (m + 1) (j + 2) hlt2').mp h2
        omega
      · omega
  · intro G
    refine ⟨G, Nat.le_refl G, ?_⟩
    simp only [marker0, stageStep0]; omega

/-! ## Section 2: `bot8_1` (`3 * m + 28`, `Δ = +4`) & `bot8_2` (Frozen-Tail Embedding) -/

def U1 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S)
def A1_0 : Term := S ⬝ U1
def B1_0 : Term := U1 ⬝ (S ⬝ U1)

def AB1 : Nat → Term × Term
  | 0 => (A1_0, B1_0)
  | m + 1 =>
    let p := AB1 m
    let a' := S ⬝ p.1 ⬝ p.2
    (a', B1_0 ⬝ (S ⬝ a'))

def stageTerm1 (m : Nat) : Term :=
  let p := AB1 m
  S ⬝ p.1 ⬝ p.2 ⬝ (S ⬝ (S ⬝ p.1 ⬝ p.2))

/-- Universal 7-step macro for `A1_0 ⬝ Y ⬝ Z`: runs in 7 steps to `apps Y (Z :: ... :: L)`
with `DeltaLe2` on the first 6 steps and final step delta `= spineLen Y`! -/
theorem bot8_1_A0_step (Y Z : Term) (L : List Term) :
    let u := apps (A1_0 ⬝ Y ⬝ Z) L
    let W := Y ⬝ Z
    let R := [Z, S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)),
              W ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))), Z ⬝ W]
    orb 7 u = apps Y (R ++ L) ∧
    DeltaLe2 u 6 ∧
    spineLen (orb 7 u) = spineLen (orb 6 u) + spineLen Y := by
  intro u W R
  have h0 : orb 0 u = apps (S ⬝ U1 ⬝ Y ⬝ Z) L := rfl
  have h1 : orb 1 u = apps (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S) ⬝ Z ⬝ W) L := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ W) ((Z ⬝ W) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ (S ⬝ S ⬝ S) ⬝ W ⬝ (S ⬝ W)) ((Z ⬝ W) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]
  have h4 : orb 4 u = apps (S ⬝ S ⬝ S ⬝ (S ⬝ W)) ((W ⬝ (S ⬝ W)) :: (Z ⬝ W) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ W)) ⬝ (W ⬝ (S ⬝ W))) ((Z ⬝ W) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ W ⬝ (W ⬝ (S ⬝ W)) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)))) ((Z ⬝ W) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]
  have h7 : orb 7 u = apps Y (R ++ L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have s2 : spineLen (orb 2 u) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s3 : spineLen (orb 3 u) = 4 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s4 : spineLen (orb 4 u) = 5 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s5 : spineLen (orb 5 u) = 4 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s6 : spineLen (orb 6 u) = 4 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s7 : spineLen (orb 7 u) = spineLen Y + 4 + L.length := by
    rw [h7, spineLen_apps_add]; simp only [R, List.length_append, List.length_cons, List.length_nil]; omega
  refine ⟨h7, ?_, by omega⟩
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)

/-- Unwinding `S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y` in `m + 8` steps: ALWAYS emits `B1_0 ⬝ Y` as the
first argument of `Y` (and `S ⬝ (S ⬝ (Y ⬝ (B1_0 ⬝ Y))) ⬝ ...` as the second!), with `DeltaLe2`
on the first `m + 7` steps and final delta `= spineLen Y`. -/
theorem bot8_1_S_step : ∀ (m : Nat) (Y : Term) (L : List Term),
    let u := apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) L
    let W := Y ⬝ (B1_0 ⬝ Y)
    ∃ R : List Term,
      orb (m + 8) u = apps Y (B1_0 ⬝ Y :: S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)) ::
        W ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))) :: R ++ L) ∧
      DeltaLe2 u (m + 7) ∧
      spineLen (orb (m + 8) u) = spineLen (orb (m + 7) u) + spineLen Y
  | 0, Y, L => by
    intro u W
    have h1 : orb 1 u = apps (A1_0 ⬝ Y ⬝ (B1_0 ⬝ Y)) L := by
      show orb 1 (apps (S ⬝ A1_0 ⬝ B1_0 ⬝ Y) L) = _
      rw [orb_S_apps]
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
    obtain ⟨h7, hd7, hsp7⟩ := bot8_1_A0_step Y (B1_0 ⬝ Y) L
    refine ⟨[B1_0 ⬝ Y ⬝ W], ?_, ?_, ?_⟩
    · show orb (1 + 7) u = _
      rw [orb_add 1 7, h1]; exact h7
    · show DeltaLe2 u (6 + 1)
      exact deltaLe2_step (by omega) (by rw [h1]; exact hd7)
    · conv => lhs; rw [show (0 + 8 : Nat) = 1 + 7 from rfl, orb_add 1 7, h1]
      conv => rhs; rw [show (0 + 7 : Nat) = 1 + 6 from rfl, orb_add 1 6, h1]
      exact hsp7
  | m + 1, Y, L => by
    intro u W
    have h1 : orb 1 u = apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ Y) ((B1_0 ⬝ (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2)) ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2) ⬝ (B1_0 ⬝ (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2))) ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, hrest, hdrest, hsprest⟩ :=
      bot8_1_S_step m Y ((B1_0 ⬝ (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2)) ⬝ Y) :: L)
    refine ⟨R ++ [B1_0 ⬝ (S ⬝ (S ⬝ (AB1 m).1 ⬝ (AB1 m).2)) ⬝ Y], ?_, ?_, ?_⟩
    · rw [show m + 1 + 8 = 1 + (m + 8) by omega, orb_add 1 (m + 8), h1, hrest]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [show m + 1 + 7 = (m + 7) + 1 by omega]
      exact deltaLe2_step (by omega) (by rw [h1]; exact hdrest)
    · have e1 : m + 1 + 8 = 1 + (m + 8) := by omega
      have e2 : m + 1 + 7 = 1 + (m + 7) := by omega
      conv => lhs; rw [e1, orb_add 1 (m + 8), h1]
      conv => rhs; rw [e2, orb_add 1 (m + 7), h1]
      exact hsprest

/-- Exact stage transition for `bot8_1`: stage `m` takes `3 * m + 28` steps with `DeltaLe2`
on the first `3 * m + 27` steps and a unique `Δ = +4` spike at step `3 * m + 27 → 3 * m + 28`! -/
theorem bot8_1_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm1 m) L
    ∃ R : List Term,
      orb (3 * m + 28) u = apps (stageTerm1 (m + 1)) (R ++ L) ∧
      DeltaLe2 u (3 * m + 27) ∧
      IsDelta u 4 (3 * m + 27) := by
  intro u
  let a := (AB1 m).1
  let b := (AB1 m).2
  let a1 := S ⬝ a ⬝ b
  let b1 := B1_0 ⬝ (S ⬝ a1)
  let a2 := S ⬝ a1 ⬝ b1
  -- Phase 1: `m + 8` steps via `bot8_1_S_step m (S ⬝ a1) L` (`spineLen (S ⬝ a1) = 1`)
  obtain ⟨R1, h1, hd1, hsp1⟩ := bot8_1_S_step m (S ⬝ a1) L
  let Y2 := S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2))
  let L1 : List Term := (a2 ⬝ (S ⬝ a2) ⬝ Y2) :: (R1 ++ L)
  have h1' : orb (m + 8) u = apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1 := h1
  have hd1_full : DeltaLe2 u (m + 8) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd1 i hlt
    · show spineLen (orb (m + 8) (apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ (S ⬝ a1)) L)) ≤
           spineLen (orb (m + 7) (apps (S ⬝ (AB1 m).1 ⬝ (AB1 m).2 ⬝ (S ⬝ a1)) L)) + 2
      rw [hsp1]; show spineLen (orb (m + 7) _) + 1 ≤ _; omega
  -- Phase 2: `m + 9` steps via `bot8_1_S_step (m + 1) Y2 L1` (`spineLen Y2 = 2`)
  obtain ⟨R2, h2, hd2, hsp2⟩ := bot8_1_S_step (m + 1) Y2 L1
  let W2 := Y2 ⬝ (B1_0 ⬝ Y2)
  let L2 : List Term :=
    (S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2))) :: (W2 ⬝ (S ⬝ W2) ⬝ (S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2)))) :: (R2 ++ L1)
  have h2' : orb (m + 9) (apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1) =
      apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2 := h2
  have hd2_full : DeltaLe2 (apps (S ⬝ a1 ⬝ b1 ⬝ Y2) L1) (m + 9) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd2 i hlt
    · show spineLen (orb (m + 1 + 8) (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y2) L1)) ≤
           spineLen (orb (m + 1 + 7) (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y2) L1)) + 2
      rw [hsp2]; show spineLen (orb (m + 1 + 7) _) + 2 ≤ _; omega
  -- Phase 3: 2 explicit steps from `v2 := apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2`:
  let v2 := apps (S ⬝ (S ⬝ a2) ⬝ (a2 ⬝ (S ⬝ a2)) ⬝ (B1_0 ⬝ Y2)) L2
  let Y3 := a2 ⬝ (S ⬝ a2) ⬝ (B1_0 ⬝ Y2)
  have hp3_1 : orb 1 v2 = apps (S ⬝ a2 ⬝ (B1_0 ⬝ Y2) ⬝ Y3) L2 := by rw [orb_S_apps]
  let L3 : List Term := (B1_0 ⬝ Y2 ⬝ Y3) :: L2
  have hp3_2 : orb 2 v2 = apps (S ⬝ a1 ⬝ b1 ⬝ Y3) L3 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, hp3_1, orb_S_apps]; rfl
  have hs_v2 : spineLen (orb 0 v2) = 3 + L2.length := by
    show spineLen v2 = 3 + L2.length; rw [spineLen_apps_add]; rfl
  have hs_v2_1 : spineLen (orb 1 v2) = 3 + L2.length := by rw [hp3_1, spineLen_apps_add]; rfl
  have hs_v2_2 : spineLen (orb 2 v2) = 4 + L2.length := by
    rw [hp3_2, spineLen_apps_add]; simp only [L3, List.length_cons]; show 3 + (L2.length + 1) = 4 + L2.length; omega
  have hd3_full : DeltaLe2 v2 2 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)
  -- Phase 4: `m + 9` steps via `bot8_1_S_step (m + 1) Y3 L3` (`spineLen Y3 = 4` -> `Δ = +4`!)
  obtain ⟨R4, h4, hd4, hsp4⟩ := bot8_1_S_step (m + 1) Y3 L3
  have hY3_sp : spineLen Y3 = 4 := rfl
  have hmid2 : orb (2 * m + 17) u = v2 := by
    rw [show 2 * m + 17 = (m + 8) + (m + 9) by omega, orb_add, h1']; exact h2'
  have hmid3 : orb (2 * m + 19) u = apps (S ⬝ a1 ⬝ b1 ⬝ Y3) L3 := by
    rw [show 2 * m + 19 = (2 * m + 17) + 2 by omega, orb_add, hmid2]; exact hp3_2
  have hhd_12 : DeltaLe2 u (2 * m + 17) := by
    rw [show 2 * m + 17 = (m + 8) + (m + 9) by omega]
    exact deltaLe2_add hd1_full (by rw [h1']; exact hd2_full)
  have hhd_123 : DeltaLe2 u (2 * m + 19) := by
    rw [show 2 * m + 19 = (2 * m + 17) + 2 by omega]
    exact deltaLe2_add hhd_12 (by rw [hmid2]; exact hd3_full)
  have hhd_all : DeltaLe2 u (3 * m + 27) := by
    rw [show 3 * m + 27 = (2 * m + 19) + (m + 1 + 7) by omega]
    exact deltaLe2_add hhd_123 (by rw [hmid3]; exact hd4)
  refine ⟨[B1_0 ⬝ Y2, B1_0 ⬝ Y3, S ⬝ (S ⬝ (Y3 ⬝ (B1_0 ⬝ Y3))) ⬝ (Y3 ⬝ (B1_0 ⬝ Y3) ⬝ (S ⬝ (Y3 ⬝ (B1_0 ⬝ Y3)))),
           Y3 ⬝ (B1_0 ⬝ Y3) ⬝ (S ⬝ (Y3 ⬝ (B1_0 ⬝ Y3))) ⬝ (S ⬝ (S ⬝ (Y3 ⬝ (B1_0 ⬝ Y3))) ⬝ (Y3 ⬝ (B1_0 ⬝ Y3) ⬝ (S ⬝ (Y3 ⬝ (B1_0 ⬝ Y3)))))] ++
          R4 ++ [B1_0 ⬝ Y2 ⬝ Y3, S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2)),
                 W2 ⬝ (S ⬝ W2) ⬝ (S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2)))] ++ R2 ++ [a2 ⬝ (S ⬝ a2) ⬝ Y2] ++ R1,
          ?_, hhd_all, ?_⟩
  · have h4' : orb (m + 1 + 8) (apps (S ⬝ a1 ⬝ b1 ⬝ Y3) L3) = _ := h4
    rw [show 3 * m + 28 = (2 * m + 19) + (m + 1 + 8) by omega, orb_add, hmid3, h4']
    simp only [Y3, L3, L2, L1, stageTerm1, AB1, a2, a1, b1, a, b, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · unfold IsDelta
    have e1 : 3 * m + 27 + 1 = (2 * m + 19) + (m + 1 + 8) := by omega
    have e2 : 3 * m + 27 = (2 * m + 19) + (m + 1 + 7) := by omega
    conv => lhs; rw [e1, orb_add (2 * m + 19) (m + 1 + 8), hmid3]
    conv => rhs; rw [e2, orb_add (2 * m + 19) (m + 1 + 7), hmid3]
    show spineLen (orb (m + 1 + 8) (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y3) L3)) =
         spineLen (orb (m + 1 + 7) (apps (S ⬝ (AB1 (m + 1)).1 ⬝ (AB1 (m + 1)).2 ⬝ Y3) L3)) + 4
    rw [hsp4, hY3_sp]

set_option maxRecDepth 4096 in
theorem bot8_1_init40 : ∃ L₀ : List Term, orb 40 bot8_1 = apps (stageTerm1 0) L₀ := by
  have hchk : ((headArgs (orb 40 bot8_1)).1 == S &&
      (headArgs (orb 40 bot8_1)).2.take 3 == [A1_0, B1_0, S ⬝ (S ⬝ A1_0 ⬝ B1_0)]) = true := by
    decide
  have happ := apps_headArgs (orb 40 bot8_1)
  generalize headArgs (orb 40 bot8_1) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 = [A1_0, B1_0, S ⬝ (S ⬝ A1_0 ⬝ B1_0)] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 = [A1_0, B1_0, S ⬝ (S ⬝ A1_0 ⬝ B1_0)] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep1 : Nat → Nat
  | 0 => 40
  | m + 1 => stageStep1 m + (3 * m + 28)

theorem bot8_1_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep1 m) bot8_1 = apps (stageTerm1 m) L
  | 0 => bot8_1_init40
  | m + 1 => by
    rcases bot8_1_stage_orbit m with ⟨L, hL⟩
    rcases bot8_1_stage_step m L with ⟨R, hR, _, _⟩
    exact ⟨R ++ L, by rw [stageStep1, orb_add, hL]; exact hR⟩

def marker1 (m : Nat) : Nat := stageStep1 m + (3 * m + 27)

theorem bot8_1_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_1 := by
  apply not_epd_of_delta_markers bot8_1 4 (by omega) marker1
  · intro m
    have hge : ∀ k, k ≤ stageStep1 k := fun k => by
      induction k with
      | zero => simp [stageStep1]
      | succ j ih => simp only [stageStep1]; omega
    exact Nat.le_trans (hge m) (by simp only [marker1]; omega)
  · intro m
    rcases bot8_1_stage_orbit m with ⟨L, hL⟩
    rcases bot8_1_stage_step m L with ⟨_, _, _, hsp⟩
    unfold IsDelta at hsp ⊢
    rw [show marker1 m + 1 = stageStep1 m + (3 * m + 27 + 1) by simp only [marker1]; omega,
        show marker1 m = stageStep1 m + (3 * m + 27) from rfl,
        orb_add (stageStep1 m) (3 * m + 27 + 1), orb_add (stageStep1 m) (3 * m + 27), hL]
    exact hsp
  · intro m j hj1 hjlt hsp
    have hpos : marker1 m + j = stageStep1 (m + 1) + (j - 1) := by
      simp only [marker1, stageStep1]; omega
    have hlt' : j - 1 < 3 * (m + 1) + 27 := by
      simp only [marker1, stageStep1] at hjlt; omega
    rcases bot8_1_stage_orbit (m + 1) with ⟨L, hL⟩
    rcases bot8_1_stage_step (m + 1) L with ⟨_, _, hd, _⟩
    have hdj := hd (j - 1) hlt'
    unfold IsDelta at hsp
    rw [hpos, show stageStep1 (m + 1) + (j - 1) + 1 = stageStep1 (m + 1) + (j - 1 + 1) by omega,
        orb_add (stageStep1 (m + 1)) (j - 1 + 1), orb_add (stageStep1 (m + 1)) (j - 1), hL] at hsp
    omega
  · intro G
    refine ⟨G, Nat.le_refl G, ?_⟩
    simp only [marker1, stageStep1]; omega

/-- Exact frozen-tail embedding `orb 6 bot8_2 = apps bot8_1 [S ⬝ bot8_1, (S ⬝ bot8_1) ⬝ (S ⬝ bot8_1)]`,
yielding `bot8_2_not_eventually_periodic` as an immediate corollary of `bot8_1_not_eventually_periodic`! -/
theorem bot8_2_embeds_bot8_1 : ∃ a b : Term, PureS a ∧ PureS b ∧ orb 6 bot8_2 = apps bot8_1 [a, b] := by
  have h1P : PureS bot8_1 :=
    .app (.app (.app (.app .S .S) .S) (.app .S (.app (.app .S .S) .S))) .S
  exact ⟨S ⬝ bot8_1, (S ⬝ bot8_1) ⬝ (S ⬝ bot8_1), .app .S h1P, .app (.app .S h1P) (.app .S h1P), rfl⟩

theorem bot8_2_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_2 := by
  obtain ⟨a, b, ha, hb, heq⟩ := bot8_2_embeds_bot8_1
  have h1P : PureS bot8_1 :=
    .app (.app (.app (.app .S .S) .S) (.app .S (.app (.app .S .S) .S))) .S
  have h1_36 : fold bot8_1 = 36 := by decide +kernel
  refine not_epd_of_frozen_embed h1P h1_36 ?_ heq bot8_1_not_eventually_periodic
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

/-! ## Section 3: `bot8_4 := S S S (S S) (S S) S` (Stage Gap `6 * m + 20`, Unique `[2, 1]`) -/

def A4 : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
def P4 : Term := S ⬝ S ⬝ A4 ⬝ S
def X4_0 : Term := S ⬝ P4 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4)

def iterP4 : Nat → Term → Term
  | 0, x => x
  | k + 1, x => P4 ⬝ iterP4 k x

def stageTerm4 (m : Nat) : Term :=
  S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ iterP4 (m + 1) X4_0)

/-- 3-step peel of one `P4` layer: `apps (P4 ⬝ X ⬝ Y) L → apps X (Y :: (A4 ⬝ S ⬝ X ⬝ Y) :: L)`
with exact deltas `[-1, -1, spineLen X - 1]` (never `Δ = 1` or `Δ = 2` when `spineLen X = 4`!). -/
theorem bot8_4_peel3 (X Y : Term) (L : List Term) (hX : spineLen X = 4) :
    let u := apps (P4 ⬝ X ⬝ Y) L
    orb 3 u = apps X (Y :: (A4 ⬝ S ⬝ X ⬝ Y) :: L) ∧
    (∀ i, i < 3 → ¬ IsDelta u 1 i ∧ ¬ IsDelta u 2 i) := by
  intro u
  have h0 : orb 0 u = apps (S ⬝ S ⬝ A4 ⬝ S) (X :: Y :: L) := rfl
  have h1 : orb 1 u = apps (S ⬝ S ⬝ (A4 ⬝ S) ⬝ X) (Y :: L) := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ X ⬝ (A4 ⬝ S ⬝ X) ⬝ Y) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps X (Y :: (A4 ⬝ S ⬝ X ⬝ Y) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have s3 : spineLen (orb 3 u) = 6 + L.length := by rw [h3, spineLen_apps_add, hX]; simp only [List.length_cons]; omega
  refine ⟨h3, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    (unfold IsDelta; simp only [Nat.reduceAdd]; constructor <;> (intro h; omega))

/-- Unwinding `k` layers of `P4` onto `P4 ⬝ X4_0` (`3 * k` steps, zero `Δ ∈ {1, 2}` steps!). -/
theorem bot8_4_unwind : ∀ (k : Nat) (Y : Term) (L : List Term),
    let u := apps (iterP4 k (P4 ⬝ X4_0) ⬝ Y) L
    ∃ R : List Term,
      orb (3 * k) u = apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Y) (R ++ L) ∧
      (∀ i, i < 3 * k → ¬ IsDelta u 1 i ∧ ¬ IsDelta u 2 i)
  | 0, Y, L => ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, Y, L => by
    intro u
    have hsp : spineLen (iterP4 k (P4 ⬝ X4_0)) = 4 := by
      cases k with
      | zero => rfl
      | succ _ => rfl
    obtain ⟨h3, hd3⟩ := bot8_4_peel3 (iterP4 k (P4 ⬝ X4_0)) Y L hsp
    let L1 := (A4 ⬝ S ⬝ iterP4 k (P4 ⬝ X4_0) ⬝ Y) :: L
    have h3' : orb 3 u = apps (iterP4 k (P4 ⬝ X4_0) ⬝ Y) L1 := h3
    obtain ⟨R, hrest, hdrest⟩ := bot8_4_unwind k Y L1
    refine ⟨R ++ [A4 ⬝ S ⬝ iterP4 k (P4 ⬝ X4_0) ⬝ Y], ?_, ?_⟩
    · rw [show 3 * (k + 1) = 3 + 3 * k by omega, orb_add 3 (3 * k), h3', hrest]
      simp only [L1, List.append_assoc, List.cons_append, List.nil_append]
    · intro i hi
      rcases Nat.lt_or_ge i 3 with hlt | hge
      · exact hd3 i hlt
      · have h1 : orb i u = orb (i - 3) (apps (iterP4 k (P4 ⬝ X4_0) ⬝ Y) L1) := by
          conv => lhs; rw [show i = 3 + (i - 3) by omega]
          rw [orb_add 3 (i - 3), h3']
        have h2 : orb (i + 1) u = orb ((i - 3) + 1) (apps (iterP4 k (P4 ⬝ X4_0) ⬝ Y) L1) := by
          conv => lhs; rw [show i + 1 = 3 + ((i - 3) + 1) by omega]
          rw [orb_add 3 ((i - 3) + 1), h3']
        have hsub := hdrest (i - 3) (by omega)
        unfold IsDelta at hsub ⊢
        rw [h1, h2]
        exact hsub

/-- Universal 7-step macro for `S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z`:
reaches `apps Z (S (S S S) P4 Z :: (A4 S Z (S (S S S) P4 Z)) :: R ++ L)` in 7 steps, with exact
deltas `[-1, -1, +1, +2, -1, -1, spineLen Z - 1]`! -/
theorem bot8_4_macro7 (Z : Term) (L : List Term) :
    let u := apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z) L
    let W := S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z
    let R := [W, A4 ⬝ S ⬝ Z ⬝ W, A4 ⬝ S ⬝ X4_0 ⬝ Z]
    orb 7 u = apps Z (R ++ L) ∧
    (∀ i, i < 6 → (IsDelta u 1 i ↔ i = 2) ∧ (IsDelta u 2 i ↔ i = 3)) ∧
    spineLen (orb 7 u) + 1 = spineLen (orb 6 u) + spineLen Z := by
  intro u W R
  have h0 : orb 0 u = apps (S ⬝ S ⬝ A4 ⬝ S) (X4_0 :: Z :: L) := rfl
  have h1 : orb 1 u = apps (S ⬝ S ⬝ (A4 ⬝ S) ⬝ X4_0) (Z :: L) := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ X4_0 ⬝ (A4 ⬝ S ⬝ X4_0) ⬝ Z) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ P4 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4) ⬝ Z) ((A4 ⬝ S ⬝ X4_0 ⬝ Z) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ A4 ⬝ S) (Z :: W :: (A4 ⬝ S ⬝ X4_0 ⬝ Z) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ S ⬝ (A4 ⬝ S) ⬝ Z) (W :: (A4 ⬝ S ⬝ X4_0 ⬝ Z) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ Z ⬝ (A4 ⬝ S ⬝ Z) ⬝ W) ((A4 ⬝ S ⬝ X4_0 ⬝ Z) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have h7 : orb 7 u = apps Z (R ++ L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have s3 : spineLen (orb 3 u) = 4 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 5 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s6 : spineLen (orb 6 u) = 4 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s7 : spineLen (orb 7 u) = spineLen Z + 3 + L.length := by
    rw [h7, spineLen_apps_add]; simp only [R, List.length_append, List.length_cons, List.length_nil]; omega
  refine ⟨h7, fun i hi => ?_, by omega⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold IsDelta; simp only [Nat.reduceAdd, s0, s1, s2, s3, s4, s5, s6]; exact ⟨⟨fun h => by first | exact True.intro | omega, fun h => by first | exact True.intro | omega⟩, ⟨fun h => by first | exact True.intro | omega, fun h => by first | exact True.intro | omega⟩⟩)

/-- 3-step bridge in `bot8_4`: `apps (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Y) L` reaches
`apps (Y ⬝ (P4 ⬝ Y)) ((S ⬝ Y ⬝ (P4 ⬝ Y)) :: L)` with exact deltas `[+1, -1, spineLen Y - 1]`. -/
theorem bot8_4_bridge3 (Y : Term) (L : List Term) (hY : spineLen Y = 4) :
    let u := apps (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Y) L
    orb 3 u = apps (Y ⬝ (P4 ⬝ Y)) ((S ⬝ Y ⬝ (P4 ⬝ Y)) :: L) ∧
    (∀ i, i < 3 → (IsDelta u 1 i ↔ i = 0) ∧ ¬ IsDelta u 2 i) := by
  intro u
  have h0 : orb 0 u = apps (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Y) L := rfl
  have h1 : orb 1 u = apps (S ⬝ S ⬝ S ⬝ Y) ((P4 ⬝ Y) :: L) := by rw [orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ Y ⬝ (S ⬝ Y) ⬝ (P4 ⬝ Y)) L := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (Y ⬝ (P4 ⬝ Y)) ((S ⬝ Y ⬝ (P4 ⬝ Y)) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 3 + L.length := by rw [h2, spineLen_apps_add]; rfl
  have s3 : spineLen (orb 3 u) = 6 + L.length := by
    rw [h3, spineLen_apps_add]; simp only [List.length_cons]
    show spineLen Y + 1 + (L.length + 1) = 6 + L.length; omega
  refine ⟨h3, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    (unfold IsDelta; simp only [Nat.reduceAdd, s0, s1, s2, s3]; exact ⟨⟨fun h => by first | exact True.intro | omega, fun h => by first | exact True.intro | omega⟩, fun h => by omega⟩)

theorem iterP4_succ_eq : ∀ k : Nat, iterP4 (k + 1) X4_0 = iterP4 k (P4 ⬝ X4_0)
  | 0 => rfl
  | k + 1 => by show P4 ⬝ iterP4 (k + 1) X4_0 = P4 ⬝ iterP4 k (P4 ⬝ X4_0); rw [iterP4_succ_eq k]

/-- Exact stage transition for `bot8_4`: stage `m` takes `6 * m + 20` steps, and
`IsDelta u 2 i ∧ IsDelta u 1 (i + 1)` holds at `i = 6` and NOWHERE ELSE in `[0, 6 * m + 20)`! -/
theorem bot8_4_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm4 m) L
    ∃ R : List Term,
      orb (6 * m + 20) u = apps (stageTerm4 (m + 1)) (R ++ L) ∧
      (∀ i, i < 6 * m + 20 →
        (IsDelta u 1 i ↔ i = 2 ∨ i = 7 ∨ i = 12 + 3 * m) ∧
        (IsDelta u 2 i ↔ i = 3 ∨ i = 6 ∨ i = 13 + 3 * m)) := by
  intro u
  let Y := iterP4 (m + 1) X4_0
  let Z1 := S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Y
  have hY_sp : spineLen Y = 4 := rfl
  obtain ⟨h7, hd7, hsp7⟩ := bot8_4_macro7 Z1 L
  let L7 := [S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z1, A4 ⬝ S ⬝ Z1 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z1), A4 ⬝ S ⬝ X4_0 ⬝ Z1] ++ L
  have h7' : orb 7 u = apps Z1 L7 := h7
  obtain ⟨hb3, hdb3⟩ := bot8_4_bridge3 Y L7 hY_sp
  let L10 := (S ⬝ Y ⬝ (P4 ⬝ Y)) :: L7
  have h10 : orb 10 u = apps (iterP4 m (P4 ⬝ X4_0) ⬝ (P4 ⬝ Y)) L10 := by
    rw [show (10 : Nat) = 7 + 3 from rfl, orb_add 7 3, h7', hb3, ← iterP4_succ_eq m]
  obtain ⟨R3, h3, hd3⟩ := bot8_4_unwind m (P4 ⬝ Y) L10
  let L10m := R3 ++ L10
  have h10m : orb (10 + 3 * m) u = apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ (P4 ⬝ Y)) L10m := by
    rw [orb_add 10 (3 * m), h10]; exact h3
  let Z2 := P4 ⬝ Y
  obtain ⟨h7b, hd7b, hsp7b⟩ := bot8_4_macro7 Z2 L10m
  let W2 := S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z2
  let L17m' := [A4 ⬝ S ⬝ Z2 ⬝ W2, A4 ⬝ S ⬝ X4_0 ⬝ Z2] ++ L10m
  have h17m : orb (17 + 3 * m) u = apps (iterP4 (m + 1) (P4 ⬝ X4_0) ⬝ W2) L17m' := by
    rw [show 17 + 3 * m = (10 + 3 * m) + 7 by omega, orb_add (10 + 3 * m) 7, h10m, h7b]
    have hZ2_eq : Z2 = iterP4 (m + 1) (P4 ⬝ X4_0) := by
      show P4 ⬝ iterP4 (m + 1) X4_0 = P4 ⬝ iterP4 m (P4 ⬝ X4_0)
      rw [iterP4_succ_eq m]
    rw [← hZ2_eq]; rfl
  obtain ⟨R5, h5, hd5⟩ := bot8_4_unwind (m + 1) W2 L17m'
  refine ⟨R5 ++ [A4 ⬝ S ⬝ Z2 ⬝ W2, A4 ⬝ S ⬝ X4_0 ⬝ Z2] ++ R3 ++
          [S ⬝ Y ⬝ (P4 ⬝ Y), S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z1, A4 ⬝ S ⬝ Z1 ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ Z1), A4 ⬝ S ⬝ X4_0 ⬝ Z1],
          ?_, ?_⟩
  · rw [show 6 * m + 20 = (17 + 3 * m) + 3 * (m + 1) by omega, orb_add (17 + 3 * m) (3 * (m + 1)), h17m, h5]
    simp only [L17m', L10m, L10, L7, stageTerm4, W2, Z2, Y, iterP4, List.append_assoc, List.cons_append, List.nil_append]
  · intro i hi
    rcases Nat.lt_or_ge i 6 with hlt6 | hge6
    · have h := hd7 i hlt6
      exact ⟨⟨fun h1 => Or.inl (h.1.mp h1), fun h1 => h.1.mpr (by omega)⟩,
             ⟨fun h2 => Or.inl (h.2.mp h2), fun h2 => h.2.mpr (by omega)⟩⟩
    · rcases Nat.eq_or_lt_of_le hge6 with rfl | hgt6
      · have hZ1_sp : spineLen Z1 = 3 := rfl
        unfold IsDelta
        have hsp7' : spineLen (orb 7 u) + 1 = spineLen (orb 6 u) + spineLen Z1 := hsp7
        exact ⟨⟨fun h => by rw [show (6 + 1 : Nat) = 7 from rfl] at h; omega, fun h => by omega⟩,
               ⟨fun _ => Or.inr (Or.inl rfl), fun _ => by rw [show (6 + 1 : Nat) = 7 from rfl]; omega⟩⟩
      · rcases Nat.lt_or_ge i 10 with hlt10 | hge10
        · have h1 : orb i u = orb (i - 7) (apps Z1 L7) := by
            conv => lhs; rw [show i = 7 + (i - 7) by omega]
            rw [orb_add 7 (i - 7), h7']
          have h2 : orb (i + 1) u = orb ((i - 7) + 1) (apps Z1 L7) := by
            conv => lhs; rw [show i + 1 = 7 + ((i - 7) + 1) by omega]
            rw [orb_add 7 ((i - 7) + 1), h7']
          have h := hdb3 (i - 7) (by omega)
          unfold IsDelta at h ⊢; rw [h1, h2]
          exact ⟨⟨fun h1' => Or.inr (Or.inl (by have := h.1.mp h1'; omega)),
                  fun h1' => h.1.mpr (by omega)⟩,
                 ⟨fun h2' => absurd h2' h.2, fun h2' => by omega⟩⟩
        · rcases Nat.lt_or_ge i (10 + 3 * m) with hlt10m | hge10m
          · have h1 : orb i u = orb (i - 10) (apps (iterP4 m (P4 ⬝ X4_0) ⬝ (P4 ⬝ Y)) L10) := by
              conv => lhs; rw [show i = 10 + (i - 10) by omega]
              rw [orb_add 10 (i - 10), h10]
            have h2 : orb (i + 1) u = orb ((i - 10) + 1) (apps (iterP4 m (P4 ⬝ X4_0) ⬝ (P4 ⬝ Y)) L10) := by
              conv => lhs; rw [show i + 1 = 10 + ((i - 10) + 1) by omega]
              rw [orb_add 10 ((i - 10) + 1), h10]
            have hno := hd3 (i - 10) (by omega)
            unfold IsDelta at hno ⊢; rw [h1, h2]
            exact ⟨⟨fun h => absurd h hno.1, fun h => by omega⟩, ⟨fun h => absurd h hno.2, fun h => by omega⟩⟩
          · rcases Nat.lt_or_ge i (16 + 3 * m) with hlt16m | hge16m
            · have h1 : orb i u = orb (i - (10 + 3 * m)) (apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z2) L10m) := by
                conv => lhs; rw [show i = (10 + 3 * m) + (i - (10 + 3 * m)) by omega]
                rw [orb_add (10 + 3 * m) (i - (10 + 3 * m)), h10m]
              have h2 : orb (i + 1) u = orb ((i - (10 + 3 * m)) + 1) (apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z2) L10m) := by
                conv => lhs; rw [show i + 1 = (10 + 3 * m) + ((i - (10 + 3 * m)) + 1) by omega]
                rw [orb_add (10 + 3 * m) ((i - (10 + 3 * m)) + 1), h10m]
              have h := hd7b (i - (10 + 3 * m)) (by omega)
              unfold IsDelta at h ⊢; rw [h1, h2]
              exact ⟨⟨fun h1' => Or.inr (Or.inr (by have := h.1.mp h1'; omega)),
                      fun h1' => h.1.mpr (by omega)⟩,
                     ⟨fun h2' => Or.inr (Or.inr (by have := h.2.mp h2'; omega)),
                      fun h2' => h.2.mpr (by omega)⟩⟩
            · rcases Nat.eq_or_lt_of_le hge16m with rfl | hgt16m
              · have h1 : orb (16 + 3 * m) u = orb 6 (apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z2) L10m) := by
                  conv => lhs; rw [show 16 + 3 * m = (10 + 3 * m) + 6 by omega]
                  rw [orb_add (10 + 3 * m) 6, h10m]
                have h2 : orb (16 + 3 * m + 1) u = orb 7 (apps (S ⬝ S ⬝ A4 ⬝ S ⬝ X4_0 ⬝ Z2) L10m) := by
                  conv => lhs; rw [show 16 + 3 * m + 1 = (10 + 3 * m) + 7 by omega]
                  rw [orb_add (10 + 3 * m) 7, h10m]
                have hZ2_sp : spineLen Z2 = 4 := rfl
                unfold IsDelta; rw [h1, h2]
                exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
              · have h1 : orb i u = orb (i - (17 + 3 * m)) (apps (iterP4 (m + 1) (P4 ⬝ X4_0) ⬝ W2) L17m') := by
                  conv => lhs; rw [show i = (17 + 3 * m) + (i - (17 + 3 * m)) by omega]
                  rw [orb_add (17 + 3 * m) (i - (17 + 3 * m)), h17m]
                have h2 : orb (i + 1) u = orb ((i - (17 + 3 * m)) + 1) (apps (iterP4 (m + 1) (P4 ⬝ X4_0) ⬝ W2) L17m') := by
                  conv => lhs; rw [show i + 1 = (17 + 3 * m) + ((i - (17 + 3 * m)) + 1) by omega]
                  rw [orb_add (17 + 3 * m) ((i - (17 + 3 * m)) + 1), h17m]
                have hno := hd5 (i - (17 + 3 * m)) (by omega)
                unfold IsDelta at hno ⊢; rw [h1, h2]
                exact ⟨⟨fun h => absurd h hno.1, fun h => by omega⟩, ⟨fun h => absurd h hno.2, fun h => by omega⟩⟩

set_option maxRecDepth 4096 in
theorem bot8_4_init19 : ∃ L₀ : List Term, orb 19 bot8_4 = apps (stageTerm4 0) L₀ := by
  have hchk : ((headArgs (orb 19 bot8_4)).1 == S &&
      (headArgs (orb 19 bot8_4)).2.take 5 ==
        [S, A4, S, X4_0, S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ iterP4 1 X4_0]) = true := by decide
  have happ := apps_headArgs (orb 19 bot8_4)
  generalize headArgs (orb 19 bot8_4) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 5 = [S, A4, S, X4_0, S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ iterP4 1 X4_0] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 5, ?_⟩
  have hsplit : p.2 = [S, A4, S, X4_0, S ⬝ (S ⬝ S ⬝ S) ⬝ P4 ⬝ iterP4 1 X4_0] ++ p.2.drop 5 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep4 : Nat → Nat
  | 0 => 19
  | m + 1 => stageStep4 m + (6 * m + 20)

theorem bot8_4_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep4 m) bot8_4 = apps (stageTerm4 m) L
  | 0 => bot8_4_init19
  | m + 1 => by
    rcases bot8_4_stage_orbit m with ⟨L, hL⟩
    rcases bot8_4_stage_step m L with ⟨R, hR, _⟩
    exact ⟨R ++ L, by rw [stageStep4, orb_add, hL]; exact hR⟩

theorem bot8_4_deltas_in_stage (m i : Nat) (hi : i < 6 * m + 20) :
    (IsDelta bot8_4 1 (stageStep4 m + i) ↔ i = 2 ∨ i = 7 ∨ i = 12 + 3 * m) ∧
    (IsDelta bot8_4 2 (stageStep4 m + i) ↔ i = 3 ∨ i = 6 ∨ i = 13 + 3 * m) := by
  rcases bot8_4_stage_orbit m with ⟨L, hL⟩
  rcases bot8_4_stage_step m L with ⟨_, _, hd⟩
  have hdi := hd i hi
  have h1 : orb (stageStep4 m + i) bot8_4 = orb i (apps (stageTerm4 m) L) := by rw [orb_add, hL]
  have h2 : orb (stageStep4 m + i + 1) bot8_4 = orb (i + 1) (apps (stageTerm4 m) L) := by
    rw [show stageStep4 m + i + 1 = stageStep4 m + (i + 1) by omega, orb_add, hL]
  unfold IsDelta at hdi ⊢
  rw [h1, h2]
  exact hdi

def marker4 (m : Nat) : Nat := stageStep4 m + 6

theorem bot8_4_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_4 := by
  apply not_epd_of_pair_markers bot8_4 2 1 1 (by omega) (by omega) marker4
  · intro m
    have hge : ∀ k, k ≤ stageStep4 k := fun k => by
      induction k with
      | zero => simp [stageStep4]
      | succ j ih => simp only [stageStep4]; omega
    exact Nat.le_trans (hge m) (by simp only [marker4]; omega)
  · intro m
    refine ⟨(bot8_4_deltas_in_stage m 6 (by omega)).2.mpr (Or.inr (Or.inl rfl)), ?_⟩
    have heq : marker4 m + 1 = stageStep4 m + 7 := rfl
    rw [heq]
    exact (bot8_4_deltas_in_stage m 7 (by omega)).1.mpr (Or.inr (Or.inl rfl))
  · intro m j hj1 hjlt ⟨h1, h2⟩
    rcases Nat.lt_or_ge (6 + j) (6 * m + 20) with hlt | hge
    · have hp1 : marker4 m + j = stageStep4 m + (6 + j) := by simp only [marker4]; omega
      rw [hp1] at h1
      have hi1 := (bot8_4_deltas_in_stage m (6 + j) hlt).2.mp h1
      have hp2 : marker4 m + j + 1 = stageStep4 m + (7 + j) := by simp only [marker4]; omega
      rcases Nat.lt_or_ge (7 + j) (6 * m + 20) with hlt2 | hge2
      · rw [hp2] at h2
        have hi2 := (bot8_4_deltas_in_stage m (7 + j) hlt2).1.mp h2
        omega
      · omega
    · have hp1 : marker4 m + j = stageStep4 (m + 1) + (6 + j - (6 * m + 20)) := by
        simp only [marker4, stageStep4]; omega
      have hlt' : 6 + j - (6 * m + 20) < 6 := by simp only [marker4, stageStep4] at hjlt; omega
      rw [hp1] at h1
      have hi1 := (bot8_4_deltas_in_stage (m + 1) (6 + j - (6 * m + 20)) (by omega)).2.mp h1
      have hp2 : marker4 m + j + 1 = stageStep4 (m + 1) + (7 + j - (6 * m + 20)) := by
        simp only [marker4, stageStep4]; omega
      rw [hp2] at h2
      have hi2 := (bot8_4_deltas_in_stage (m + 1) (7 + j - (6 * m + 20)) (by omega)).1.mp h2
      omega
  · intro G
    refine ⟨G, Nat.le_refl G, ?_⟩
    simp only [marker4, stageStep4]; omega

/-! ## Section 4: `bot8_7 := S S S (S (S S)) S S` (Stage Gap `2 * m + 29`, `Δ = +3`) -/

def K7 : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) ⬝ S)
def U7 : Term := S ⬝ K7
def B7_0 : Term := U7 ⬝ (S ⬝ U7)
def C7_0 : Term := S ⬝ (S ⬝ (S ⬝ U7) ⬝ B7_0)

def C7 : Nat → Term
  | 0 => C7_0
  | m + 1 => S ⬝ (C7 m ⬝ (B7_0 ⬝ C7 m))

def stageTerm7 (m : Nat) : Term :=
  let cm := C7 m
  let bm1 := B7_0 ⬝ cm
  let cm1 := S ⬝ (cm ⬝ bm1)
  let bm2 := B7_0 ⬝ cm1
  let cm2 := S ⬝ (cm1 ⬝ bm2)
  S ⬝ (cm ⬝ bm1) ⬝ bm2 ⬝ cm2

/-- Universal 13-step macro for `C7_0 ⬝ X ⬝ Y`: runs in 13 steps to `apps Y (B7_0 ⬝ Y :: ...)`
with `DeltaLe2` on the first 12 steps and final delta `= spineLen Y`! -/
theorem bot8_7_C0_step (X Y : Term) (L : List Term) :
    let u := apps (C7_0 ⬝ X ⬝ Y) L
    let W := Y ⬝ (B7_0 ⬝ Y)
    ∃ R : List Term,
      orb 13 u = apps Y (B7_0 ⬝ Y :: W ⬝ (S ⬝ W) :: S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)) :: R ++ L) ∧
      DeltaLe2 u 12 ∧
      spineLen (orb 13 u) = spineLen (orb 12 u) + spineLen Y := by
  intro u W
  let P := X ⬝ Y
  let BY := B7_0 ⬝ Y
  let J7 := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)
  let Q1 := S ⬝ (S ⬝ S) ⬝ (S ⬝ J7 ⬝ S) ⬝ W
  have h0 : orb 0 u = apps (S ⬝ (S ⬝ (S ⬝ U7) ⬝ B7_0) ⬝ X ⬝ Y) L := rfl
  have h1 : orb 1 u = apps (S ⬝ (S ⬝ U7) ⬝ B7_0 ⬝ Y) (P :: L) := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ U7 ⬝ Y ⬝ BY) (P :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]
  have h3 : orb 3 u = apps (S ⬝ K7 ⬝ BY ⬝ W) (P :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ J7 ⬝ S)) (W :: (BY ⬝ W) :: P :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ (S ⬝ J7 ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ J7 ⬝ S)) ⬝ W) ((BY ⬝ W) :: P :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ J7 ⬝ S ⬝ W) (Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have h7 : orb 7 u = apps (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ W ⬝ (S ⬝ W)) (Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]
  have h8 : orb 8 u = apps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ W)) ((W ⬝ (S ⬝ W)) :: Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add 7 1, h7, orb_S_apps]; rfl
  have h9 : orb 9 u = apps (S ⬝ (S ⬝ S) ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ W))) ((W ⬝ (S ⬝ W)) :: Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add 8 1, h8, orb_S_apps]
  have h10 : orb 10 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ W)) ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W)))) ((W ⬝ (S ⬝ W)) :: Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add 9 1, h9, orb_S_apps]
  have h11 : orb 11 u = apps (S ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W))) ⬝ (S ⬝ (S ⬝ W) ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W)))) ⬝ (W ⬝ (S ⬝ W))) (Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (11 : Nat) = 10 + 1 from rfl, orb_add 10 1, h10, orb_S_apps]; rfl
  let Q2 := S ⬝ (S ⬝ W) ⬝ (S ⬝ W ⬝ (S ⬝ (S ⬝ W))) ⬝ (W ⬝ (S ⬝ W))
  have h12 : orb 12 u = apps (S ⬝ W ⬝ (S ⬝ (S ⬝ W)) ⬝ (W ⬝ (S ⬝ W))) (Q2 :: Q1 :: (BY ⬝ W) :: P :: L) := by
    rw [show (12 : Nat) = 11 + 1 from rfl, orb_add 11 1, h11, orb_S_apps]; rfl
  have h13 : orb 13 u = apps Y (BY :: W ⬝ (S ⬝ W) :: S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)) :: [Q2, Q1, BY ⬝ W, P] ++ L) := by
    rw [show (13 : Nat) = 12 + 1 from rfl, orb_add 12 1, h12, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s3 : spineLen (orb 3 u) = 4 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 5 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s6 : spineLen (orb 6 u) = 6 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s7 : spineLen (orb 7 u) = 6 + L.length := by rw [h7, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s8 : spineLen (orb 8 u) = 7 + L.length := by rw [h8, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s9 : spineLen (orb 9 u) = 7 + L.length := by rw [h9, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s10 : spineLen (orb 10 u) = 7 + L.length := by rw [h10, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s11 : spineLen (orb 11 u) = 6 + L.length := by rw [h11, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s12 : spineLen (orb 12 u) = 7 + L.length := by rw [h12, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s13 : spineLen (orb 13 u) = spineLen Y + 7 + L.length := by
    rw [h13, spineLen_apps_add]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  refine ⟨[Q2, Q1, BY ⬝ W, P], h13, ?_, by omega⟩
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)

/-- Unwinding `C7 m ⬝ X ⬝ Y` in `m + 13` steps: `DeltaLe2` on the first `m + 12` steps, and
final delta `= spineLen Y`! -/
theorem bot8_7_C_step : ∀ (m : Nat) (X Y : Term) (L : List Term),
    let u := apps (C7 m ⬝ X ⬝ Y) L
    let W := Y ⬝ (B7_0 ⬝ Y)
    ∃ R : List Term,
      orb (m + 13) u = apps Y (B7_0 ⬝ Y :: W ⬝ (S ⬝ W) :: S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W)) :: R ++ L) ∧
      DeltaLe2 u (m + 12) ∧
      spineLen (orb (m + 13) u) = spineLen (orb (m + 12) u) + spineLen Y
  | 0, X, Y, L => bot8_7_C0_step X Y L
  | m + 1, X, Y, L => by
    intro u W
    have h1 : orb 1 u = apps (C7 m ⬝ (B7_0 ⬝ C7 m) ⬝ Y) ((X ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ (C7 m ⬝ (B7_0 ⬝ C7 m)) ⬝ X ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hspC : spineLen (C7 m) = 1 := by cases m <;> rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]
      show spineLen (C7 m) + 1 + 1 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, hrest, hdrest, hsprest⟩ := bot8_7_C_step m (B7_0 ⬝ C7 m) Y ((X ⬝ Y) :: L)
    refine ⟨R ++ [X ⬝ Y], ?_, ?_, ?_⟩
    · rw [show m + 1 + 13 = 1 + (m + 13) by omega, orb_add 1 (m + 13), h1, hrest]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [show m + 1 + 12 = (m + 12) + 1 by omega]
      exact deltaLe2_step (by omega) (by rw [h1]; exact hdrest)
    · have e1 : m + 1 + 13 = 1 + (m + 13) := by omega
      have e2 : m + 1 + 12 = 1 + (m + 12) := by omega
      conv => lhs; rw [e1, orb_add 1 (m + 13), h1]
      conv => rhs; rw [e2, orb_add 1 (m + 12), h1]
      exact hsprest

/-- Exact stage transition for `bot8_7`: literally `1 + C7_step(m) + 1 + C7_step(m + 1) = 2 * m + 29`
steps, with `DeltaLe2` on the first `2 * m + 28` steps and a unique `Δ = +3` spike at the end! -/
theorem bot8_7_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm7 m) L
    ∃ R : List Term,
      orb (2 * m + 29) u = apps (stageTerm7 (m + 1)) (R ++ L) ∧
      DeltaLe2 u (2 * m + 28) ∧
      IsDelta u 3 (2 * m + 28) := by
  intro u
  let cm := C7 m
  let bm1 := B7_0 ⬝ cm
  let cm1 := S ⬝ (cm ⬝ bm1)
  let bm2 := B7_0 ⬝ cm1
  let cm2 := S ⬝ (cm1 ⬝ bm2)
  let bm3 := B7_0 ⬝ cm2
  let cm3 := S ⬝ (cm2 ⬝ bm3)
  -- Step 1: `S (cm ⬝ bm1) bm2 cm2 L -> cm ⬝ bm1 ⬝ cm2 ⬝ (bm2 ⬝ cm2) L` (Δ = +1)
  have h1 : orb 1 u = apps (cm ⬝ bm1 ⬝ cm2) ((bm2 ⬝ cm2) :: L) := by
    show orb 1 (apps (S ⬝ (cm ⬝ bm1) ⬝ bm2 ⬝ cm2) L) = _
    rw [orb_S_apps]; rfl
  have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
  have hsp_cm : spineLen cm = 1 := by cases m <;> rfl
  have hs1 : spineLen (orb 1 u) = 4 + L.length := by
    rw [h1, spineLen_apps_add]; simp only [List.length_cons]
    show spineLen cm + 1 + 1 + (L.length + 1) = 4 + L.length; omega
  -- Phase 1: `m + 13` steps via `bot8_7_C_step m bm1 cm2 ((bm2 ⬝ cm2) :: L)` (`spineLen cm2 = 1`)
  obtain ⟨R1, hp1, hdp1, hspp1⟩ := bot8_7_C_step m bm1 cm2 ((bm2 ⬝ cm2) :: L)
  let W1 := cm2 ⬝ bm3
  let L1 : List Term := (S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))) :: (R1 ++ (bm2 ⬝ cm2) :: L)
  have hmid1 : orb (m + 14) u = apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ (W1 ⬝ (S ⬝ W1))) L1 := by
    rw [show m + 14 = 1 + (m + 13) by omega, orb_add 1 (m + 13), h1]; exact hp1
  have hd_p1_full : DeltaLe2 (apps (cm ⬝ bm1 ⬝ cm2) ((bm2 ⬝ cm2) :: L)) (m + 13) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hdp1 i hlt
    · show spineLen (orb (m + 13) (apps (C7 m ⬝ bm1 ⬝ cm2) ((bm2 ⬝ cm2) :: L))) ≤
           spineLen (orb (m + 12) (apps (C7 m ⬝ bm1 ⬝ cm2) ((bm2 ⬝ cm2) :: L))) + 2
      rw [hspp1]; show spineLen (orb (m + 12) _) + 1 ≤ _; omega
  have hd_mid1 : DeltaLe2 u (m + 14) := by
    rw [show m + 14 = (m + 13) + 1 by omega]
    exact deltaLe2_step (by omega) (by rw [h1]; exact hd_p1_full)
  let v1 := apps (S ⬝ (cm1 ⬝ bm2) ⬝ bm3 ⬝ (W1 ⬝ (S ⬝ W1))) L1
  have h2 : orb 1 v1 = apps (cm1 ⬝ bm2 ⬝ (W1 ⬝ (S ⬝ W1))) ((bm3 ⬝ (W1 ⬝ (S ⬝ W1))) :: L1) := by
    rw [orb_S_apps]; rfl
  have hsv1 : spineLen v1 = 3 + L1.length := by rw [spineLen_apps_add]; rfl
  have hsv1_1 : spineLen (orb 1 v1) = 4 + L1.length := by
    rw [h2, spineLen_apps_add]; simp only [List.length_cons]
    show spineLen cm1 + 1 + 1 + (L1.length + 1) = 4 + L1.length
    have hsc1 : spineLen cm1 = 1 := rfl; omega
  have hmid2 : orb (m + 15) u = apps (C7 (m + 1) ⬝ bm2 ⬝ (W1 ⬝ (S ⬝ W1))) ((bm3 ⬝ (W1 ⬝ (S ⬝ W1))) :: L1) := by
    rw [show m + 15 = (m + 14) + 1 by omega, orb_add (m + 14) 1, hmid1]; exact h2
  have hd_mid2 : DeltaLe2 u (m + 15) := by
    rw [show m + 15 = (m + 14) + 1 by omega]
    refine deltaLe2_add hd_mid1 ?_
    rw [hmid1]
    exact deltaLe2_step (show spineLen (orb 1 v1) ≤ spineLen v1 + 2 by omega) (deltaLe2_zero _)
  let Y2 := W1 ⬝ (S ⬝ W1)
  have hY2_eq : Y2 = stageTerm7 (m + 1) := rfl
  have hY2_sp : spineLen Y2 = 3 := rfl
  obtain ⟨R2, hp2, hdp2, hspp2⟩ := bot8_7_C_step (m + 1) bm2 Y2 ((bm3 ⬝ Y2) :: L1)
  let W2 := Y2 ⬝ (B7_0 ⬝ Y2)
  refine ⟨[B7_0 ⬝ Y2, W2 ⬝ (S ⬝ W2), S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2))] ++ R2 ++
          [bm3 ⬝ Y2, S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))] ++ R1 ++ [bm2 ⬝ cm2], ?_, ?_, ?_⟩
  · rw [show 2 * m + 29 = (m + 15) + (m + 1 + 13) by omega, orb_add (m + 15) (m + 1 + 13), hmid2, hp2]
    conv => lhs; arg 1; rw [hY2_eq]
    simp only [L1, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [show 2 * m + 28 = (m + 15) + (m + 1 + 12) by omega]
    exact deltaLe2_add hd_mid2 (by rw [hmid2]; exact hdp2)
  · unfold IsDelta
    rw [show 2 * m + 28 + 1 = (m + 15) + (m + 1 + 13) by omega,
        show 2 * m + 28 = (m + 15) + (m + 1 + 12) by omega,
        orb_add (m + 15) (m + 1 + 13), orb_add (m + 15) (m + 1 + 12), hmid2, hspp2, hY2_sp]

set_option maxRecDepth 4096 in
theorem bot8_7_init121 : ∃ L₀ : List Term, orb 121 bot8_7 = apps (stageTerm7 0) L₀ := by
  have hchk : ((headArgs (orb 121 bot8_7)).1 == S &&
      (headArgs (orb 121 bot8_7)).2.take 3 ==
        [C7_0 ⬝ (B7_0 ⬝ C7_0), B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0))),
         S ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)) ⬝ (B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)))))]) = true := by
    decide
  have happ := apps_headArgs (orb 121 bot8_7)
  generalize headArgs (orb 121 bot8_7) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 =
      [C7_0 ⬝ (B7_0 ⬝ C7_0), B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0))),
       S ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)) ⬝ (B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)))))] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 =
      [C7_0 ⬝ (B7_0 ⬝ C7_0), B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0))),
       S ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)) ⬝ (B7_0 ⬝ (S ⬝ (C7_0 ⬝ (B7_0 ⬝ C7_0)))))] ++ p.2.drop 3 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep7 : Nat → Nat
  | 0 => 121
  | m + 1 => stageStep7 m + (2 * m + 29)

theorem bot8_7_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep7 m) bot8_7 = apps (stageTerm7 m) L
  | 0 => bot8_7_init121
  | m + 1 => by
    rcases bot8_7_stage_orbit m with ⟨L, hL⟩
    rcases bot8_7_stage_step m L with ⟨R, hR, _, _⟩
    exact ⟨R ++ L, by rw [stageStep7, orb_add, hL]; exact hR⟩

def marker7 (m : Nat) : Nat := stageStep7 m + (2 * m + 28)

theorem bot8_7_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_7 := by
  apply not_epd_of_delta_markers bot8_7 3 (by omega) marker7
  · intro m
    have hge : ∀ k, k ≤ stageStep7 k := fun k => by
      induction k with
      | zero => simp [stageStep7]
      | succ j ih => simp only [stageStep7]; omega
    exact Nat.le_trans (hge m) (by simp only [marker7]; omega)
  · intro m
    rcases bot8_7_stage_orbit m with ⟨L, hL⟩
    rcases bot8_7_stage_step m L with ⟨_, _, _, hsp⟩
    unfold IsDelta at hsp ⊢
    rw [show marker7 m + 1 = stageStep7 m + (2 * m + 28 + 1) by simp only [marker7]; omega,
        show marker7 m = stageStep7 m + (2 * m + 28) from rfl,
        orb_add (stageStep7 m) (2 * m + 28 + 1), orb_add (stageStep7 m) (2 * m + 28), hL]
    exact hsp
  · intro m j hj1 hjlt hsp
    have hpos : marker7 m + j = stageStep7 (m + 1) + (j - 1) := by
      simp only [marker7, stageStep7]; omega
    have hlt' : j - 1 < 2 * (m + 1) + 28 := by
      simp only [marker7, stageStep7] at hjlt; omega
    rcases bot8_7_stage_orbit (m + 1) with ⟨L, hL⟩
    rcases bot8_7_stage_step (m + 1) L with ⟨_, _, hd, _⟩
    have hdj := hd (j - 1) hlt'
    unfold IsDelta at hsp
    rw [hpos, show stageStep7 (m + 1) + (j - 1) + 1 = stageStep7 (m + 1) + (j - 1 + 1) by omega,
        orb_add (stageStep7 (m + 1)) (j - 1 + 1), orb_add (stageStep7 (m + 1)) (j - 1), hL] at hsp
    omega
  · intro G
    refine ⟨G, Nat.le_refl G, ?_⟩
    simp only [marker7, stageStep7]; omega

/-! ## Section 5: `bot8_9 := S (S S) S (S S) S S` (Alternating `29 + 2*m` / `20 + m`, `Δ = +4`) -/

def J9 : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)
def U9 : Term := S ⬝ (J9 ⬝ (S ⬝ J9) ⬝ S)
def A9_0 : Term := S ⬝ U9
def B9_0 : Term := U9 ⬝ (S ⬝ U9)
def X9_0 : Term := S ⬝ (S ⬝ A9_0 ⬝ B9_0)

def ABX9 : Nat → Term × Term × Term
  | 0 => (A9_0, B9_0, X9_0)
  | m + 1 =>
    let p := ABX9 m
    let a' := S ⬝ p.1 ⬝ p.2.1
    let b' := B9_0 ⬝ p.2.2
    let x' := S ⬝ (p.2.2 ⬝ b')
    (a', b', x')

def stageTerm9 (m : Nat) : Term :=
  let p := ABX9 m
  S ⬝ p.1 ⬝ p.2.1 ⬝ p.2.2

/-- Universal 13-step macro for `A9_0 ⬝ X ⬝ Y`: runs in 13 steps to `apps X (Y :: ...)`
with `DeltaLe2` on the first 12 steps and final delta `= spineLen X`! -/
theorem bot8_9_A0_step (X Y : Term) (L : List Term) :
    let u := apps (A9_0 ⬝ X ⬝ Y) L
    let W := X ⬝ Y
    let P9 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))
    ∃ R : List Term,
      orb 13 u = apps X (Y :: P9 :: W ⬝ (S ⬝ W) ⬝ P9 :: R ++ L) ∧
      DeltaLe2 u 12 ∧
      spineLen (orb 13 u) = spineLen (orb 12 u) + spineLen X := by
  intro u W P9
  let SJ := S ⬝ J9 ⬝ S
  let Q1 := S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ SJ ⬝ W
  have h0 : orb 0 u = apps (S ⬝ U9 ⬝ X ⬝ Y) L := rfl
  have h1 : orb 1 u = apps (S ⬝ (J9 ⬝ (S ⬝ J9) ⬝ S) ⬝ Y ⬝ W) L := by
    rw [show (1 : Nat) = 0 + 1 from rfl, orb_add 0 1, h0, orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ J9) ⬝ S) (W :: (Y ⬝ W) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) (S :: SJ :: W :: (Y ⬝ W) :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S) (SJ :: W :: (Y ⬝ W) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S) ⬝ SJ) (W :: (Y ⬝ W) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ SJ ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ SJ) ⬝ W) ((Y ⬝ W) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have h7 : orb 7 u = apps (S ⬝ J9 ⬝ S ⬝ W) (Q1 :: (Y ⬝ W) :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]; rfl
  have h8 : orb 8 u = apps (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ W ⬝ (S ⬝ W)) (Q1 :: (Y ⬝ W) :: L) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add 7 1, h7, orb_S_apps]; rfl
  have h9 : orb 9 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ((S ⬝ W) :: (W ⬝ (S ⬝ W)) :: Q1 :: (Y ⬝ W) :: L) := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add 8 1, h8, orb_S_apps]; rfl
  have h10 : orb 10 u = apps (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ W)) ((W ⬝ (S ⬝ W)) :: Q1 :: (Y ⬝ W) :: L) := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add 9 1, h9, orb_S_apps]; rfl
  have h11 : orb 11 u = apps (S ⬝ (S ⬝ W) ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W)) ⬝ (W ⬝ (S ⬝ W))) (Q1 :: (Y ⬝ W) :: L) := by
    rw [show (11 : Nat) = 10 + 1 from rfl, orb_add 10 1, h10, orb_S_apps]; rfl
  have h12 : orb 12 u = apps (S ⬝ W ⬝ (W ⬝ (S ⬝ W)) ⬝ P9) (Q1 :: (Y ⬝ W) :: L) := by
    rw [show (12 : Nat) = 11 + 1 from rfl, orb_add 11 1, h11, orb_S_apps]
  have h13 : orb 13 u = apps X (Y :: P9 :: W ⬝ (S ⬝ W) ⬝ P9 :: [Q1, Y ⬝ W] ++ L) := by
    rw [show (13 : Nat) = 12 + 1 from rfl, orb_add 12 1, h12, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have s2 : spineLen (orb 2 u) = 5 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s3 : spineLen (orb 3 u) = 7 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 5 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s6 : spineLen (orb 6 u) = 4 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s7 : spineLen (orb 7 u) = 5 + L.length := by rw [h7, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s8 : spineLen (orb 8 u) = 5 + L.length := by rw [h8, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s9 : spineLen (orb 9 u) = 7 + L.length := by rw [h9, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1 + 1) = 7 + L.length; omega
  have s10 : spineLen (orb 10 u) = 6 + L.length := by rw [h10, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s11 : spineLen (orb 11 u) = 5 + L.length := by rw [h11, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s12 : spineLen (orb 12 u) = 5 + L.length := by rw [h12, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s13 : spineLen (orb 13 u) = spineLen X + 5 + L.length := by
    rw [h13, spineLen_apps_add]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  refine ⟨[Q1, Y ⬝ W], h13, ?_, by omega⟩
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
            i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)

/-- Unwinding `S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ Y` in `m + 14` steps (`DeltaLe2` on first `m + 13`
steps, final delta `= spineLen Y`). -/
theorem bot8_9_SA_step : ∀ (m : Nat) (Y : Term) (L : List Term),
    let u := apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ Y) L
    let W := Y ⬝ (B9_0 ⬝ Y)
    let P9 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))
    ∃ R : List Term,
      orb (m + 14) u = apps Y (B9_0 ⬝ Y :: P9 :: W ⬝ (S ⬝ W) ⬝ P9 :: R ++ L) ∧
      DeltaLe2 u (m + 13) ∧
      spineLen (orb (m + 14) u) = spineLen (orb (m + 13) u) + spineLen Y
  | 0, Y, L => by
    intro u W P9
    have h1 : orb 1 u = apps (A9_0 ⬝ Y ⬝ (B9_0 ⬝ Y)) L := by
      show orb 1 (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) L) = _
      rw [orb_S_apps]
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
    obtain ⟨R, h13, hd13, hsp13⟩ := bot8_9_A0_step Y (B9_0 ⬝ Y) L
    have hd13' : DeltaLe2 (orb 1 u) 12 := by rw [h1]; exact hd13
    refine ⟨R, ?_, ?_, ?_⟩
    · show orb (1 + 13) u = _
      rw [orb_add 1 13, h1]; exact h13
    · show DeltaLe2 u (12 + 1)
      exact deltaLe2_step (by omega) hd13'
    · conv => lhs; rw [show (0 + 14 : Nat) = 1 + 13 from rfl, orb_add 1 13, h1]
      conv => rhs; rw [show (0 + 13 : Nat) = 1 + 12 from rfl, orb_add 1 12, h1]
      exact hsp13
  | m + 1, Y, L => by
    intro u W P9
    have h1 : orb 1 u = apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ Y) ((B9_0 ⬝ (ABX9 m).2.2 ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1) ⬝ (B9_0 ⬝ (ABX9 m).2.2) ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, hrest, hdrest, hsprest⟩ := bot8_9_SA_step m Y ((B9_0 ⬝ (ABX9 m).2.2 ⬝ Y) :: L)
    refine ⟨R ++ [B9_0 ⬝ (ABX9 m).2.2 ⬝ Y], ?_, ?_, ?_⟩
    · rw [show m + 1 + 14 = 1 + (m + 14) by omega, orb_add 1 (m + 14), h1, hrest]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [show m + 1 + 13 = (m + 13) + 1 by omega]
      exact deltaLe2_step (by omega) (by rw [h1]; exact hdrest)
    · have e1 : m + 1 + 14 = 1 + (m + 14) := by omega
      have e2 : m + 1 + 13 = 1 + (m + 13) := by omega
      conv => lhs; rw [e1, orb_add 1 (m + 14), h1]
      conv => rhs; rw [e2, orb_add 1 (m + 13), h1]
      exact hsprest

/-- Unwinding `(ABX9 m).2.2 ⬝ X ⬝ Y` in `m + 15` steps (`DeltaLe2` on first `m + 14` steps,
final delta `= spineLen Y`). -/
theorem bot8_9_X_step : ∀ (m : Nat) (X Y : Term) (L : List Term),
    let u := apps ((ABX9 m).2.2 ⬝ X ⬝ Y) L
    let W := Y ⬝ (B9_0 ⬝ Y)
    let P9 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W) ⬝ (W ⬝ (S ⬝ W))
    ∃ R : List Term,
      orb (m + 15) u = apps Y (B9_0 ⬝ Y :: P9 :: W ⬝ (S ⬝ W) ⬝ P9 :: R ++ L) ∧
      DeltaLe2 u (m + 14) ∧
      spineLen (orb (m + 15) u) = spineLen (orb (m + 14) u) + spineLen Y
  | 0, X, Y, L => by
    intro u W P9
    have h1 : orb 1 u = apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) ((X ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ (S ⬝ A9_0 ⬝ B9_0) ⬝ X ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, h14, hd14, hsp14⟩ := bot8_9_SA_step 0 Y ((X ⬝ Y) :: L)
    have hd14' : DeltaLe2 (orb 1 u) 13 := by rw [h1]; exact hd14
    refine ⟨R ++ [X ⬝ Y], ?_, ?_, ?_⟩
    · show orb (1 + 14) u = _
      rw [orb_add 1 14, h1]
      have h14' : orb 14 (apps (S ⬝ A9_0 ⬝ B9_0 ⬝ Y) ((X ⬝ Y) :: L)) = _ := h14
      rw [h14']
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · show DeltaLe2 u (13 + 1)
      exact deltaLe2_step (by omega) hd14'
    · conv => lhs; rw [show (0 + 15 : Nat) = 1 + 14 from rfl, orb_add 1 14, h1]
      conv => rhs; rw [show (0 + 14 : Nat) = 1 + 13 from rfl, orb_add 1 13, h1]
      exact hsp14
  | m + 1, X, Y, L => by
    intro u W P9
    have h1 : orb 1 u = apps ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2) ⬝ Y) ((X ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2)) ⬝ X ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hspX : spineLen (ABX9 m).2.2 = 1 := by cases m <;> rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]
      show spineLen (ABX9 m).2.2 + 1 + 1 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, hrest, hdrest, hsprest⟩ := bot8_9_X_step m (B9_0 ⬝ (ABX9 m).2.2) Y ((X ⬝ Y) :: L)
    refine ⟨R ++ [X ⬝ Y], ?_, ?_, ?_⟩
    · rw [show m + 1 + 15 = 1 + (m + 15) by omega, orb_add 1 (m + 15), h1, hrest]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [show m + 1 + 14 = (m + 14) + 1 by omega]
      exact deltaLe2_step (by omega) (by rw [h1]; exact hdrest)
    · have e1 : m + 1 + 15 = 1 + (m + 15) := by omega
      have e2 : m + 1 + 14 = 1 + (m + 14) := by omega
      conv => lhs; rw [e1, orb_add 1 (m + 15), h1]
      conv => rhs; rw [e2, orb_add 1 (m + 14), h1]
      exact hsprest

theorem abx9_x_eq : ∀ m : Nat, (ABX9 m).2.2 = S ⬝ (ABX9 (m + 1)).1
  | 0 => rfl
  | m + 1 => by
    show S ⬝ ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2)) = S ⬝ (S ⬝ (ABX9 (m + 1)).1 ⬝ (ABX9 (m + 1)).2.1)
    conv => lhs; arg 2; arg 1; rw [abx9_x_eq m]
    rfl

/-- Exact full stage of `bot8_9` (`(2 * m + 29) + (m + 20) = 3 * m + 49` steps):
two `Δ = +4` spikes at offsets `2 * m + 28` and `3 * m + 48`, and `DeltaLe2` everywhere else! -/
theorem bot8_9_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm9 m) L
    ∃ R : List Term,
      orb (3 * m + 49) u = apps (stageTerm9 (m + 1)) (R ++ L) ∧
      DeltaLe2 u (2 * m + 28) ∧
      IsDelta u 4 (2 * m + 28) ∧
      DeltaLe2 (orb (2 * m + 29) u) (m + 19) ∧
      IsDelta u 4 (3 * m + 48) := by
  intro u
  let a := (ABX9 m).1
  let b := (ABX9 m).2.1
  let x := (ABX9 m).2.2
  let a1 := S ⬝ a ⬝ b
  let b1 := B9_0 ⬝ x
  let x1 := S ⬝ (x ⬝ b1)
  obtain ⟨R1, h1, hd1, hsp1⟩ := bot8_9_SA_step m x L
  have hsp_x : spineLen x = 1 := by cases m <;> rfl
  let W1 := x ⬝ b1
  let P1 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W1) ⬝ (W1 ⬝ (S ⬝ W1))
  let L1 : List Term := (W1 ⬝ (S ⬝ W1) ⬝ P1) :: (R1 ++ L)
  have h1' : orb (m + 14) u = apps (x ⬝ b1 ⬝ P1) L1 := h1
  have hd1_full : DeltaLe2 u (m + 14) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd1 i hlt
    · show spineLen (orb (m + 14) (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ x) L)) ≤
           spineLen (orb (m + 13) (apps (S ⬝ (ABX9 m).1 ⬝ (ABX9 m).2.1 ⬝ x) L)) + 2
      rw [hsp1, hsp_x]; omega
  obtain ⟨R2, h2, hd2, hsp2⟩ := bot8_9_X_step m b1 P1 L1
  have hsp_P1 : spineLen P1 = 4 := rfl
  let W2 := P1 ⬝ (B9_0 ⬝ P1)
  let P2 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W2) ⬝ (W2 ⬝ (S ⬝ W2))
  let L2 : List Term := (B9_0 ⬝ P1) :: P2 :: (W2 ⬝ (S ⬝ W2) ⬝ P2) :: (R2 ++ L1)
  have hmid : orb (2 * m + 29) u = apps (S ⬝ (S ⬝ S) ⬝ S ⬝ x1) ((W1 ⬝ x1) :: L2) := by
    rw [show 2 * m + 29 = (m + 14) + (m + 15) by omega, orb_add (m + 14) (m + 15), h1', h2]
    rfl
  have hd_half1 : DeltaLe2 u (2 * m + 28) := by
    rw [show 2 * m + 28 = (m + 14) + (m + 14) by omega]
    exact deltaLe2_add hd1_full (by rw [h1']; exact hd2)
  have hsp_half1 : IsDelta u 4 (2 * m + 28) := by
    unfold IsDelta
    rw [show 2 * m + 28 + 1 = (m + 14) + (m + 15) by omega,
        show 2 * m + 28 = (m + 14) + (m + 14) by omega,
        orb_add (m + 14) (m + 15), orb_add (m + 14) (m + 14), h1', hsp2, hsp_P1]
  let v := apps (S ⬝ (S ⬝ S) ⬝ S ⬝ x1) ((W1 ⬝ x1) :: L2)
  have hv0 : orb 0 v = apps (S ⬝ (S ⬝ S) ⬝ S ⬝ x1) ((W1 ⬝ x1) :: L2) := rfl
  have hv1 : orb 1 v = apps (S ⬝ S ⬝ x1 ⬝ (S ⬝ x1)) ((W1 ⬝ x1) :: L2) := by rw [orb_S_apps]
  have hv2 : orb 2 v = apps (S ⬝ (S ⬝ x1) ⬝ (x1 ⬝ (S ⬝ x1)) ⬝ (W1 ⬝ x1)) L2 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, hv1, orb_S_apps]; rfl
  let Q3 := x1 ⬝ (S ⬝ x1) ⬝ (W1 ⬝ x1)
  have hv3 : orb 3 v = apps (S ⬝ x1 ⬝ (W1 ⬝ x1) ⬝ Q3) L2 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, hv2, orb_S_apps]
  let Y3 := W1 ⬝ x1 ⬝ Q3
  have hv4 : orb 4 v = apps (S ⬝ W1 ⬝ Q3 ⬝ Y3) L2 := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, hv3, orb_S_apps]
  have hv5 : orb 5 v = apps (x ⬝ b1 ⬝ Y3) ((Q3 ⬝ Y3) :: L2) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, hv4, orb_S_apps]; rfl
  have sv0 : spineLen (orb 0 v) = 4 + L2.length := by rw [hv0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L2.length + 1) = 4 + L2.length; omega
  have sv1 : spineLen (orb 1 v) = 4 + L2.length := by rw [hv1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L2.length + 1) = 4 + L2.length; omega
  have sv2 : spineLen (orb 2 v) = 3 + L2.length := by rw [hv2, spineLen_apps_add]; rfl
  have sv3 : spineLen (orb 3 v) = 3 + L2.length := by rw [hv3, spineLen_apps_add]; rfl
  have sv4 : spineLen (orb 4 v) = 3 + L2.length := by rw [hv4, spineLen_apps_add]; rfl
  have sv5 : spineLen (orb 5 v) = 4 + L2.length := by
    rw [hv5, spineLen_apps_add]; simp only [List.length_cons]
    show spineLen x + 1 + 1 + (L2.length + 1) = 4 + L2.length; omega
  have hdv : DeltaLe2 v 5 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)
  obtain ⟨R3, h3, hd3, hsp3⟩ := bot8_9_X_step m b1 Y3 ((Q3 ⬝ Y3) :: L2)
  have hY3_eq : Y3 = stageTerm9 (m + 1) ⬝ Q3 := by
    show ((ABX9 m).2.2 ⬝ (B9_0 ⬝ (ABX9 m).2.2)) ⬝ x1 ⬝ Q3 = S ⬝ (ABX9 (m + 1)).1 ⬝ (ABX9 (m + 1)).2.1 ⬝ (ABX9 (m + 1)).2.2 ⬝ Q3
    conv => lhs; arg 1; arg 1; arg 1; rw [abx9_x_eq m]
    rfl
  have hsp_Y3 : spineLen Y3 = 4 := by rw [hY3_eq]; rfl
  let W3 := Y3 ⬝ (B9_0 ⬝ Y3)
  let P3 := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ W3) ⬝ (W3 ⬝ (S ⬝ W3))
  refine ⟨[Q3, B9_0 ⬝ Y3, P3, W3 ⬝ (S ⬝ W3) ⬝ P3] ++ R3 ++ [Q3 ⬝ Y3, B9_0 ⬝ P1, P2, W2 ⬝ (S ⬝ W2) ⬝ P2] ++
          R2 ++ [W1 ⬝ (S ⬝ W1) ⬝ P1] ++ R1, ?_, hd_half1, hsp_half1, ?_, ?_⟩
  · rw [show 3 * m + 49 = (2 * m + 29) + (5 + (m + 15)) by omega, orb_add (2 * m + 29) (5 + (m + 15)),
        hmid, orb_add 5 (m + 15), hv5, h3]
    conv => lhs; arg 1; rw [hY3_eq]
    simp only [L2, L1, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [hmid, show m + 19 = 5 + (m + 14) by omega]
    exact deltaLe2_add hdv (by rw [hv5]; exact hd3)
  · unfold IsDelta
    rw [show 3 * m + 48 + 1 = (2 * m + 29) + (5 + (m + 15)) by omega,
        show 3 * m + 48 = (2 * m + 29) + (5 + (m + 14)) by omega,
        orb_add (2 * m + 29) (5 + (m + 15)), orb_add (2 * m + 29) (5 + (m + 14)),
        hmid, orb_add 5 (m + 15), orb_add 5 (m + 14), hv5, hsp3, hsp_Y3]

set_option maxRecDepth 4096 in
theorem bot8_9_init151 : ∃ L₀ : List Term, orb 151 bot8_9 = apps (stageTerm9 0) L₀ := by
  have hchk : ((headArgs (orb 151 bot8_9)).1 == S &&
      (headArgs (orb 151 bot8_9)).2.take 3 == [A9_0, B9_0, X9_0]) = true := by decide
  have happ := apps_headArgs (orb 151 bot8_9)
  generalize headArgs (orb 151 bot8_9) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 = [A9_0, B9_0, X9_0] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 = [A9_0, B9_0, X9_0] ++ p.2.drop 3 := by rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep9 : Nat → Nat
  | 0 => 151
  | m + 1 => stageStep9 m + (3 * m + 49)

theorem bot8_9_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep9 m) bot8_9 = apps (stageTerm9 m) L
  | 0 => bot8_9_init151
  | m + 1 => by
    rcases bot8_9_stage_orbit m with ⟨L, hL⟩
    rcases bot8_9_stage_step m L with ⟨R, hR, _, _, _, _⟩
    exact ⟨R ++ L, by rw [stageStep9, orb_add, hL]; exact hR⟩

/-- Interleaved `Δ = +4` spike times of `bot8_9`:
`marker9 (2 * m) = stageStep9 m + (2 * m + 28)`,
`marker9 (2 * m + 1) = stageStep9 m + (3 * m + 48)` (gaps `20 + m`, `29 + 2 * (m + 1)`, ... → ∞!). -/
def marker9 (k : Nat) : Nat :=
  if k % 2 = 0 then stageStep9 (k / 2) + (2 * (k / 2) + 28)
  else stageStep9 (k / 2) + (3 * (k / 2) + 48)

theorem bot8_9_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_9 := by
  apply not_epd_of_delta_markers bot8_9 4 (by omega) marker9
  · intro k
    have hge : ∀ m, 2 * m ≤ stageStep9 m := fun m => by
      induction m with
      | zero => simp [stageStep9]
      | succ j ih => simp only [stageStep9]; omega
    unfold marker9
    split <;> have := hge (k / 2) <;> omega
  · intro k
    unfold marker9
    by_cases hev : k % 2 = 0
    · rw [if_pos hev]
      rcases bot8_9_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_9_stage_step (k / 2) L with ⟨_, _, _, hsp, _, _⟩
      unfold IsDelta at hsp ⊢
      rw [show stageStep9 (k / 2) + (2 * (k / 2) + 28) + 1 = stageStep9 (k / 2) + (2 * (k / 2) + 28 + 1) by omega,
          orb_add (stageStep9 (k / 2)) (2 * (k / 2) + 28 + 1), orb_add (stageStep9 (k / 2)) (2 * (k / 2) + 28), hL]
      exact hsp
    · rw [if_neg hev]
      rcases bot8_9_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_9_stage_step (k / 2) L with ⟨_, _, _, _, _, hsp⟩
      unfold IsDelta at hsp ⊢
      rw [show stageStep9 (k / 2) + (3 * (k / 2) + 48) + 1 = stageStep9 (k / 2) + (3 * (k / 2) + 48 + 1) by omega,
          orb_add (stageStep9 (k / 2)) (3 * (k / 2) + 48 + 1), orb_add (stageStep9 (k / 2)) (3 * (k / 2) + 48), hL]
      exact hsp
  · intro k j hj1 hjlt hsp
    unfold marker9 at hjlt hsp
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [if_pos hev, if_neg hodd, hdiv] at hjlt
      rw [if_pos hev] at hsp
      rcases bot8_9_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_9_stage_step (k / 2) L with ⟨_, _, _, _, hd2, _⟩
      have hd := hd2 (j - 1) (by omega)
      unfold IsDelta at hsp
      have h1 : orb (stageStep9 (k / 2) + (2 * (k / 2) + 28) + j) bot8_9 =
          orb (j - 1) (orb (2 * (k / 2) + 29) (apps (stageTerm9 (k / 2)) L)) := by
        rw [← orb_add, ← hL, ← orb_add]; congr 1; omega
      have h2 : orb (stageStep9 (k / 2) + (2 * (k / 2) + 28) + j + 1) bot8_9 =
          orb (j - 1 + 1) (orb (2 * (k / 2) + 29) (apps (stageTerm9 (k / 2)) L)) := by
        rw [← orb_add, ← hL, ← orb_add]; congr 1; omega
      rw [h1, h2] at hsp; omega
    · have hev1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [if_neg hev, if_pos hev1, hdiv] at hjlt
      rw [if_neg hev] at hsp
      rcases bot8_9_stage_orbit (k / 2 + 1) with ⟨L, hL⟩
      have hstep_eq : stageStep9 (k / 2 + 1) = stageStep9 (k / 2) + (3 * (k / 2) + 49) := rfl
      rcases bot8_9_stage_step (k / 2 + 1) L with ⟨_, _, hd1, _, _, _⟩
      have hd := hd1 (j - 1) (by omega)
      unfold IsDelta at hsp
      have h1 : orb (stageStep9 (k / 2) + (3 * (k / 2) + 48) + j) bot8_9 =
          orb (j - 1) (apps (stageTerm9 (k / 2 + 1)) L) := by
        rw [← hL, ← orb_add]; congr 1; omega
      have h2 : orb (stageStep9 (k / 2) + (3 * (k / 2) + 48) + j + 1) bot8_9 =
          orb (j - 1 + 1) (apps (stageTerm9 (k / 2 + 1)) L) := by
        rw [← hL, ← orb_add]; congr 1; omega
      rw [h1, h2] at hsp; omega
  · intro G
    refine ⟨2 * G, by omega, ?_⟩
    unfold marker9
    have hev : (2 * G) % 2 = 0 := by omega
    have hodd : (2 * G + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * G) / 2 = G := by omega
    have hd2 : (2 * G + 1) / 2 = G := by omega
    rw [if_pos hev, if_neg hodd, hd1, hd2]; omega

/-! ## Section 6: `bot8_5 := S (S S S) S (S S) S` (Alternating `39 + 2*m` / `45 + 3*m`, `Δ = +3`) -/

def P5 : Term := S ⬝ (S ⬝ S) ⬝ S
def q5_0 : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S

def q5 : Nat → Term
  | 0 => q5_0
  | m + 1 => S ⬝ q5 m ⬝ (S ⬝ (S ⬝ P5 ⬝ (S ⬝ q5 m)))

def r5 (m : Nat) : Term := S ⬝ (S ⬝ P5 ⬝ (S ⬝ q5 m))

def stageTerm5 (m : Nat) : Term := S ⬝ P5 ⬝ (S ⬝ q5 m) ⬝ r5 m

/-- Universal 5-step macro for `S ⬝ P5 ⬝ X ⬝ Y`:
`DeltaLe2` on first 4 steps, final delta `= spineLen Y - 1`! -/
theorem bot8_5_SP5_step (X Y : Term) (L : List Term) :
    let u := apps (S ⬝ P5 ⬝ X ⬝ Y) L
    let W := Y ⬝ (S ⬝ Y) ⬝ (X ⬝ Y)
    orb 5 u = apps Y (W :: (X ⬝ Y ⬝ W) :: L) ∧
    DeltaLe2 u 4 ∧
    spineLen (orb 5 u) + 1 = spineLen (orb 4 u) + spineLen Y := by
  intro u W
  have h0 : orb 0 u = apps (S ⬝ P5 ⬝ X ⬝ Y) L := rfl
  have h1 : orb 1 u = apps (S ⬝ (S ⬝ S) ⬝ S ⬝ Y) ((X ⬝ Y) :: L) := by rw [orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ S ⬝ Y ⬝ (S ⬝ Y)) ((X ⬝ Y) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]
  have h3 : orb 3 u = apps (S ⬝ (S ⬝ Y) ⬝ (Y ⬝ (S ⬝ Y)) ⬝ (X ⬝ Y)) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ Y ⬝ (X ⬝ Y) ⬝ W) L := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]
  have h5 : orb 5 u = apps Y (W :: (X ⬝ Y ⬝ W) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 3 + L.length := by rw [h0, spineLen_apps_add]; rfl
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s3 : spineLen (orb 3 u) = 3 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have s4 : spineLen (orb 4 u) = 3 + L.length := by rw [h4, spineLen_apps_add]; rfl
  have s5 : spineLen (orb 5 u) = spineLen Y + 2 + L.length := by
    rw [h5, spineLen_apps_add]; simp only [List.length_cons]; omega
  refine ⟨h5, fun i hi => ?_, by omega⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceAdd]; omega)

/-- Universal 10-step macro for `q5_0 ⬝ X ⬝ Y`:
`DeltaLe2` on first 9 steps, final delta `= spineLen X - 1`! -/
theorem bot8_5_q0_step (X Y : Term) (L : List Term) :
    let u := apps (q5_0 ⬝ X ⬝ Y) L
    let W := X ⬝ (S ⬝ X) ⬝ (S ⬝ P5 ⬝ X)
    ∃ R : List Term,
      orb 10 u = apps X (W :: (S ⬝ P5 ⬝ X ⬝ W) :: R ++ L) ∧
      DeltaLe2 u 9 ∧
      spineLen (orb 10 u) + 1 = spineLen (orb 9 u) + spineLen X := by
  intro u W
  let J5 := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ S
  have h0 : orb 0 u = apps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) (X :: Y :: L) := rfl
  have h1 : orb 1 u = apps (S ⬝ S ⬝ S ⬝ J5) (X :: Y :: L) := by
    show orb 1 (apps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ S) (X :: Y :: L)) = _
    rw [orb_S_apps]
  have h2 : orb 2 u = apps (S ⬝ J5 ⬝ (S ⬝ J5) ⬝ X) (Y :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ S) (X :: (S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ S ⬝ P5) (X :: (S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ P5 ⬝ (S ⬝ P5) ⬝ X) ((S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ (S ⬝ S) ⬝ S ⬝ X) ((S ⬝ P5 ⬝ X) :: (S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]; rfl
  have h7 : orb 7 u = apps (S ⬝ S ⬝ X ⬝ (S ⬝ X)) ((S ⬝ P5 ⬝ X) :: (S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]
  have h8 : orb 8 u = apps (S ⬝ (S ⬝ X) ⬝ (X ⬝ (S ⬝ X)) ⬝ (S ⬝ P5 ⬝ X)) ((S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add 7 1, h7, orb_S_apps]; rfl
  have h9 : orb 9 u = apps (S ⬝ X ⬝ (S ⬝ P5 ⬝ X) ⬝ W) ((S ⬝ J5 ⬝ X) :: Y :: L) := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add 8 1, h8, orb_S_apps]
  have h10 : orb 10 u = apps X (W :: (S ⬝ P5 ⬝ X ⬝ W) :: [S ⬝ J5 ⬝ X, Y] ++ L) := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add 9 1, h9, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s1 : spineLen (orb 1 u) = 5 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s2 : spineLen (orb 2 u) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s3 : spineLen (orb 3 u) = 6 + L.length := by rw [h3, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s4 : spineLen (orb 4 u) = 6 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s5 : spineLen (orb 5 u) = 5 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s6 : spineLen (orb 6 u) = 6 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s7 : spineLen (orb 7 u) = 6 + L.length := by rw [h7, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1 + 1) = 6 + L.length; omega
  have s8 : spineLen (orb 8 u) = 5 + L.length := by rw [h8, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s9 : spineLen (orb 9 u) = 5 + L.length := by rw [h9, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s10 : spineLen (orb 10 u) = spineLen X + 4 + L.length := by
    rw [h10, spineLen_apps_add]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  refine ⟨[S ⬝ J5 ⬝ X, Y], h10, fun i hi => ?_, by omega⟩
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)

/-- Unwinding `S ⬝ q5 m ⬝ X ⬝ Y` in `m + 11` steps:
`DeltaLe2` on first `m + 10` steps, final delta `= spineLen Y - 1`! -/
theorem bot8_5_Sq_step : ∀ (m : Nat) (X Y : Term) (L : List Term),
    let u := apps (S ⬝ q5 m ⬝ X ⬝ Y) L
    let W := Y ⬝ (S ⬝ Y) ⬝ (S ⬝ P5 ⬝ Y)
    ∃ R : List Term,
      orb (m + 11) u = apps Y (W :: (S ⬝ P5 ⬝ Y ⬝ W) :: R ++ L) ∧
      DeltaLe2 u (m + 10) ∧
      spineLen (orb (m + 11) u) + 1 = spineLen (orb (m + 10) u) + spineLen Y
  | 0, X, Y, L => by
    intro u W
    have h1 : orb 1 u = apps (q5_0 ⬝ Y ⬝ (X ⬝ Y)) L := by rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 5 + L.length := by rw [h1, spineLen_apps_add]; rfl
    obtain ⟨R, h10, hd10, hsp10⟩ := bot8_5_q0_step Y (X ⬝ Y) L
    have hd10' : DeltaLe2 (orb 1 u) 9 := by rw [h1]; exact hd10
    refine ⟨R, ?_, ?_, ?_⟩
    · show orb (1 + 10) u = _
      rw [orb_add 1 10, h1]; exact h10
    · show DeltaLe2 u (9 + 1)
      exact deltaLe2_step (by omega) hd10'
    · conv => lhs; rw [show (0 + 11 : Nat) = 1 + 10 from rfl, orb_add 1 10, h1]
      conv => rhs; rw [show (0 + 10 : Nat) = 1 + 9 from rfl, orb_add 1 9, h1]
      exact hsp10
  | m + 1, X, Y, L => by
    intro u W
    have h1 : orb 1 u = apps (S ⬝ q5 m ⬝ r5 m ⬝ Y) ((X ⬝ Y) :: L) := by
      show orb 1 (apps (S ⬝ (S ⬝ q5 m ⬝ r5 m) ⬝ X ⬝ Y) L) = _
      rw [orb_S_apps]; rfl
    have hs0 : spineLen u = 3 + L.length := by rw [spineLen_apps_add]; rfl
    have hs1 : spineLen (orb 1 u) = 4 + L.length := by
      rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
    obtain ⟨R, hrest, hdrest, hsprest⟩ := bot8_5_Sq_step m (r5 m) Y ((X ⬝ Y) :: L)
    refine ⟨R ++ [X ⬝ Y], ?_, ?_, ?_⟩
    · rw [show m + 1 + 11 = 1 + (m + 11) by omega, orb_add 1 (m + 11), h1, hrest]
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [show m + 1 + 10 = (m + 10) + 1 by omega]
      exact deltaLe2_step (by omega) (by rw [h1]; exact hdrest)
    · have e1 : m + 1 + 11 = 1 + (m + 11) := by omega
      have e2 : m + 1 + 10 = 1 + (m + 10) := by omega
      conv => lhs; rw [e1, orb_add 1 (m + 11), h1]
      conv => rhs; rw [e2, orb_add 1 (m + 10), h1]
      exact hsprest

/-- Half 1 of `bot8_5`: `stageTerm5 m` → `S ⬝ q5 m ⬝ r5 m ⬝ (S ⬝ q5 (m + 1))` in `2 * m + 39` steps,
with `DeltaLe2` on first `2 * m + 38` steps and a unique `Δ = +3` spike at the end! -/
theorem bot8_5_half1 (m : Nat) (L : List Term) :
    let u := apps (stageTerm5 m) L
    ∃ R : List Term,
      orb (2 * m + 39) u = apps (S ⬝ q5 m ⬝ r5 m ⬝ (S ⬝ q5 (m + 1))) (R ++ L) ∧
      DeltaLe2 u (2 * m + 38) ∧
      IsDelta u 3 (2 * m + 38) := by
  intro u
  let qm := q5 m
  let rm := r5 m
  let qm1 := q5 (m + 1)
  -- Phase 1: `SP5_step (S qm) rm L` (5 steps, `spineLen rm = 1`)
  obtain ⟨h1, hd1, hsp1⟩ := bot8_5_SP5_step (S ⬝ qm) rm L
  have h1' : orb 5 u = apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ (rm ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm)) ⬝ (S ⬝ qm ⬝ rm ⬝ (rm ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm)))) L := h1
  have hd1' : DeltaLe2 u 5 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd1 i hlt
    · show spineLen (orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ rm) L)) ≤
           spineLen (orb 4 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ rm) L)) + 2
      have hsr : spineLen rm = 1 := rfl; omega
  let W1 := rm ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm)
  let L1 : List Term := (S ⬝ qm ⬝ rm ⬝ W1) :: L
  let v1 := apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ W1 ⬝ (S ⬝ qm ⬝ rm ⬝ W1)) L
  let X2 := S ⬝ qm ⬝ rm ⬝ W1
  have hv1 : orb 1 v1 = apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L) := by rw [orb_S_apps]; rfl
  have hsv1_0 : spineLen v1 = 3 + L.length := by rw [spineLen_apps_add]; rfl
  have hsv1_1 : spineLen (orb 1 v1) = 4 + L.length := by
    rw [hv1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have hmid6 : orb 6 u = apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h1']; exact hv1
  have hd6 : DeltaLe2 u 6 :=
    deltaLe2_add hd1' (by rw [h1']; exact deltaLe2_step (show spineLen (orb 1 v1) ≤ spineLen v1 + 2 by omega) (deltaLe2_zero _))
  -- Phase 3: `SP5_step (S qm) X2 ((W1 ⬝ X2) :: L)` (5 steps, `spineLen X2 = 3`)
  -- Notice `X2 = S ⬝ qm ⬝ rm ⬝ W1`!
  obtain ⟨h3, hd3, hsp3⟩ := bot8_5_SP5_step (S ⬝ qm) X2 ((W1 ⬝ X2) :: L)
  have hd3' : DeltaLe2 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L)) 5 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd3 i hlt
    · show spineLen (orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L))) ≤
           spineLen (orb 4 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ X2) ((W1 ⬝ X2) :: L))) + 2
      have hsx : spineLen X2 = 3 := rfl; omega
  let W3 := X2 ⬝ (S ⬝ X2) ⬝ (S ⬝ qm ⬝ X2)
  let L3 : List Term := W3 :: (S ⬝ qm ⬝ X2 ⬝ W3) :: (W1 ⬝ X2) :: L
  have hmid11 : orb 11 u = apps (S ⬝ qm ⬝ rm ⬝ W1) L3 := by
    rw [show (11 : Nat) = 6 + 5 from rfl, orb_add 6 5, hmid6]; exact h3
  have hd11 : DeltaLe2 u 11 := deltaLe2_add hd6 (by rw [hmid6]; exact hd3')
  -- Phase 4: `Sq_step m rm W1 L3` (`m + 11` steps, `spineLen W1 = 3` since `W1 = rm ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm)`)
  obtain ⟨R4, h4, hd4, hsp4⟩ := bot8_5_Sq_step m rm W1 L3
  have hd4' : DeltaLe2 (apps (S ⬝ qm ⬝ rm ⬝ W1) L3) (m + 11) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd4 i hlt
    · show spineLen (orb (m + 11) (apps (S ⬝ q5 m ⬝ rm ⬝ W1) L3)) ≤
           spineLen (orb (m + 10) (apps (S ⬝ q5 m ⬝ rm ⬝ W1) L3)) + 2
      have hsw1 : spineLen W1 = 3 := rfl; omega
  let W4 := W1 ⬝ (S ⬝ W1) ⬝ (S ⬝ P5 ⬝ W1)
  let L4 : List Term := (S ⬝ rm) :: (S ⬝ qm ⬝ rm) :: W4 :: (S ⬝ P5 ⬝ W1 ⬝ W4) :: (R4 ++ L3)
  have hmid22 : orb (m + 22) u = apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ (S ⬝ rm) ⬝ (S ⬝ qm ⬝ rm))
      (W4 :: (S ⬝ P5 ⬝ W1 ⬝ W4) :: (R4 ++ L3)) := by
    rw [show m + 22 = 11 + (m + 11) by omega, orb_add 11 (m + 11), hmid11]; exact h4
  have hd22 : DeltaLe2 u (m + 22) := by
    rw [show m + 22 = 11 + (m + 11) by omega]
    exact deltaLe2_add hd11 (by rw [hmid11]; exact hd4')
  -- Phase 5: 1 step (`S (S P5 (S qm)) (S rm) qm1 ... -> S P5 (S qm) qm1 (S rm qm1) ...`)
  let L5tail : List Term := W4 :: (S ⬝ P5 ⬝ W1 ⬝ W4) :: (R4 ++ L3)
  let v5 := apps (S ⬝ (S ⬝ P5 ⬝ (S ⬝ qm)) ⬝ (S ⬝ rm) ⬝ qm1) L5tail
  have hv5 : orb 1 v5 = apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5tail) := by rw [orb_S_apps]; rfl
  have hsv5_0 : spineLen v5 = 3 + L5tail.length := by rw [spineLen_apps_add]; rfl
  have hsv5_1 : spineLen (orb 1 v5) = 4 + L5tail.length := by
    rw [hv5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L5tail.length + 1) = 4 + L5tail.length; omega
  have hmid23 : orb (m + 23) u = apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5tail) := by
    rw [show m + 23 = (m + 22) + 1 by omega, orb_add (m + 22) 1, hmid22]; exact hv5
  have hd23 : DeltaLe2 u (m + 23) := by
    rw [show m + 23 = (m + 22) + 1 by omega]
    exact deltaLe2_add hd22 (by rw [hmid22]; exact deltaLe2_step (show spineLen (orb 1 v5) ≤ spineLen v5 + 2 by omega) (deltaLe2_zero _))
  -- Phase 6: `SP5_step (S qm) qm1 ((S rm qm1) :: L5tail)` (5 steps, `spineLen qm1 = 2`)
  obtain ⟨h6, hd6', hsp6⟩ := bot8_5_SP5_step (S ⬝ qm) qm1 ((S ⬝ rm ⬝ qm1) :: L5tail)
  have hd6_full : DeltaLe2 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5tail)) 5 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd6' i hlt
    · show spineLen (orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5tail))) ≤
           spineLen (orb 4 (apps (S ⬝ P5 ⬝ (S ⬝ qm) ⬝ qm1) ((S ⬝ rm ⬝ qm1) :: L5tail))) + 2
      have hsq1 : spineLen qm1 = 2 := rfl; omega
  let W6 := qm1 ⬝ (S ⬝ qm1) ⬝ (S ⬝ qm ⬝ qm1)
  let L6 : List Term := (S ⬝ qm ⬝ qm1 ⬝ W6) :: (S ⬝ rm ⬝ qm1) :: L5tail
  have hmid28 : orb (m + 28) u = apps (S ⬝ qm ⬝ rm ⬝ W6) L6 := by
    rw [show m + 28 = (m + 23) + 5 by omega, orb_add (m + 23) 5, hmid23]; exact h6
  have hd28 : DeltaLe2 u (m + 28) := by
    rw [show m + 28 = (m + 23) + 5 by omega]
    exact deltaLe2_add hd23 (by rw [hmid23]; exact hd6_full)
  -- Phase 7: `Sq_step m rm W6 L6` (`m + 11` steps, `spineLen W6 = 4` -> `Δ = +3`!)
  -- Notice `W6 = (S ⬝ qm ⬝ rm) ⬝ (S ⬝ qm1) ⬝ (S ⬝ qm ⬝ qm1)`!
  obtain ⟨R7, h7, hd7, hsp7⟩ := bot8_5_Sq_step m rm W6 L6
  have hspW6 : spineLen W6 = 4 := rfl
  let W7 := W6 ⬝ (S ⬝ W6) ⬝ (S ⬝ P5 ⬝ W6)
  refine ⟨[S ⬝ qm ⬝ qm1, W7, S ⬝ P5 ⬝ W6 ⬝ W7] ++ R7 ++ [S ⬝ qm ⬝ qm1 ⬝ W6, S ⬝ rm ⬝ qm1, W4, S ⬝ P5 ⬝ W1 ⬝ W4] ++
          R4 ++ [W3, S ⬝ qm ⬝ X2 ⬝ W3, W1 ⬝ X2], ?_, ?_, ?_⟩
  · rw [show 2 * m + 39 = (m + 28) + (m + 11) by omega, orb_add (m + 28) (m + 11), hmid28, h7]
    simp only [W6, qm1, q5, L6, L5tail, L3, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [show 2 * m + 38 = (m + 28) + (m + 10) by omega]
    exact deltaLe2_add hd28 (by rw [hmid28]; exact hd7)
  · unfold IsDelta
    have e1 : 2 * m + 38 + 1 = (m + 28) + (m + 11) := by omega
    have e2 : 2 * m + 38 = (m + 28) + (m + 10) := by omega
    conv => lhs; rw [e1, orb_add (m + 28) (m + 11), hmid28]
    conv => rhs; rw [e2, orb_add (m + 28) (m + 10), hmid28]
    show spineLen (orb (m + 11) (apps (S ⬝ q5 m ⬝ rm ⬝ W6) L6)) =
         spineLen (orb (m + 10) (apps (S ⬝ q5 m ⬝ rm ⬝ W6) L6)) + 3
    omega

/-- Half 2 of `bot8_5`: `S ⬝ q5 m ⬝ r5 m ⬝ (S ⬝ q5 (m + 1))` → `stageTerm5 (m + 1)` in `3 * m + 45`
steps, with `DeltaLe2` on first `3 * m + 44` steps and a unique `Δ = +3` spike at the end! -/
theorem bot8_5_half2 (m : Nat) (L : List Term) :
    let u := apps (S ⬝ q5 m ⬝ r5 m ⬝ (S ⬝ q5 (m + 1))) L
    ∃ R : List Term,
      orb (3 * m + 45) u = apps (stageTerm5 (m + 1)) (R ++ L) ∧
      DeltaLe2 u (3 * m + 44) ∧
      IsDelta u 3 (3 * m + 44) := by
  intro u
  let qm := q5 m
  let rm := r5 m
  let qm1 := q5 (m + 1)
  let rm1 := r5 (m + 1)
  obtain ⟨R1, h1, hd1, hsp1⟩ := bot8_5_Sq_step m rm (S ⬝ qm1) L
  have hd1' : DeltaLe2 u (m + 11) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd1 i hlt
    · show spineLen (orb (m + 11) (apps (S ⬝ q5 m ⬝ rm ⬝ (S ⬝ qm1)) L)) ≤
           spineLen (orb (m + 10) (apps (S ⬝ q5 m ⬝ rm ⬝ (S ⬝ qm1)) L)) + 2
      have hs : spineLen (S ⬝ qm1) = 1 := rfl; omega
  let W1 := S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))
  let X1 := S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1
  let L1 : List Term := R1 ++ L
  obtain ⟨R2, h2, hd2, hsp2⟩ := bot8_5_Sq_step (m + 1) W1 X1 L1
  have hd2' : DeltaLe2 (apps (S ⬝ qm1 ⬝ W1 ⬝ X1) L1) (m + 12) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd2 i hlt
    · show spineLen (orb (m + 1 + 11) (apps (S ⬝ q5 (m + 1) ⬝ W1 ⬝ X1) L1)) ≤
           spineLen (orb (m + 1 + 10) (apps (S ⬝ q5 (m + 1) ⬝ W1 ⬝ X1) L1)) + 2
      have hs : spineLen X1 = 3 := rfl; omega
  let W2 := X1 ⬝ (S ⬝ X1) ⬝ (S ⬝ P5 ⬝ X1)
  let L2 : List Term := W2 :: (S ⬝ P5 ⬝ X1 ⬝ W2) :: (R2 ++ L1)
  have hmid23 : orb (2 * m + 23) u = apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2 := by
    rw [show 2 * m + 23 = (m + 11) + (m + 12) by omega, orb_add (m + 11) (m + 12), h1]; exact h2
  have hd23 : DeltaLe2 u (2 * m + 23) := by
    rw [show 2 * m + 23 = (m + 11) + (m + 12) by omega]
    exact deltaLe2_add hd1' (by rw [h1]; exact hd2')
  obtain ⟨h3, hd3, hsp3⟩ := bot8_5_SP5_step (S ⬝ qm1) W1 L2
  have hd3' : DeltaLe2 (apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2) 5 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd3 i hlt
    · show spineLen (orb 5 (apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2)) ≤
           spineLen (orb 4 (apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W1) L2)) + 2
      have hs : spineLen W1 = 3 := rfl; omega
  let W3 := W1 ⬝ (S ⬝ W1) ⬝ (S ⬝ qm1 ⬝ W1)
  let L3 : List Term := W3 :: (S ⬝ qm1 ⬝ W1 ⬝ W3) :: L2
  have hmid28 : orb (2 * m + 28) u = apps (S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3 := by
    rw [show 2 * m + 28 = (2 * m + 23) + 5 by omega, orb_add (2 * m + 23) 5, hmid23]; exact h3
  have hd28 : DeltaLe2 u (2 * m + 28) := by
    rw [show 2 * m + 28 = (2 * m + 23) + 5 by omega]
    exact deltaLe2_add hd23 (by rw [hmid23]; exact hd3')
  obtain ⟨R4, h4, hd4, hsp4⟩ := bot8_5_Sq_step (m + 1) (S ⬝ (S ⬝ qm1)) (S ⬝ P5 ⬝ (S ⬝ qm1)) L3
  have hd4' : DeltaLe2 (apps (S ⬝ qm1 ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3) (m + 12) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hd4 i hlt
    · show spineLen (orb (m + 1 + 11) (apps (S ⬝ q5 (m + 1) ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3)) ≤
           spineLen (orb (m + 1 + 10) (apps (S ⬝ q5 (m + 1) ⬝ (S ⬝ (S ⬝ qm1)) ⬝ (S ⬝ P5 ⬝ (S ⬝ qm1))) L3)) + 2
      have hs : spineLen (S ⬝ P5 ⬝ (S ⬝ qm1)) = 2 := rfl; omega
  let Z4 := S ⬝ P5 ⬝ (S ⬝ qm1)
  let W4 := Z4 ⬝ (S ⬝ Z4) ⬝ (S ⬝ P5 ⬝ Z4)
  let L4 : List Term := (S ⬝ P5 ⬝ Z4 ⬝ W4) :: (R4 ++ L3)
  have hmid40 : orb (3 * m + 40) u = apps (S ⬝ P5 ⬝ (S ⬝ qm1) ⬝ W4) L4 := by
    rw [show 3 * m + 40 = (2 * m + 28) + (m + 12) by omega, orb_add (2 * m + 28) (m + 12), hmid28]; exact h4
  have hd40 : DeltaLe2 u (3 * m + 40) := by
    rw [show 3 * m + 40 = (2 * m + 28) + (m + 12) by omega]
    exact deltaLe2_add hd28 (by rw [hmid28]; exact hd4')
  -- Phase 5: `SP5_step (S qm1) W4 L4` (5 steps, `spineLen W4 = 4` -> `Δ = +3`!)
  -- Notice `W4 = (S ⬝ P5 ⬝ (S ⬝ qm1)) ⬝ rm1 ⬝ (S ⬝ P5 ⬝ Z4) = stageTerm5 (m + 1) ⬝ (S ⬝ P5 ⬝ Z4)`!!
  obtain ⟨h5, hd5, hsp5⟩ := bot8_5_SP5_step (S ⬝ qm1) W4 L4
  have hspW4 : spineLen W4 = 4 := rfl
  let W5 := W4 ⬝ (S ⬝ W4) ⬝ (S ⬝ qm1 ⬝ W4)
  refine ⟨[S ⬝ P5 ⬝ Z4, W5, S ⬝ qm1 ⬝ W4 ⬝ W5, S ⬝ P5 ⬝ Z4 ⬝ W4] ++ R4 ++
          [W3, S ⬝ qm1 ⬝ W1 ⬝ W3, W2, S ⬝ P5 ⬝ X1 ⬝ W2] ++ R2 ++ R1, ?_, ?_, ?_⟩
  · rw [show 3 * m + 45 = (3 * m + 40) + 5 by omega, orb_add (3 * m + 40) 5, hmid40, h5]
    simp only [W4, Z4, stageTerm5, r5, L4, L3, L2, L1, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · rw [show 3 * m + 44 = (3 * m + 40) + 4 by omega]
    exact deltaLe2_add hd40 (by rw [hmid40]; exact hd5)
  · unfold IsDelta
    have e1 : 3 * m + 44 + 1 = (3 * m + 40) + 5 := by omega
    have e2 : 3 * m + 44 = (3 * m + 40) + 4 := by omega
    rw [e1, orb_add (3 * m + 40) 5, e2, orb_add (3 * m + 40) 4, hmid40]
    omega

set_option maxRecDepth 4096 in
theorem bot8_5_init64 : ∃ L₀ : List Term, orb 64 bot8_5 = apps (stageTerm5 0) L₀ := by
  have hchk : ((headArgs (orb 64 bot8_5)).1 == S &&
      (headArgs (orb 64 bot8_5)).2.take 3 == [P5, S ⬝ q5_0, r5 0]) = true := by decide
  have happ := apps_headArgs (orb 64 bot8_5)
  generalize headArgs (orb 64 bot8_5) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 3 = [P5, S ⬝ q5_0, r5 0] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 3, ?_⟩
  have hsplit : p.2 = [P5, S ⬝ q5_0, r5 0] ++ p.2.drop 3 := by rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep5 : Nat → Nat
  | 0 => 64
  | m + 1 => stageStep5 m + (5 * m + 84)

theorem bot8_5_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep5 m) bot8_5 = apps (stageTerm5 m) L
  | 0 => bot8_5_init64
  | m + 1 => by
    rcases bot8_5_stage_orbit m with ⟨L, hL⟩
    rcases bot8_5_half1 m L with ⟨R1, h1, _, _⟩
    rcases bot8_5_half2 m (R1 ++ L) with ⟨R2, h2, _, _⟩
    refine ⟨R2 ++ R1 ++ L, ?_⟩
    rw [stageStep5, show 5 * m + 84 = (2 * m + 39) + (3 * m + 45) by omega,
        ← Nat.add_assoc, orb_add (stageStep5 m + (2 * m + 39)) (3 * m + 45),
        orb_add (stageStep5 m) (2 * m + 39), hL, h1, h2]
    simp only [List.append_assoc]

def marker5 (k : Nat) : Nat :=
  if k % 2 = 0 then stageStep5 (k / 2) + (2 * (k / 2) + 38)
  else stageStep5 (k / 2) + (5 * (k / 2) + 83)

theorem bot8_5_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_5 := by
  apply not_epd_of_delta_markers bot8_5 3 (by omega) marker5
  · intro k
    have hge : ∀ m, 2 * m ≤ stageStep5 m := fun m => by
      induction m with
      | zero => simp [stageStep5]
      | succ j ih => simp only [stageStep5]; omega
    unfold marker5
    split <;> have := hge (k / 2) <;> omega
  · intro k
    unfold marker5
    by_cases hev : k % 2 = 0
    · rw [if_pos hev]
      rcases bot8_5_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_5_half1 (k / 2) L with ⟨_, _, _, hsp⟩
      unfold IsDelta at hsp ⊢
      rw [show stageStep5 (k / 2) + (2 * (k / 2) + 38) + 1 = stageStep5 (k / 2) + (2 * (k / 2) + 38 + 1) by omega,
          orb_add (stageStep5 (k / 2)) (2 * (k / 2) + 38 + 1), orb_add (stageStep5 (k / 2)) (2 * (k / 2) + 38), hL]
      exact hsp
    · rw [if_neg hev]
      rcases bot8_5_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_5_half1 (k / 2) L with ⟨R1, h1, _, _⟩
      rcases bot8_5_half2 (k / 2) (R1 ++ L) with ⟨_, _, _, hsp⟩
      unfold IsDelta at hsp ⊢
      have hm : orb (stageStep5 (k / 2) + (2 * (k / 2) + 39)) bot8_5 =
          apps (S ⬝ q5 (k / 2) ⬝ r5 (k / 2) ⬝ (S ⬝ q5 (k / 2 + 1))) (R1 ++ L) := by
        rw [orb_add, hL]; exact h1
      have e1 : stageStep5 (k / 2) + (5 * (k / 2) + 83) + 1 =
          (stageStep5 (k / 2) + (2 * (k / 2) + 39)) + (3 * (k / 2) + 44 + 1) := by omega
      have e2 : stageStep5 (k / 2) + (5 * (k / 2) + 83) =
          (stageStep5 (k / 2) + (2 * (k / 2) + 39)) + (3 * (k / 2) + 44) := by omega
      rw [e1, orb_add _ (3 * (k / 2) + 44 + 1), e2, orb_add _ (3 * (k / 2) + 44), hm]
      exact hsp
  · intro k j hj1 hjlt hsp
    unfold marker5 at hjlt hsp
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [if_pos hev, if_neg hodd, hdiv] at hjlt
      rw [if_pos hev] at hsp
      rcases bot8_5_stage_orbit (k / 2) with ⟨L, hL⟩
      rcases bot8_5_half1 (k / 2) L with ⟨R1, h1, _, _⟩
      rcases bot8_5_half2 (k / 2) (R1 ++ L) with ⟨_, _, hd2, _⟩
      have hd := hd2 (j - 1) (by omega)
      have hm : orb (stageStep5 (k / 2) + (2 * (k / 2) + 39)) bot8_5 =
          apps (S ⬝ q5 (k / 2) ⬝ r5 (k / 2) ⬝ (S ⬝ q5 (k / 2 + 1))) (R1 ++ L) := by
        rw [orb_add, hL]; exact h1
      unfold IsDelta at hsp
      have h1' : orb (stageStep5 (k / 2) + (2 * (k / 2) + 38) + j) bot8_5 =
          orb (j - 1) (apps (S ⬝ q5 (k / 2) ⬝ r5 (k / 2) ⬝ (S ⬝ q5 (k / 2 + 1))) (R1 ++ L)) := by
        rw [← hm, ← orb_add]; congr 1; omega
      have h2' : orb (stageStep5 (k / 2) + (2 * (k / 2) + 38) + j + 1) bot8_5 =
          orb (j - 1 + 1) (apps (S ⬝ q5 (k / 2) ⬝ r5 (k / 2) ⬝ (S ⬝ q5 (k / 2 + 1))) (R1 ++ L)) := by
        rw [← hm, ← orb_add]; congr 1; omega
      rw [h1', h2'] at hsp; omega
    · have hev1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [if_neg hev, if_pos hev1, hdiv] at hjlt
      rw [if_neg hev] at hsp
      rcases bot8_5_stage_orbit (k / 2 + 1) with ⟨L, hL⟩
      have hstep_eq : stageStep5 (k / 2 + 1) = stageStep5 (k / 2) + (5 * (k / 2) + 84) := rfl
      rcases bot8_5_half1 (k / 2 + 1) L with ⟨_, _, hd1, _⟩
      have hd := hd1 (j - 1) (by omega)
      unfold IsDelta at hsp
      have h1' : orb (stageStep5 (k / 2) + (5 * (k / 2) + 83) + j) bot8_5 =
          orb (j - 1) (apps (stageTerm5 (k / 2 + 1)) L) := by
        rw [← hL, ← orb_add]; congr 1; omega
      have h2' : orb (stageStep5 (k / 2) + (5 * (k / 2) + 83) + j + 1) bot8_5 =
          orb (j - 1 + 1) (apps (stageTerm5 (k / 2 + 1)) L) := by
        rw [← hL, ← orb_add]; congr 1; omega
      rw [h1', h2'] at hsp; omega
  · intro G
    refine ⟨2 * G, by omega, ?_⟩
    unfold marker5
    have hev : (2 * G) % 2 = 0 := by omega
    have hodd : (2 * G + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * G) / 2 = G := by omega
    have hd2 : (2 * G + 1) / 2 = G := by omega
    rw [if_pos hev, if_neg hodd, hd1, hd2]; omega

/-! ## Section 7: `w10 := S S (S S) (S S) (S S) (S S)` (Stage Gap `2 * m + 16`, `Δ = +4`) -/

def w10 : Term := S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S)
def E10 : Term := (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S)
def D10 : Term := S ⬝ S ⬝ E10

def iterD10 : Nat → Term → Term
  | 0, x => x
  | k + 1, x => D10 ⬝ iterD10 k x

def stageTerm10 (m : Nat) : Term :=
  S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ iterD10 (m + 2) (S ⬝ S)

theorem w10_pure : PureS w10 :=
  .app (.app (.app (.app (.app .S .S) (.app .S .S)) (.app .S .S)) (.app .S .S)) (.app .S .S)

theorem w10_leaves : leaves w10 = 10 := rfl

theorem w10_fold : fold w10 = 36 := by decide +kernel

/-- 2-step peel of one `D10` layer in `w10` (`deltas = [-1, +2]`). -/
theorem w10_peel2 (X Y : Term) (L : List Term) (hX : spineLen X = 3) :
    let u := apps (D10 ⬝ X ⬝ Y) L
    orb 2 u = apps (X ⬝ Y) ((E10 ⬝ X ⬝ Y) :: L) ∧ DeltaLe2 u 2 := by
  intro u
  have h0 : orb 0 u = apps (S ⬝ S ⬝ E10 ⬝ X) (Y :: L) := rfl
  have h1 : orb 1 u = apps (S ⬝ X ⬝ (E10 ⬝ X) ⬝ Y) L := by
    show orb 1 (apps (S ⬝ S ⬝ E10 ⬝ X) (Y :: L)) = _
    rw [orb_S_apps]; rfl
  have h2 : orb 2 u = apps (X ⬝ Y) ((E10 ⬝ X ⬝ Y) :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have s0 : spineLen (orb 0 u) = 4 + L.length := by rw [h0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s1 : spineLen (orb 1 u) = 3 + L.length := by rw [h1, spineLen_apps_add]; rfl
  have s2 : spineLen (orb 2 u) = 5 + L.length := by
    rw [h2, spineLen_apps_add]; simp only [List.length_cons]
    show spineLen X + 1 + (L.length + 1) = 5 + L.length; omega
  refine ⟨h2, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)

/-- Unwinding `k` layers of `D10` onto `D10 ⬝ (S ⬝ S)` (`2 * k` steps, `DeltaLe2`). -/
theorem w10_unwind : ∀ (k : Nat) (Y : Term) (L : List Term),
    let u := apps (iterD10 k (D10 ⬝ (S ⬝ S)) ⬝ Y) L
    ∃ R : List Term,
      orb (2 * k) u = apps (D10 ⬝ (S ⬝ S) ⬝ Y) (R ++ L) ∧ DeltaLe2 u (2 * k)
  | 0, _, _ => ⟨[], rfl, deltaLe2_zero _⟩
  | k + 1, Y, L => by
    intro u
    have hsp : spineLen (iterD10 k (D10 ⬝ (S ⬝ S))) = 3 := by cases k <;> rfl
    obtain ⟨h2, hd2⟩ := w10_peel2 (iterD10 k (D10 ⬝ (S ⬝ S))) Y L hsp
    let L1 := (E10 ⬝ iterD10 k (D10 ⬝ (S ⬝ S)) ⬝ Y) :: L
    have h2' : orb 2 u = apps (iterD10 k (D10 ⬝ (S ⬝ S)) ⬝ Y) L1 := h2
    obtain ⟨R, hrest, hdrest⟩ := w10_unwind k Y L1
    refine ⟨R ++ [E10 ⬝ iterD10 k (D10 ⬝ (S ⬝ S)) ⬝ Y], ?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 + 2 * k by omega, orb_add 2 (2 * k), h2', hrest]
      simp only [L1, List.append_assoc, List.cons_append, List.nil_append]
    · rw [show 2 * (k + 1) = 2 + 2 * k by omega]
      exact deltaLe2_add hd2 (by rw [h2']; exact hdrest)

theorem iterD10_succ_eq : ∀ k : Nat, iterD10 (k + 1) (S ⬝ S) = iterD10 k (D10 ⬝ (S ⬝ S))
  | 0 => rfl
  | k + 1 => by show D10 ⬝ iterD10 (k + 1) (S ⬝ S) = D10 ⬝ iterD10 k (D10 ⬝ (S ⬝ S)); rw [iterD10_succ_eq k]

/-- Exact stage transition for `w10`: stage `m` takes `2 * m + 16` steps with `DeltaLe2` on the
first `2 * m + 15` steps and a unique `Δ = +4` spike at step `2 * m + 15 → 2 * m + 16`! -/
theorem w10_stage_step (m : Nat) (L : List Term) :
    let u := apps (stageTerm10 m) L
    ∃ R : List Term,
      orb (2 * m + 16) u = apps (stageTerm10 (m + 1)) (R ++ L) ∧
      DeltaLe2 u (2 * m + 15) ∧
      IsDelta u 4 (2 * m + 15) := by
  intro u
  let SS := S ⬝ S
  let Z := iterD10 (m + 2) SS
  have hspZ : spineLen Z = 3 := rfl
  -- Intro 10 steps: `S S SS SS SS Z L -> Z (D10 Z) ...`
  have h0 : orb 0 u = apps (S ⬝ S ⬝ SS ⬝ SS) (SS :: Z :: L) := rfl
  have h1 : orb 1 u = apps (S ⬝ SS ⬝ (SS ⬝ SS) ⬝ SS) (Z :: L) := by
    show orb 1 (apps (S ⬝ S ⬝ SS ⬝ SS) (SS :: Z :: L)) = _
    rw [orb_S_apps]; rfl
  have h2 : orb 2 u = apps (S ⬝ S ⬝ SS ⬝ E10) (Z :: L) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, h1, orb_S_apps]; rfl
  have h3 : orb 3 u = apps (S ⬝ E10 ⬝ D10 ⬝ Z) L := by
    rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, h2, orb_S_apps]; rfl
  have h4 : orb 4 u = apps (S ⬝ S ⬝ SS ⬝ SS) (Z :: (D10 ⬝ Z) :: L) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, h3, orb_S_apps]; rfl
  have h5 : orb 5 u = apps (S ⬝ SS ⬝ (SS ⬝ SS) ⬝ Z) ((D10 ⬝ Z) :: L) := by
    rw [show (5 : Nat) = 4 + 1 from rfl, orb_add 4 1, h4, orb_S_apps]; rfl
  have h6 : orb 6 u = apps (S ⬝ S ⬝ Z ⬝ (SS ⬝ SS ⬝ Z)) ((D10 ⬝ Z) :: L) := by
    rw [show (6 : Nat) = 5 + 1 from rfl, orb_add 5 1, h5, orb_S_apps]
  let Q1 := Z ⬝ (SS ⬝ SS ⬝ Z)
  have h7 : orb 7 u = apps (S ⬝ (SS ⬝ SS ⬝ Z) ⬝ Q1 ⬝ (D10 ⬝ Z)) L := by
    rw [show (7 : Nat) = 6 + 1 from rfl, orb_add 6 1, h6, orb_S_apps]; rfl
  have h8 : orb 8 u = apps (S ⬝ S ⬝ SS ⬝ Z) ((D10 ⬝ Z) :: (Q1 ⬝ (D10 ⬝ Z)) :: L) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, orb_add 7 1, h7, orb_S_apps]; rfl
  have h9 : orb 9 u = apps (S ⬝ Z ⬝ (SS ⬝ Z) ⬝ (D10 ⬝ Z)) ((Q1 ⬝ (D10 ⬝ Z)) :: L) := by
    rw [show (9 : Nat) = 8 + 1 from rfl, orb_add 8 1, h8, orb_S_apps]; rfl
  let L10 : List Term := (SS ⬝ Z ⬝ (D10 ⬝ Z)) :: (Q1 ⬝ (D10 ⬝ Z)) :: L
  have h10 : orb 10 u = apps (iterD10 (m + 1) (D10 ⬝ SS) ⬝ (D10 ⬝ Z)) L10 := by
    rw [show (10 : Nat) = 9 + 1 from rfl, orb_add 9 1, h9, orb_S_apps, ← iterD10_succ_eq (m + 1)]; rfl
  have s0 : spineLen (orb 0 u) = 5 + L.length := by rw [h0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s1 : spineLen (orb 1 u) = 4 + L.length := by rw [h1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s2 : spineLen (orb 2 u) = 4 + L.length := by rw [h2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s3 : spineLen (orb 3 u) = 3 + L.length := by rw [h3, spineLen_apps_add]; rfl
  have s4 : spineLen (orb 4 u) = 5 + L.length := by rw [h4, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s5 : spineLen (orb 5 u) = 4 + L.length := by rw [h5, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s6 : spineLen (orb 6 u) = 4 + L.length := by rw [h6, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s7 : spineLen (orb 7 u) = 3 + L.length := by rw [h7, spineLen_apps_add]; rfl
  have s8 : spineLen (orb 8 u) = 5 + L.length := by rw [h8, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1 + 1) = 5 + L.length; omega
  have s9 : spineLen (orb 9 u) = 4 + L.length := by rw [h9, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (L.length + 1) = 4 + L.length; omega
  have s10 : spineLen (orb 10 u) = 6 + L.length := by
    rw [h10, spineLen_apps_add]; simp only [L10, List.length_cons]
    have hsp' : spineLen (iterD10 (m + 1) (D10 ⬝ SS)) = 3 := rfl
    show spineLen (iterD10 (m + 1) (D10 ⬝ SS)) + 1 + (L.length + 1 + 1) = 6 + L.length; omega
  have hd_intro : DeltaLe2 u 10 := by
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)
  -- Unwind `m + 1` layers of `D10` (`2 * (m + 1)` steps, `DeltaLe2`):
  obtain ⟨R1, hunw, hdunw⟩ := w10_unwind (m + 1) (D10 ⬝ Z) L10
  -- Note `R1 ++ L10` is nonempty (`L10` has ≥ 2 elements), so we can peel the head element `x0`!
  have hne : (R1 ++ L10) ≠ [] := by simp [L10]
  cases htail : R1 ++ L10 with
  | nil => exact absurd htail hne
  | cons x0 rest =>
    have hmid : orb (2 * m + 12) u = apps (D10 ⬝ SS ⬝ (D10 ⬝ Z)) (x0 :: rest) := by
      rw [show 2 * m + 12 = 10 + 2 * (m + 1) by omega, orb_add 10 (2 * (m + 1)), h10, hunw, htail]
    have hd_mid : DeltaLe2 u (2 * m + 12) := by
      rw [show 2 * m + 12 = 10 + 2 * (m + 1) by omega]
      exact deltaLe2_add hd_intro (by rw [h10]; exact hdunw)
    -- Final 4 steps from `v := apps (D10 ⬝ SS ⬝ (D10 ⬝ Z)) (x0 :: rest)`:
    let v := apps (D10 ⬝ SS ⬝ (D10 ⬝ Z)) (x0 :: rest)
    let Y := D10 ⬝ Z
    have f0 : orb 0 v = apps (S ⬝ S ⬝ E10 ⬝ SS) (Y :: x0 :: rest) := rfl
    have f1 : orb 1 v = apps (S ⬝ SS ⬝ (E10 ⬝ SS) ⬝ Y) (x0 :: rest) := by
      show orb 1 (apps (S ⬝ S ⬝ E10 ⬝ SS) (Y :: x0 :: rest)) = _
      rw [orb_S_apps]; rfl
    have f2 : orb 2 v = apps (S ⬝ S ⬝ Y ⬝ (E10 ⬝ SS ⬝ Y)) (x0 :: rest) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, orb_add 1 1, f1, orb_S_apps]
    have f3 : orb 3 v = apps (S ⬝ (E10 ⬝ SS ⬝ Y) ⬝ (Y ⬝ (E10 ⬝ SS ⬝ Y)) ⬝ x0) rest := by
      rw [show (3 : Nat) = 2 + 1 from rfl, orb_add 2 1, f2, orb_S_apps]; rfl
    have f4 : orb 4 v = apps (stageTerm10 (m + 1)) (x0 :: (Y ⬝ (E10 ⬝ SS ⬝ Y) ⬝ x0) :: rest) := by
      rw [show (4 : Nat) = 3 + 1 from rfl, orb_add 3 1, f3, orb_S_apps]; rfl
    have fs0 : spineLen (orb 0 v) = 5 + rest.length := by rw [f0, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (rest.length + 1 + 1) = 5 + rest.length; omega
    have fs1 : spineLen (orb 1 v) = 4 + rest.length := by rw [f1, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (rest.length + 1) = 4 + rest.length; omega
    have fs2 : spineLen (orb 2 v) = 4 + rest.length := by rw [f2, spineLen_apps_add]; simp only [List.length_cons]; show 3 + (rest.length + 1) = 4 + rest.length; omega
    have fs3 : spineLen (orb 3 v) = 3 + rest.length := by rw [f3, spineLen_apps_add]; rfl
    have fs4 : spineLen (orb 4 v) = 7 + rest.length := by
      rw [f4, spineLen_apps_add]; simp only [List.length_cons]
      show 5 + (rest.length + 1 + 1) = 7 + rest.length; omega
    have hdf : DeltaLe2 v 3 := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> (simp only [Nat.reduceAdd]; omega)
    -- Extract the prefix of `x0 :: ... :: rest` before `L`:
    -- Wait: `x0 :: rest = R1 ++ (SS ⬝ Z ⬝ Y) :: (Q1 ⬝ Y) :: L`, so we just witness `R'` cleanly!
    have hrest_eq : ∃ R_tail : List Term, x0 :: (Y ⬝ (E10 ⬝ SS ⬝ Y) ⬝ x0) :: rest = R_tail ++ L := by
      cases R1 with
      | nil =>
        simp only [List.nil_append, L10, List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        exact ⟨[SS ⬝ Z ⬝ Y, Y ⬝ (E10 ⬝ SS ⬝ Y) ⬝ (SS ⬝ Z ⬝ Y), Q1 ⬝ Y], rfl⟩
      | cons r0 rs =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        exact ⟨r0 :: (Y ⬝ (E10 ⬝ SS ⬝ Y) ⬝ r0) :: rs ++ [SS ⬝ Z ⬝ Y, Q1 ⬝ Y], by simp [L10]; rfl⟩
    obtain ⟨R_tail, hR_tail⟩ := hrest_eq
    refine ⟨R_tail, ?_, ?_, ?_⟩
    · rw [show 2 * m + 16 = (2 * m + 12) + 4 by omega, orb_add (2 * m + 12) 4, hmid, f4, hR_tail]
    · rw [show 2 * m + 15 = (2 * m + 12) + 3 by omega]
      exact deltaLe2_add hd_mid (by rw [hmid]; exact hdf)
    · unfold IsDelta
      rw [show 2 * m + 15 + 1 = (2 * m + 12) + 4 by omega,
          show 2 * m + 15 = (2 * m + 12) + 3 by omega,
          orb_add (2 * m + 12) 4, orb_add (2 * m + 12) 3, hmid, fs4, fs3]
      omega

set_option maxRecDepth 4096 in
theorem w10_init18 : ∃ L₀ : List Term, orb 18 w10 = apps (stageTerm10 0) L₀ := by
  have hchk : ((headArgs (orb 18 w10)).1 == S &&
      (headArgs (orb 18 w10)).2.take 5 == [S, S ⬝ S, S ⬝ S, S ⬝ S, iterD10 2 (S ⬝ S)]) = true := by
    decide
  have happ := apps_headArgs (orb 18 w10)
  generalize headArgs (orb 18 w10) = p at hchk happ
  have hp1 : p.1 = S := by simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
  have hp2 : p.2.take 5 = [S, S ⬝ S, S ⬝ S, S ⬝ S, iterD10 2 (S ⬝ S)] := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
  refine ⟨p.2.drop 5, ?_⟩
  have hsplit : p.2 = [S, S ⬝ S, S ⬝ S, S ⬝ S, iterD10 2 (S ⬝ S)] ++ p.2.drop 5 := by
    rw [← hp2, List.take_append_drop]
  rw [← happ, hp1, hsplit]; rfl

def stageStep10 : Nat → Nat
  | 0 => 18
  | m + 1 => stageStep10 m + (2 * m + 16)

theorem w10_stage_orbit : ∀ m : Nat, ∃ L : List Term, orb (stageStep10 m) w10 = apps (stageTerm10 m) L
  | 0 => w10_init18
  | m + 1 => by
    rcases w10_stage_orbit m with ⟨L, hL⟩
    rcases w10_stage_step m L with ⟨R, hR, _, _⟩
    exact ⟨R ++ L, by rw [stageStep10, orb_add, hL]; exact hR⟩

def marker10 (m : Nat) : Nat := stageStep10 m + (2 * m + 15)

/-- **10-Leaf `w10` Non-Periodicity (`w10_not_eventually_periodic`)**:
the spine-length delta sequence of `w10 := S S (S S) (S S) (S S) (S S)` is not eventually periodic
(exact `Δ = +4` spike gaps `16, 18, 20, 22, ...`). -/
theorem w10_not_eventually_periodic : ¬ EventuallyPeriodicDelta w10 := by
  apply not_epd_of_delta_markers w10 4 (by omega) marker10
  · intro m
    have hge : ∀ k, k ≤ stageStep10 k := fun k => by
      induction k with
      | zero => simp [stageStep10]
      | succ j ih => simp only [stageStep10]; omega
    exact Nat.le_trans (hge m) (by simp only [marker10]; omega)
  · intro m
    rcases w10_stage_orbit m with ⟨L, hL⟩
    rcases w10_stage_step m L with ⟨_, _, _, hsp⟩
    unfold IsDelta at hsp ⊢
    rw [show marker10 m + 1 = stageStep10 m + (2 * m + 15 + 1) by simp only [marker10]; omega,
        show marker10 m = stageStep10 m + (2 * m + 15) from rfl,
        orb_add (stageStep10 m) (2 * m + 15 + 1), orb_add (stageStep10 m) (2 * m + 15), hL]
    exact hsp
  · intro m j hj1 hjlt hsp
    have hpos : marker10 m + j = stageStep10 (m + 1) + (j - 1) := by
      simp only [marker10, stageStep10]; omega
    have hlt' : j - 1 < 2 * (m + 1) + 15 := by
      simp only [marker10, stageStep10] at hjlt; omega
    rcases w10_stage_orbit (m + 1) with ⟨L, hL⟩
    rcases w10_stage_step (m + 1) L with ⟨_, _, hd1, _⟩
    have hd := hd1 (j - 1) hlt'
    unfold IsDelta at hsp
    rw [hpos, show stageStep10 (m + 1) + (j - 1) + 1 = stageStep10 (m + 1) + (j - 1 + 1) by omega,
        orb_add (stageStep10 (m + 1)) (j - 1 + 1), orb_add (stageStep10 (m + 1)) (j - 1), hL] at hsp
    omega
  · intro G
    refine ⟨G, Nat.le_refl G, ?_⟩
    simp only [marker10, stageStep10]; omega

/-! ## Section 8: Complete 15/15 Minimal 8-Leaf `fold = 36` Non-Periodicity Theorem -/

/-- `bot8_12 = SDynamicsMin.w8` is not eventually periodic (`SDynamicsMin.w8_not_eventually_periodic`). -/
theorem bot8_12_not_eventually_periodic : ¬ EventuallyPeriodicDelta bot8_12 :=
  SDynamicsMin.w8_not_eventually_periodic

/-- **Complete 15/15 Minimal 8-Leaf `fold = 36` Non-Periodicity (`all_bot8_not_eventually_periodic`)**:
EVERY closed pure-`S` hnf-less term of minimal size `leaves t = 8` (`fold t = 36`, all 15 terms in
`SDynamicsSharp.bot8Terms`) has a non-eventually-periodic spine-length delta sequence — establishing
together with `SDynamicsSharp.le_seven_eventually_periodic` that **size 8 is a sharp dynamical phase
transition where 0 out of 15 minimal `fold = 36` terms are eventually periodic**! -/
theorem all_bot8_not_eventually_periodic {t : Term} (ht : PureS t) (h8 : leaves t = 8)
    (h36 : fold t = 36) : ¬ EventuallyPeriodicDelta t := by
  have hmem := mem_bot8Terms ht h8 h36
  obtain ⟨m3, m6, m8, m10, m11, m13, m14⟩ := bot8_orbit_merges
  simp only [bot8Terms, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bot8_0_not_eventually_periodic
  · exact bot8_1_not_eventually_periodic
  · exact bot8_2_not_eventually_periodic
  · exact not_epd_of_orb m3 bot8_0_not_eventually_periodic
  · exact bot8_4_not_eventually_periodic
  · exact bot8_5_not_eventually_periodic
  · exact not_epd_of_orb m6 bot8_4_not_eventually_periodic
  · exact bot8_7_not_eventually_periodic
  · exact not_epd_of_orb m8 bot8_2_not_eventually_periodic
  · exact bot8_9_not_eventually_periodic
  · exact not_epd_of_orb m10 bot8_5_not_eventually_periodic
  · exact not_epd_of_orb m11 bot8_4_not_eventually_periodic
  · exact bot8_12_not_eventually_periodic
  · exact not_epd_of_orb m13 bot8_9_not_eventually_periodic
  · exact not_epd_of_orb m14 bot8_12_not_eventually_periodic

/-- Corollary: no minimal 8-leaf `fold = 36` closed pure-`S` term has an eventually periodic
`spineLen (orb n t)` sequence. -/
theorem all_bot8_spineLen_not_eventually_periodic {t : Term} (ht : PureS t) (h8 : leaves t = 8)
    (h36 : fold t = 36) :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n → spineLen (orb (n + p) t) = spineLen (orb n t) :=
  fun h => all_bot8_not_eventually_periodic ht h8 h36 (eventuallyPeriodicDelta_of_spineLen h)

/-- Combined summary theorem for `Ski.SDynamicsAtlas8`. -/
theorem atlas8_summary :
    (∀ t, PureS t → leaves t = 8 → fold t = 36 → ¬ EventuallyPeriodicDelta t) ∧
    (¬ EventuallyPeriodicDelta w10) :=
  ⟨fun _ ht h8 h36 => all_bot8_not_eventually_periodic ht h8 h36, w10_not_eventually_periodic⟩

end SDynamicsAtlas8
