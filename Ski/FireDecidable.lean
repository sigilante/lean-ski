import Ski.FireSemidec
import Ski.InfNF
import Ski.Conv
import Ski.Ncfp
open Term

/-!
# Decidability & Impossibility Results for Rational-Observer Firing (`Univwild.Fire`)

This module attacks the remaining pure-`S` universality frontier in `Ski.Univwild` (`TreeAut`,
`Fire ω a t`, `Eternal`, `Package.Witnesses`) and `Ski.FireSemidec`:

1. **General Eternity-Certificate Engine (`certT`, `cert_semidec`)**:
   For any rational observer `A : TreeAut α` (`[DecidableEq α]`), letter `a : α`, and stopping
   automaton `B : TreeAut Bool`, the predicate
   `Cert A a B t := ∃ K, B.obs (orb K t) = true ∧ ∀ n ≤ K, A.obs (orb n t) ≠ a`
   is `SemiDec` in `Univwild`'s SKI model (proved constructively via a two-branch twin of
   `FireSemidec.srT` that self-loops on `A.obs v = a` and halts at `K` on `B.obs v = true`).

2. **Baseline Reduction — All 37 HNF Blocks (`fire_bounded_of_hnf`, `witnesses_needs_bot_eternal`)**:
   * For every closed pure-`S` `t` with `fold t ≠ 36`, the head run `orb · t` terminates at an
     HNF `H` in finitely many steps `K`, so `Fire ω a t ↔ ∃ n ≤ K, ω (orb n t) = a` for every
     observer `ω`.
   * Instantiating `Cert` with `pureHnfAut` (`B.obs v = true ↔ PureS v ∧ IsHnf v`) yields a sound
     certificate system for all eternal HNF pure-`S` terms; by `Univwild.uncertifiable`, every
     witnessing `Package` must admit an **hnf-less eternal pure-`S` term** (`fold t = 36`).

3. **S-Model Observer Impossibility (`fire_smodel_iff_init`, `no_package_of_smodel`)**:
   * Any `TreeAut α` satisfying the `S`-law (`IsSModel A`) is invariant along `orb n t` on closed
     pure-`S` terms, so `Fire A.obs a t ↔ A.obs t = a`.
   * Instantiating `Cert` with `pureSAut` (`B.obs v = true ↔ PureS v`) and applying
     `Univwild.not_universal_of_certifiable` proves **no `Package` with an `S`-model observer can
     witness pure-`S` universality**.

4. **Depth-Bounded Observer Collapse on ALL Closed Pure `S` (`cut_eventually_const`,
   `fire_bounded_of_depth_obs`, `no_package_of_depth_obs`)**:
   * Using `Conv.reach_frame` and `InfNF.steps_bot_fun`, every hnf-less closed pure-`S` term
     `t` (`fold t = 36`) reaches `apps f L` with `fold f = 36` and `L.length = d` in finitely
     many steps `K`, after which all `d` right arguments `L` are frozen forever (`reach_bot_depth`),
     and `InfNF.cut d (apps g L)` is independent of `g` (`cut_apps_indep`).
   * Hence `InfNF.cut d (orb n t)` is **eventually constant** for **every** closed pure-`S` `t`
     (both HNF and hnf-less!), and `Fire ω a t ↔ ∃ n ≤ K, ω (orb n t) = a` for every depth-`d`
     observer `ω v = g (InfNF.cut d v)`.
   * Building a finite stopping automaton `stopAut d : TreeAut Bool` (detecting
     `PureS v ∧ (IsHnf v ∨ ∃ f L, v = apps f L ∧ fold f = 36 ∧ d ≤ L.length)`) gives a complete
     `SoundCert` via `Cert p.aut p.a (stopAut d)`, proving **`no_package_of_depth_obs`**:
     **no `Univwild.Package` whose observer factors through `InfNF.cut d` (for any `d : Nat`) can
     witness pure-`S` universality**.
-/

namespace FireDecidable
open HnfS HnfSound Conv Ncfp Univwild Univ Requote FireSemidec
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)
open NoLift (boolT)

/-! ## Section 1: General Eternity-Certificate Engine (`certT`, `cert_semidec`) -/

/-- `Cert A a B t`: along the head orbit of `t`, `B` accepts at some step `K` without `A` firing
at any step `n ≤ K`. -/
def Cert {α : Type} (A : TreeAut α) (a : α) (B : TreeAut Bool) (t : Term) : Prop :=
  ∃ K, B.obs (orb K t) = true ∧ ∀ n, n ≤ K → A.obs (orb n t) ≠ a

section CertEngine
variable {α : Type} [DecidableEq α] (A : TreeAut α) (a : α) (B : TreeAut Bool)

/-- `cert r q = obsA q (I (r q)) (obsB q K (I (r (nxt q))))`, over `r` (0), `q` (1). -/
def certBody : OTerm :=
  (obsC A a).toO ⬝ₒ .var 1
    ⬝ₒ (I.toO ⬝ₒ (.var 0 ⬝ₒ .var 1))
    ⬝ₒ ((obsC B true).toO ⬝ₒ .var 1 ⬝ₒ K.toO ⬝ₒ (I.toO ⬝ₒ (.var 0 ⬝ₒ (nxtC.toO ⬝ₒ .var 1))))

def certStep : Term := toTerm (absN [0, 1] (certBody A a B))

def certT : Term := fixSelf (certStep A a B) (fixB (certStep A a B))

theorem certT_unroll : WSteps (certT A a B) (certStep A a B ⬝ certT A a B) := by
  have h := (fixSelf_unroll (F := certStep A a B) (Steps.refl (fixB (certStep A a B)))).weak
  have hI : WSteps (fixSelf (certStep A a B) (I ⬝ fixB (certStep A a B))) (certT A a B) :=
    WSteps.right _ (.single (.I _))
  exact h.trans (WSteps.right _ hI)

theorem certT_case (q : Term) :
    WSteps (certT A a B ⬝ q)
      (obsC A a ⬝ q ⬝ (I ⬝ (certT A a B ⬝ q)) ⬝
        (obsC B true ⬝ q ⬝ K ⬝ (I ⬝ (certT A a B ⬝ (nxtC ⬝ q))))) := by
  have h := absN_beta_close [0, 1] (certBody A a B) (fun _ => K) [certT A a B, q] rfl
  simp only [certBody, OTerm.close, close_toO, appT] at h
  exact (WSteps.left _ (certT_unroll A a B)).trans h

theorem certT_loop {t : Term} (hA : A.obs t = a) :
    WSteps (certT A a B ⬝ quoteT t) (I ⬝ (certT A a B ⬝ quoteT t)) := by
  refine (certT_case A a B _).trans ((WSteps.left _ (WSteps.left _ (obsC_spec A a t))).trans ?_)
  rw [decide_eq_true hA]
  exact .single (.K _ _)

theorem certT_halt {t : Term} (hA : A.obs t ≠ a) (hB : B.obs t = true) :
    WSteps (certT A a B ⬝ quoteT t) K := by
  refine (certT_case A a B _).trans ((WSteps.left _ (WSteps.left _ (obsC_spec A a t))).trans ?_)
  rw [decide_eq_false hA]
  refine .step (.left _ (.K _ _)) (.step (.I _) ?_)
  refine (WSteps.left _ (WSteps.left _ (obsC_spec B true t))).trans ?_
  rw [decide_eq_true hB]
  exact .single (.K _ _)

theorem certT_next {t : Term} (hA : A.obs t ≠ a) (hB : B.obs t ≠ true) :
    WSteps (certT A a B ⬝ quoteT t) (I ⬝ (certT A a B ⬝ quoteT (nxt t))) := by
  refine (certT_case A a B _).trans ((WSteps.left _ (WSteps.left _ (obsC_spec A a t))).trans ?_)
  rw [decide_eq_false hA]
  refine .step (.left _ (.K _ _)) (.step (.I _) ?_)
  refine (WSteps.left _ (WSteps.left _ (obsC_spec B true t))).trans ?_
  rw [decide_eq_false hB]
  exact .step (.left _ (.K _ _)) (.step (.I _) (WSteps.right _ (WSteps.right _ (nxtC_spec t))))

theorem certT_complete : ∀ (k : Nat) (t : Term),
    B.obs (orb k t) = true → (∀ n, n ≤ k → A.obs (orb n t) ≠ a) →
    WSteps (certT A a B ⬝ quoteT t) K
  | 0, t, hB, hA => certT_halt A a B (hA 0 (Nat.le_refl 0)) hB
  | k + 1, t, hB, hA => by
    have hA0 : A.obs t ≠ a := hA 0 (Nat.zero_le _)
    by_cases hB0 : B.obs t = true
    · exact certT_halt A a B hA0 hB0
    · refine (certT_next A a B hA0 hB0).trans (.step (.I _) ?_)
      exact certT_complete k (nxt t) hB (fun n hn => hA (n + 1) (Nat.succ_le_succ hn))

theorem cert_sound : ∀ (k m : Nat), m ≤ k → ∀ (t w : Term),
    StepsN m (certT A a B ⬝ quoteT t) w → Whnf w → Cert A a B t := by
  intro k
  induction k with
  | zero =>
    intro m hm t w hw ww
    by_cases hA0 : A.obs t = a
    · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (certT_loop A a B hA0) hw ww
      obtain ⟨m2, _, hm2, _, _⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
      exact absurd (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm)) (Nat.not_lt_zero _)
    · by_cases hB0 : B.obs t = true
      · exact ⟨0, hB0, fun n hn => by rw [Nat.le_zero.mp hn]; exact hA0⟩
      · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (certT_next A a B hA0 hB0) hw ww
        obtain ⟨m2, _, hm2, _, _⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
        exact absurd (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm)) (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm t w hw ww
    by_cases hA0 : A.obs t = a
    · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (certT_loop A a B hA0) hw ww
      obtain ⟨m2, w2, hm2, h2, ww2⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
      obtain ⟨K, _, hAK⟩ := ih m2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm))) t w2 h2 ww2
      exact absurd hA0 (hAK 0 (Nat.zero_le K))
    · by_cases hB0 : B.obs t = true
      · exact ⟨0, hB0, fun n hn => by rw [Nat.le_zero.mp hn]; exact hA0⟩
      · obtain ⟨m1, w1, hm1, h1, ww1⟩ := StepsN.wtail (certT_next A a B hA0 hB0) hw ww
        obtain ⟨m2, w2, hm2, h2, ww2⟩ := StepsN.wtail_lt (Step.I _) (WSteps.refl _) h1 ww1
        obtain ⟨K, hBK, hAK⟩ := ih m2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm2 (Nat.le_trans hm1 hm))) (nxt t) w2 h2 ww2
        refine ⟨K + 1, hBK, fun n hn => ?_⟩
        cases n with
        | zero => exact hA0
        | succ n' => exact hAK n' (Nat.le_of_succ_le_succ hn)

/-- **`Cert A a B` is `SemiDec`** for every `A : TreeAut α` (`[DecidableEq α]`), `a : α`, and
`B : TreeAut Bool`. -/
theorem cert_semidec : SemiDec (Cert A a B) := by
  refine ⟨certT A a B, fun t => ⟨fun ⟨k, hB, hA⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · exact (halts_iff (certT_complete A a B k t hB hA)).2 ⟨K, .refl _, .K⟩
  · obtain ⟨m, hm⟩ := hv.1.counted
    exact cert_sound A a B m m (Nat.le_refl m) t v hm hv.2

end CertEngine

/-! ## Section 2: Bridge between `HeadRec.Steps`, `Hd`, and `orb` on closed pure-`S` terms -/

theorem hdS_of_pureS : ∀ {t : Term}, PureS t → ParityReader.hdS t = true
  | .S, _ => rfl
  | .app f _, .app hf _ => hdS_of_pureS (t := f) hf

theorem step?_of_step : ∀ {t u : Term}, PureS t → Step t u → step? t = some u
  | _, _, _, .S a b c => rfl
  | _, _, .app hf _, .left z s => by
    have ih := step?_of_step hf s
    simp [step?, ih]

theorem step?_none_of_hnf : ∀ {t : Term}, IsHnf t → step? t = none
  | _, .inl rfl => rfl
  | _, .inr (.inl ⟨_, rfl⟩) => rfl
  | _, .inr (.inr ⟨_, _, rfl⟩) => rfl

theorem step_of_step?_some : ∀ {t u : Term}, PureS t → step? t = some u → Step t u
  | .S, _, _, h => by cases h
  | .app f z, u, .app hf _, h => by
    simp only [step?] at h
    cases h1 : step? f with
    | some f' =>
      rw [h1] at h
      injection h with e
      rw [← e]
      exact .left z (step_of_step?_some hf h1)
    | none =>
      rw [h1] at h
      cases f with
      | S => cases h
      | K => exact absurd hf PureS.not_K
      | I => exact absurd hf PureS.not_I
      | app f₁ b =>
        cases f₁ with
        | S => cases h
        | K => exact absurd hf.app_inv.1 PureS.not_K
        | I => exact absurd hf.app_inv.1 PureS.not_I
        | app f₂ a =>
          cases f₂ with
          | S =>
            injection h with e
            rw [← e]
            exact .S a b z
          | K => exact absurd hf.app_inv.1.app_inv.1 PureS.not_K
          | I => exact absurd hf.app_inv.1.app_inv.1 PureS.not_I
          | app _ _ => cases h

theorem nxt_of_hnf {t : Term} (h : IsHnf t) : nxt t = t := by
  simp [nxt, step?_none_of_hnf h]

theorem orb_add (m n : Nat) (t : Term) : orb (m + n) t = orb n (orb m t) := by
  induction m generalizing t with
  | zero => simp [orb]
  | succ m ih =>
    rw [Nat.succ_add]
    show orb (m + n) (nxt t) = orb n (orb m (nxt t))
    exact ih (nxt t)

theorem orb_const_of_hnf {t : Term} (h : IsHnf t) : ∀ n, orb n t = t
  | 0 => rfl
  | n + 1 => by simp [orb, nxt_of_hnf h, orb_const_of_hnf h n]

theorem steps_to_hd {t u : Term} (ht : PureS t) (h : Steps t u) : ∃ k, Hd k t u := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | @step t t' u s _ ih =>
    obtain ⟨k, hk⟩ := ih (wstep_pure s.weak ht).1
    exact ⟨k + 1, .step (step?_of_step ht s) (hdS_of_pureS ht) hk⟩

theorem hd_to_steps {n : Nat} {t u : Term} (ht : PureS t) (h : Hd n t u) : Steps t u := by
  induction h with
  | refl => exact .refl _
  | @step _ t t₁ t' h1 _ _ ih =>
    have s : Step t t₁ := step_of_step?_some ht h1
    exact .step s (ih (wstep_pure s.weak ht).1)

theorem orb_to_steps {t : Term} (ht : PureS t) (n : Nat) : Steps t (orb n t) := by
  obtain ⟨m, hm⟩ := hd_of_orb n t
  exact hd_to_steps ht hm

theorem orb_pure {t : Term} (ht : PureS t) (n : Nat) : PureS (orb n t) :=
  InfNF.steps_pure ht (orb_to_steps ht n)

/-! ## Section 3: S-Model Observer Impossibility (`no_package_of_smodel`) -/

/-- A `TreeAut` is an `S`-model when its application satisfies the `S`-law. -/
def IsSModel {α : Type} (A : TreeAut α) : Prop :=
  ∀ x y z : Fin A.N, A.app (A.app (A.app A.qS x) y) z = A.app (A.app x z) (A.app y z)

theorem eval_step_smodel {α : Type} {A : TreeAut α} (hM : IsSModel A) {t u : Term}
    (ht : PureS t) (s : Step t u) : A.eval u = A.eval t := by
  induction s with
  | S x y z => exact (hM (A.eval x) (A.eval y) (A.eval z)).symm
  | K _ _ => exact absurd ht.app_inv.1.app_inv.1 PureS.not_K
  | I _ => exact absurd ht.app_inv.1 PureS.not_I
  | left z _ ih =>
    show A.app (A.eval _) (A.eval z) = A.app (A.eval _) (A.eval z)
    rw [ih ht.app_inv.1]

theorem eval_steps_smodel {α : Type} {A : TreeAut α} (hM : IsSModel A) {t u : Term}
    (ht : PureS t) (h : Steps t u) : A.eval u = A.eval t := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (ih (wstep_pure s.weak ht).1).trans (eval_step_smodel hM ht s)

/-- On closed pure-`S` terms, firing an `S`-model observer is decided at step `0`. -/
theorem fire_smodel_iff_init {α : Type} {A : TreeAut α} (hM : IsSModel A) (a : α)
    {t : Term} (ht : PureS t) : Fire A.obs a t ↔ A.obs t = a := by
  rw [fire_iff]
  constructor
  · rintro ⟨n, hn⟩
    have e := eval_steps_smodel hM ht (orb_to_steps ht n)
    show A.out (A.eval t) = a
    rw [← e]; exact hn
  · intro h0; exact ⟨0, h0⟩

/-- 2-state `TreeAut Bool` recognizing `PureS`: state `0` = `PureS`, state `1` = contains `K`/`I`. -/
def pureSAut : TreeAut Bool where
  N := 2
  qS := ⟨0, by decide⟩
  qK := ⟨1, by decide⟩
  qI := ⟨1, by decide⟩
  app := fun x y => if x.val = 0 ∧ y.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  out := fun x => decide (x.val = 0)

theorem pureSAut_eval_app (f x : Term) :
    (pureSAut.eval (f ⬝ x)).val =
    if (pureSAut.eval f).val = 0 ∧ (pureSAut.eval x).val = 0 then 0 else 1 := by
  change (if (pureSAut.eval f).val = 0 ∧ (pureSAut.eval x).val = 0
    then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩).val = _
  split <;> rfl

theorem pureSAut_iff : ∀ t : Term, pureSAut.obs t = true ↔ PureS t := by
  have key : ∀ t : Term, (pureSAut.eval t).val = 0 ↔ PureS t := by
    intro t
    induction t with
    | S => constructor <;> intro _; exact .S; rfl
    | K => constructor <;> intro h; cases h; exact absurd h PureS.not_K
    | I => constructor <;> intro h; cases h; exact absurd h PureS.not_I
    | app f x ihf ihx =>
      rw [pureSAut_eval_app]
      constructor
      · intro h
        split at h
        · rename_i hc; exact .app (ihf.mp hc.1) (ihx.mp hc.2)
        · cases h
      · intro h
        have h1 := ihf.mpr h.app_inv.1
        have h2 := ihx.mpr h.app_inv.2
        simp [h1, h2]
  intro t
  change decide ((pureSAut.eval t).val = 0) = true ↔ PureS t
  rw [decide_eq_true_eq, key]

/-- **No `S`-model observer can witness pure-`S` universality**. -/
theorem no_package_of_smodel {α : Type} [DecidableEq α] (A : TreeAut α) (a : α)
    (hM : IsSModel A) : ¬ ∃ p : Package α, p.aut = A ∧ p.a = a ∧ p.Witnesses := by
  rintro ⟨p, hA, ha, hw⟩
  have hsound : SoundCert A.obs a (Cert A a pureSAut) := by
    refine ⟨cert_semidec A a pureSAut, ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    have hpK : PureS (orb K t) := (pureSAut_iff _).mp hBK
    have hK_not : A.obs (orb K t) ≠ a := hAK K (Nat.le_refl K)
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [eorb] at hn
      have e := eval_steps_smodel hM hpK (orb_to_steps hpK (n - K))
      apply hK_not
      show A.out (A.eval (orb K t)) = a
      rw [← e]; exact hn
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal A.obs a t → Cert A a pureSAut t := by
    intro t ht het
    refine ⟨0, (pureSAut_iff t).mpr ht, fun n hn => ?_⟩
    rw [Nat.le_zero.mp hn]
    exact fun h0 => het ((fire_iff A.obs a t).mpr ⟨0, h0⟩)
  exact not_universal_of_certifiable A.obs a hsound hcomp
    ⟨p, by show p.aut.obs = A.obs; rw [hA], ha, hw⟩

/-! ## Section 4: Baseline Reduction — All 37 HNF Blocks (`fold t ≠ 36`) -/

/-- **Baseline reduction on all 37 HNF blocks**: for every `PureS t` with `fold t ≠ 36`, the head
run terminates at an HNF `H` in `K` steps, so `Fire ω a t ↔ ∃ n ≤ K, ω (orb n t) = a`. -/
theorem fire_bounded_of_hnf {α : Type} (ω : Term → α) {t : Term} (ht : PureS t)
    (h36 : fold t ≠ 36) :
    ∃ K H, Hd K t H ∧ IsHnf H ∧ (∀ n, K ≤ n → orb n t = H) ∧
      ∀ a, Fire ω a t ↔ ∃ n, n ≤ K ∧ ω (orb n t) = a := by
  obtain ⟨H, hs, hT⟩ := Conv.reach_frame ht
  have hH : IsHnf H := by
    rcases hT with hH | ⟨f₁, w₁, rfl, hf₁36⟩
    · exact hH
    · have h1 := InfNF.steps_fold ht hs
      have h2 := Full.fold_frame (InfNF.steps_pure ht hs).app_inv.2 hf₁36
      exact absurd (h1.symm.trans h2) h36
  obtain ⟨K, hK⟩ := steps_to_hd ht hs
  have eK : orb K t = H := orb_of_hd hK
  have hconst : ∀ n, K ≤ n → orb n t = H := by
    intro n hn
    have : orb n t = orb (n - K) (orb K t) := by
      rw [← orb_add, Nat.add_sub_of_le hn]
    rw [this, eK]
    exact orb_const_of_hnf hH (n - K)
  refine ⟨K, H, hK, hH, hconst, fun a => ?_⟩
  rw [fire_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.lt_or_ge K n with hgt | hle
    · refine ⟨K, Nat.le_refl K, ?_⟩
      rw [eK, ← hconst n (Nat.le_of_lt hgt)]
      exact hn
    · exact ⟨n, hle, hn⟩
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩

/-- 5-state `TreeAut Bool` recognizing `PureS v ∧ IsHnf v`:
states: `0` = `S`, `1` = `S a` (`PureS`), `2` = `S a b` (`PureS`), `3` = other `PureS`,
`4` = non-`PureS` sink. -/
def pureHnfAut : TreeAut Bool where
  N := 5
  qS := ⟨0, by decide⟩
  qK := ⟨4, by decide⟩
  qI := ⟨4, by decide⟩
  app := fun x y =>
    if x.val = 4 ∨ y.val = 4 then ⟨4, by decide⟩
    else if x.val = 0 then ⟨1, by decide⟩
    else if x.val = 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  out := fun x => decide (x.val = 0 ∨ x.val = 1 ∨ x.val = 2)

theorem pureHnfAut_eval_app (f x : Term) :
    (pureHnfAut.eval (f ⬝ x)).val =
    if (pureHnfAut.eval f).val = 4 ∨ (pureHnfAut.eval x).val = 4 then 4
    else if (pureHnfAut.eval f).val = 0 then 1
    else if (pureHnfAut.eval f).val = 1 then 2
    else 3 := by
  change (if (pureHnfAut.eval f).val = 4 ∨ (pureHnfAut.eval x).val = 4 then (⟨4, by decide⟩ : Fin 5)
    else if (pureHnfAut.eval f).val = 0 then ⟨1, by decide⟩
    else if (pureHnfAut.eval f).val = 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩).val = _
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem pureHnfAut_spec : ∀ t : Term,
    (pureHnfAut.eval t).val = 0 ∧ t = S ∨
    (pureHnfAut.eval t).val = 1 ∧ (∃ a, PureS a ∧ t = S ⬝ a) ∨
    (pureHnfAut.eval t).val = 2 ∧ (∃ a b, PureS a ∧ PureS b ∧ t = S ⬝ a ⬝ b) ∨
    (pureHnfAut.eval t).val = 3 ∧ PureS t ∧ ¬ IsHnf t ∨
    (pureHnfAut.eval t).val = 4 ∧ ¬ PureS t := by
  intro t
  induction t with
  | S => exact .inl ⟨rfl, rfl⟩
  | K => exact .inr (.inr (.inr (.inr ⟨rfl, PureS.not_K⟩)))
  | I => exact .inr (.inr (.inr (.inr ⟨rfl, PureS.not_I⟩)))
  | app f x ihf ihx =>
    by_cases hx4 : (pureHnfAut.eval x).val = 4
    · have hnx : ¬ PureS x := by
        rcases ihx with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, h⟩
        · omega
        · omega
        · omega
        · omega
        · exact h
      exact .inr (.inr (.inr (.inr ⟨by rw [pureHnfAut_eval_app]; simp [hx4], fun h => hnx h.app_inv.2⟩)))
    · have hx : PureS x := by
        rcases ihx with ⟨_, rfl⟩ | ⟨_, a, ha, rfl⟩ | ⟨_, a, b, ha, hb, rfl⟩ | ⟨_, hp, _⟩ | ⟨e4, _⟩
        · exact .S
        · exact .app .S ha
        · exact .app (.app .S ha) hb
        · exact hp
        · exact absurd e4 hx4
      rcases ihf with ⟨ef, rfl⟩ | ⟨ef, a, ha, rfl⟩ | ⟨ef, a, b, ha, hb, rfl⟩ | ⟨ef, hf, _⟩ | ⟨ef, hnf⟩
      · exact .inr (.inl ⟨by rw [pureHnfAut_eval_app]; simp [ef, hx4], x, hx, rfl⟩)
      · exact .inr (.inr (.inl ⟨by rw [pureHnfAut_eval_app]; simp [ef, hx4], a, x, ha, hx, rfl⟩))
      · refine .inr (.inr (.inr (.inl ⟨by rw [pureHnfAut_eval_app]; simp [ef, hx4],
          .app (.app (.app .S ha) hb) hx, ?_⟩)))
        rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
        · cases e
        · cases e
        · injection e with e1 _; injection e1 with e2 _; cases e2
      · refine .inr (.inr (.inr (.inl ⟨by rw [pureHnfAut_eval_app]; simp [ef, hx4], .app hf hx, ?_⟩)))
        rintro (e | ⟨_, e⟩ | ⟨_, _, e⟩)
        · cases e
        · injection e with e1 _; rw [e1] at ef; cases ef
        · injection e with e1 _; rw [e1] at ef; rw [pureHnfAut_eval_app] at ef
          simp [show (pureHnfAut.eval S).val = 0 from rfl] at ef
          split at ef <;> omega
      · exact .inr (.inr (.inr (.inr ⟨by rw [pureHnfAut_eval_app]; simp [ef, hx4], fun h => hnf h.app_inv.1⟩)))

theorem pureHnfAut_iff (t : Term) : pureHnfAut.obs t = true ↔ PureS t ∧ IsHnf t := by
  have hobs : pureHnfAut.obs t = decide ((pureHnfAut.eval t).val = 0 ∨ (pureHnfAut.eval t).val = 1 ∨ (pureHnfAut.eval t).val = 2) := rfl
  rw [hobs, decide_eq_true_eq]
  rcases pureHnfAut_spec t with ⟨e, rfl⟩ | ⟨e, a, ha, rfl⟩ | ⟨e, a, b, ha, hb, rfl⟩ | ⟨e, _, hnh⟩ | ⟨e, hnp⟩
  · constructor <;> intro _; exact ⟨.S, .inl rfl⟩; left; exact e
  · constructor <;> intro _
    · exact ⟨.app .S ha, .inr (.inl ⟨a, rfl⟩)⟩
    · right; left; exact e
  · constructor <;> intro _
    · exact ⟨.app (.app .S ha) hb, .inr (.inr ⟨a, b, rfl⟩)⟩
    · right; right; exact e
  · constructor
    · rintro (h | h | h) <;> (rw [e] at h; cases h)
    · intro ⟨_, hh⟩; exact absurd hh hnh
  · constructor
    · rintro (h | h | h) <;> (rw [e] at h; cases h)
    · intro ⟨hp, _⟩; exact absurd hp hnp

/-- **Every witnessing `Package` must admit an hnf-less eternal pure-`S` term (`fold t = 36`)**. -/
theorem witnesses_needs_bot_eternal {α : Type} [DecidableEq α] {p : Package α} (hw : p.Witnesses) :
    ∃ t, PureS t ∧ fold t = 36 ∧ Eternal p.ω p.a t := by
  have hsound : SoundCert p.ω p.a (Cert p.aut p.a pureHnfAut) := by
    refine ⟨cert_semidec p.aut p.a pureHnfAut, ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    obtain ⟨_, hH⟩ := (pureHnfAut_iff _).mp hBK
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [eorb, orb_const_of_hnf hH] at hn
      exact hAK K (Nat.le_refl K) hn
    · exact hAK n hle hn
  obtain ⟨t, hp, het, hnc⟩ := uncertifiable hw hsound
  refine ⟨t, hp, ?_, het⟩
  rcases Nat.decEq (fold t) 36 with hne | h36
  · exfalso
    obtain ⟨K, H, hK, hH, _, _⟩ := fire_bounded_of_hnf p.ω hp hne
    apply hnc
    refine ⟨K, (pureHnfAut_iff _).mpr ⟨orb_pure hp K, (orb_of_hd hK).symm ▸ hH⟩, ?_⟩
    intro n _ hfire
    exact het ((fire_iff p.ω p.a t).mpr ⟨n, hfire⟩)
  · exact h36

/-! ## Section 5: Depth-Bounded Observer Collapse on ALL Closed Pure `S` (including `fold t = 36`) -/

/-- `InfNF.cut d (apps f L)` is independent of `f` once `d ≤ L.length`. -/
theorem cut_apps_indep : ∀ (d : Nat) (L : List Term) (f g : Term), d ≤ L.length →
    InfNF.cut d (apps f L) = InfNF.cut d (apps g L) := by
  intro d
  induction d with
  | zero => intro _ _ _ _; rfl
  | succ d ih =>
    intro L f g hlen
    rcases snoc_cases L with rfl | ⟨L₀, x, rfl⟩
    · simp at hlen
    · rw [apps_snoc, apps_snoc]
      show InfNF.PT.app (InfNF.cut d (apps f L₀)) (InfNF.cut d x) =
           InfNF.PT.app (InfNF.cut d (apps g L₀)) (InfNF.cut d x)
      have hlen' : d ≤ L₀.length := by simp at hlen; omega
      rw [ih L₀ f g hlen']

theorem pure_args_of_apps : ∀ (n : Nat) (L : List Term) {f : Term}, L.length ≤ n →
    PureS (apps f L) → ∀ x ∈ L, PureS x := by
  intro n
  induction n with
  | zero =>
    intro L _ hlen _ x hx
    cases L with
    | nil => cases hx
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L f hlen hp x hx
    rcases snoc_cases L with rfl | ⟨L₀, y, rfl⟩
    · cases hx
    · rw [apps_snoc] at hp
      rcases List.mem_append.mp hx with h1 | h2
      · exact ih L₀ (by simp at hlen; omega) hp.app_inv.1 x h1
      · simp at h2; rw [h2]; exact hp.app_inv.2

/-- `InfNF.steps_bot_fun` lifted to an arbitrary frozen argument list `L`. -/
theorem steps_bot_apps : ∀ (n : Nat) (L : List Term) {f v : Term}, L.length ≤ n →
    PureS (apps f L) → fold f = 36 → Steps (apps f L) v →
    ∃ g, v = apps g L ∧ Steps f g ∧ PureS g ∧ fold g = 36 := by
  intro n
  induction n with
  | zero =>
    intro L f v hlen hp h36 h
    cases L with
    | nil => exact ⟨v, rfl, h, InfNF.steps_pure hp h, (InfNF.steps_fold hp h).trans h36⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L f v hlen hp h36 h
    rcases snoc_cases L with rfl | ⟨L₀, w, rfl⟩
    · exact ⟨v, rfl, h, InfNF.steps_pure hp h, (InfNF.steps_fold hp h).trans h36⟩
    · rw [apps_snoc] at hp h
      have hpL₀ : PureS (apps f L₀) := hp.app_inv.1
      have hlen₀ : L₀.length ≤ n := by simp at hlen; omega
      have hbL₀ : fold (apps f L₀) = 36 :=
        fold_apps h36 L₀ (pure_args_of_apps n L₀ hlen₀ hpL₀)
      obtain ⟨g₁, ev, hs₁, _, _⟩ := InfNF.steps_bot_fun hpL₀ hbL₀ h
      obtain ⟨g, eg₁, hfg, hpg, hg36⟩ := ih L₀ hlen₀ hpL₀ h36 hs₁
      refine ⟨g, ?_, hfg, hpg, hg36⟩
      rw [apps_snoc, ev, eg₁]

/-- Every hnf-less closed pure-`S` term `t` (`fold t = 36`) reaches `apps f L` with `fold f = 36`
and `L.length = d` in finitely many head steps `K`, after which all `d` right arguments `L`
remain frozen forever. -/
theorem reach_bot_depth : ∀ (d : Nat) {t : Term}, PureS t → fold t = 36 →
    ∃ K f L, Hd K t (apps f L) ∧ PureS f ∧ fold f = 36 ∧ L.length = d ∧
      ∀ n, K ≤ n → ∃ g, orb n t = apps g L ∧ fold g = 36 := by
  intro d
  induction d with
  | zero =>
    intro t ht h36
    refine ⟨0, t, [], .refl t, ht, h36, rfl, fun n _ => ?_⟩
    exact ⟨orb n t, rfl, (InfNF.steps_fold ht (orb_to_steps ht n)).trans h36⟩
  | succ d ih =>
    intro t ht h36
    obtain ⟨K₀, f₀, L₀, hK₀, hf₀, hf₀36, hlen₀, _⟩ := ih ht h36
    obtain ⟨T, hsT, hT⟩ := Conv.reach_frame hf₀
    rcases hT with hH | ⟨f₁, w₁, eT, hf₁36⟩
    · exact absurd ((InfNF.steps_fold hf₀ hsT).trans hf₀36) (fold_hnf (InfNF.steps_pure hf₀ hsT) hH)
    · rw [eT] at hsT
      have hsAll : Steps t (apps (f₁ ⬝ w₁) L₀) :=
        (hd_to_steps ht hK₀).trans (steps_apps L₀ hsT)
      have hsAll' : Steps t (apps f₁ (w₁ :: L₀)) := hsAll
      obtain ⟨K, hK⟩ := steps_to_hd ht hsAll'
      have hpAll : PureS (apps f₁ (w₁ :: L₀)) := InfNF.steps_pure ht hsAll'
      have hf₁ : PureS f₁ := (InfNF.steps_pure hf₀ hsT).app_inv.1
      refine ⟨K, f₁, w₁ :: L₀, hK, hf₁, hf₁36, by simp [hlen₀], fun n hn => ?_⟩
      have eK : orb K t = apps f₁ (w₁ :: L₀) := orb_of_hd hK
      have eorb : orb n t = orb (n - K) (apps f₁ (w₁ :: L₀)) := by
        rw [← eK, ← orb_add, Nat.add_sub_of_le hn]
      obtain ⟨g, eg, _, _, hg36⟩ :=
        steps_bot_apps (d + 1) (w₁ :: L₀) (by simp [hlen₀]) hpAll hf₁36 (orb_to_steps hpAll (n - K))
      exact ⟨g, eorb.trans eg, hg36⟩

/-- **Eventual constancy of `InfNF.cut d` on ALL closed pure-`S` terms** (both HNF and hnf-less!). -/
theorem cut_eventually_const (d : Nat) {t : Term} (ht : PureS t) :
    ∃ K, ∀ n, K ≤ n → InfNF.cut d (orb n t) = InfNF.cut d (orb K t) := by
  rcases Nat.decEq (fold t) 36 with hne | h36
  · obtain ⟨K, H, hK, _, hconst, _⟩ := fire_bounded_of_hnf (InfNF.cut d) ht hne
    refine ⟨K, fun n hn => ?_⟩
    rw [hconst n hn, orb_of_hd hK]
  · obtain ⟨K, f, L, hK, _, _, hlen, hfrz⟩ := reach_bot_depth d ht h36
    refine ⟨K, fun n hn => ?_⟩
    obtain ⟨g, eg, _⟩ := hfrz n hn
    rw [eg, orb_of_hd hK]
    exact cut_apps_indep d L g f (by omega)

/-- **Depth-bounded firing is finitely bounded on ALL closed pure-`S` terms** (including
`fold t = 36`): for any `ω` factoring through `InfNF.cut d`, `Fire ω a t ↔ ∃ n ≤ K, ω (orb n t) = a`. -/
theorem fire_bounded_of_depth_obs {α : Type} (d : Nat) (g : InfNF.PT → α) {t : Term} (ht : PureS t) :
    ∃ K, ∀ a, Fire (fun v => g (InfNF.cut d v)) a t ↔
      ∃ n, n ≤ K ∧ g (InfNF.cut d (orb n t)) = a := by
  obtain ⟨K, hconst⟩ := cut_eventually_const d ht
  refine ⟨K, fun a => ?_⟩
  rw [fire_iff]
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.lt_or_ge K n with hgt | hle
    · refine ⟨K, Nat.le_refl K, ?_⟩
      rw [← hconst n (Nat.le_of_lt hgt)]
      exact hn
    · exact ⟨n, hle, hn⟩
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩

/-- Product index helpers for `orAut`. -/
def prodIdx {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have hA := a.isLt; have hB := b.isLt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hB _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hA)⟩

def fstIdx {m n : Nat} (hn : 0 < n) (x : Fin (m * n)) : Fin m :=
  ⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).2 x.isLt⟩

def sndIdx {m n : Nat} (hn : 0 < n) (x : Fin (m * n)) : Fin n :=
  ⟨x.val % n, Nat.mod_lt _ hn⟩

theorem fstIdx_prod {m n : Nat} (hn : 0 < n) (a : Fin m) (b : Fin n) :
    fstIdx hn (prodIdx a b) = a :=
  Fin.ext (by
    show (a.val * n + b.val) / n = a.val
    rw [Nat.mul_comm a.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero])

theorem sndIdx_prod {m n : Nat} (hn : 0 < n) (a : Fin m) (b : Fin n) :
    sndIdx hn (prodIdx a b) = b :=
  Fin.ext (by
    show (a.val * n + b.val) % n = b.val
    rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])

/-- Disjunction of two `TreeAut Bool` automata (product construction). -/
def orAut (A B : TreeAut Bool) (hBN : 0 < B.N) : TreeAut Bool where
  N := A.N * B.N
  qS := prodIdx A.qS B.qS
  qK := prodIdx A.qK B.qK
  qI := prodIdx A.qI B.qI
  app := fun x y => prodIdx (A.app (fstIdx hBN x) (fstIdx hBN y)) (B.app (sndIdx hBN x) (sndIdx hBN y))
  out := fun x => A.out (fstIdx hBN x) || B.out (sndIdx hBN x)

theorem orAut_eval (A B : TreeAut Bool) (hBN : 0 < B.N) (t : Term) :
    (orAut A B hBN).eval t = prodIdx (A.eval t) (B.eval t) := by
  induction t with
  | S => rfl
  | K => rfl
  | I => rfl
  | app f x ihf ihx =>
    show prodIdx (A.app (fstIdx hBN ((orAut A B hBN).eval f)) (fstIdx hBN ((orAut A B hBN).eval x)))
                 (B.app (sndIdx hBN ((orAut A B hBN).eval f)) (sndIdx hBN ((orAut A B hBN).eval x))) = _
    rw [ihf, ihx, fstIdx_prod hBN, fstIdx_prod hBN, sndIdx_prod hBN, sndIdx_prod hBN]
    rfl

theorem orAut_obs (A B : TreeAut Bool) (hBN : 0 < B.N) (t : Term) :
    (orAut A B hBN).obs t = (A.obs t || B.obs t) := by
  change (orAut A B hBN).out ((orAut A B hBN).eval t) = (A.obs t || B.obs t)
  rw [orAut_eval]
  simp [orAut, TreeAut.obs, fstIdx_prod hBN, sndIdx_prod hBN]

/-- `botDepthAut d : TreeAut Bool` (with `39 + d` states) recognizing
`PureS v ∧ ∃ f L, v = apps f L ∧ fold f = 36 ∧ d ≤ L.length`. -/
def botDepthAut (d : Nat) : TreeAut Bool where
  N := 39 + d
  qS := ⟨0, by omega⟩
  qK := ⟨38 + d, by omega⟩
  qI := ⟨38 + d, by omega⟩
  app := fun x y =>
    if x.val = 38 + d ∨ y.val = 38 + d then ⟨38 + d, by omega⟩
    else if x.val = 36 then
      if _ : 0 < d then ⟨38, by omega⟩ else ⟨36, by omega⟩
    else if 38 ≤ x.val then
      if _ : x.val + 1 < 38 + d then ⟨x.val + 1, by omega⟩ else ⟨37 + d, by omega⟩
    else
      let bx := x.val
      let by_ := if 38 ≤ y.val then 36 else y.val
      let r := β bx by_
      if hr : r < 38 then ⟨r, by omega⟩ else ⟨38 + d, by omega⟩
  out := fun x =>
    if d = 0 then decide (x.val = 36)
    else decide (x.val = 37 + d)

theorem botDepthAut_eval_app (d : Nat) (f x : Term) :
    ((botDepthAut d).eval (f ⬝ x)).val =
    let fx := ((botDepthAut d).eval f).val
    let xx := ((botDepthAut d).eval x).val
    if fx = 38 + d ∨ xx = 38 + d then 38 + d
    else if fx = 36 then if 0 < d then 38 else 36
    else if 38 ≤ fx then if fx + 1 < 38 + d then fx + 1 else 37 + d
    else
      let r := β fx (if 38 ≤ xx then 36 else xx)
      if r < 38 then r else 38 + d := by
  have h : ∀ (a b : Fin (39 + d)),
      ((botDepthAut d).app a b).val =
      if a.val = 38 + d ∨ b.val = 38 + d then 38 + d
      else if a.val = 36 then if 0 < d then 38 else 36
      else if 38 ≤ a.val then if a.val + 1 < 38 + d then a.val + 1 else 37 + d
      else
        let r := β a.val (if 38 ≤ b.val then 36 else b.val)
        if r < 38 then r else 38 + d := by
    intro a b
    dsimp only [botDepthAut]
    split
    · rfl
    · split
      · split <;> rfl
      · split
        · split <;> rfl
        · split <;> (split <;> rfl)
  exact h ((botDepthAut d).eval f) ((botDepthAut d).eval x)

theorem botDepthAut_eval_app_err_left {d : Nat} {f x : Term}
    (h : ((botDepthAut d).eval f).val = 38 + d) :
    ((botDepthAut d).eval (f ⬝ x)).val = 38 + d := by
  rw [botDepthAut_eval_app]; exact if_pos (.inl h)

theorem botDepthAut_eval_app_err_right {d : Nat} {f x : Term}
    (h : ((botDepthAut d).eval x).val = 38 + d) :
    ((botDepthAut d).eval (f ⬝ x)).val = 38 + d := by
  rw [botDepthAut_eval_app]; exact if_pos (.inr h)

theorem botDepthAut_eval_app_36_pos {d : Nat} {f x : Term}
    (hf : ((botDepthAut d).eval f).val = 36)
    (hx : ((botDepthAut d).eval x).val ≠ 38 + d) (hd : 0 < d) :
    ((botDepthAut d).eval (f ⬝ x)).val = 38 := by
  rw [botDepthAut_eval_app]
  have hne : ¬ (((botDepthAut d).eval f).val = 38 + d ∨ ((botDepthAut d).eval x).val = 38 + d) := by
    rintro (h1 | h2); omega; exact hx h2
  rw [if_neg hne, if_pos hf, if_pos hd]

theorem botDepthAut_eval_app_36_zero {d : Nat} {f x : Term}
    (hf : ((botDepthAut d).eval f).val = 36)
    (hx : ((botDepthAut d).eval x).val ≠ 38 + d) (hd : ¬ (0 < d)) :
    ((botDepthAut d).eval (f ⬝ x)).val = 36 := by
  rw [botDepthAut_eval_app]
  have hne : ¬ (((botDepthAut d).eval f).val = 38 + d ∨ ((botDepthAut d).eval x).val = 38 + d) := by
    rintro (h1 | h2); omega; exact hx h2
  rw [if_neg hne, if_pos hf, if_neg hd]

theorem botDepthAut_eval_app_ge38_inc {d : Nat} {f x : Term}
    (hf1 : 38 ≤ ((botDepthAut d).eval f).val)
    (hx : ((botDepthAut d).eval x).val ≠ 38 + d)
    (hcap : ((botDepthAut d).eval f).val + 1 < 38 + d) :
    ((botDepthAut d).eval (f ⬝ x)).val = ((botDepthAut d).eval f).val + 1 := by
  rw [botDepthAut_eval_app]
  have hne : ¬ (((botDepthAut d).eval f).val = 38 + d ∨ ((botDepthAut d).eval x).val = 38 + d) := by
    rintro (h1 | h2); omega; exact hx h2
  have hne36 : ((botDepthAut d).eval f).val ≠ 36 := by omega
  rw [if_neg hne, if_neg hne36, if_pos hf1, if_pos hcap]

theorem botDepthAut_eval_app_ge38_cap {d : Nat} {f x : Term}
    (hf1 : 38 ≤ ((botDepthAut d).eval f).val) (hf2 : ((botDepthAut d).eval f).val < 38 + d)
    (hx : ((botDepthAut d).eval x).val ≠ 38 + d)
    (hcap : ¬ (((botDepthAut d).eval f).val + 1 < 38 + d)) :
    ((botDepthAut d).eval (f ⬝ x)).val = 37 + d := by
  rw [botDepthAut_eval_app]
  have hne : ¬ (((botDepthAut d).eval f).val = 38 + d ∨ ((botDepthAut d).eval x).val = 38 + d) := by
    rintro (h1 | h2); omega; exact hx h2
  have hne36 : ((botDepthAut d).eval f).val ≠ 36 := by omega
  rw [if_neg hne, if_neg hne36, if_pos hf1, if_neg hcap]

theorem botDepthAut_eval_app_lt38 {d : Nat} {f x : Term}
    (hf : ((botDepthAut d).eval f).val < 38) (h36 : ((botDepthAut d).eval f).val ≠ 36)
    (hx : ((botDepthAut d).eval x).val ≠ 38 + d)
    (hr : β ((botDepthAut d).eval f).val
            (if 38 ≤ ((botDepthAut d).eval x).val then 36 else ((botDepthAut d).eval x).val) < 38) :
    ((botDepthAut d).eval (f ⬝ x)).val =
      β ((botDepthAut d).eval f).val
        (if 38 ≤ ((botDepthAut d).eval x).val then 36 else ((botDepthAut d).eval x).val) := by
  rw [botDepthAut_eval_app]
  have hne : ¬ (((botDepthAut d).eval f).val = 38 + d ∨ ((botDepthAut d).eval x).val = 38 + d) := by
    rintro (h1 | h2); omega; exact hx h2
  have hlt38 : ¬ (38 ≤ ((botDepthAut d).eval f).val) := by omega
  rw [if_neg hne, if_neg h36, if_neg hlt38]
  exact if_pos hr

theorem botDepthAut_spec (d : Nat) : ∀ t : Term,
    let s := ((botDepthAut d).eval t).val
    (s = 38 + d ∧ ¬ PureS t) ∨
    (s < 38 ∧ PureS t ∧ fold t = s) ∨
    (38 ≤ s ∧ s < 38 + d ∧ PureS t ∧ fold t = 36 ∧
      ∃ f L, t = apps f L ∧ fold f = 36 ∧ s - 37 ≤ L.length) := by
  intro t
  induction t with
  | S => exact .inr (.inl ⟨show 0 < 38 by decide, .S, rfl⟩)
  | K => exact .inl ⟨rfl, PureS.not_K⟩
  | I => exact .inl ⟨rfl, PureS.not_I⟩
  | app f x ihf ihx =>
    rcases ihx with ⟨ex, hnx⟩ | ⟨ex, hx, efx⟩ | ⟨ex1, ex2, hx, efx, _, _, _, _, _⟩
    · exact .inl ⟨botDepthAut_eval_app_err_right ex, fun h => hnx h.app_inv.2⟩
    · rcases ihf with ⟨ef, hnf⟩ | ⟨ef, hf, eff⟩ | ⟨ef1, ef2, hf, eff, g, L, eg, hg36, hlen⟩
      · exact .inl ⟨botDepthAut_eval_app_err_left ef, fun h => hnf h.app_inv.1⟩
      · by_cases h36 : ((botDepthAut d).eval f).val = 36
        · rw [h36] at eff
          have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
          by_cases hd : 0 < d
          · right; right
            have eval_eq := botDepthAut_eval_app_36_pos h36 hne2 hd
            exact ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, f, [x], rfl, eff, by simp only [List.length_singleton]; omega⟩
          · right; left
            have eval_eq := botDepthAut_eval_app_36_zero h36 hne2 hd
            exact ⟨by omega, .app hf hx, by rw [eval_eq]; exact Full.fold_frame hx eff⟩
        · right; left
          have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
          have hlt38x : ¬ (38 ≤ ((botDepthAut d).eval x).val) := by omega
          have hr : β ((botDepthAut d).eval f).val ((botDepthAut d).eval x).val < 38 := β_lt ef ex
          have hr' : β ((botDepthAut d).eval f).val
              (if 38 ≤ ((botDepthAut d).eval x).val then 36 else ((botDepthAut d).eval x).val) < 38 := by
            rw [if_neg hlt38x]; exact hr
          have eval_eq := botDepthAut_eval_app_lt38 ef h36 hne2 hr'
          rw [if_neg hlt38x] at eval_eq
          refine ⟨by rw [eval_eq]; exact hr, .app hf hx, ?_⟩
          rw [eval_eq, ← eff, ← efx]; rfl
      · right; right
        have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
        by_cases hcap : ((botDepthAut d).eval f).val + 1 < 38 + d
        · have eval_eq := botDepthAut_eval_app_ge38_inc ef1 hne2 hcap
          refine ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, g, L ++ [x], ?_, hg36, ?_⟩
          · rw [apps_snoc, eg]
          · simp only [List.length_append, List.length_singleton]; omega
        · have eval_eq := botDepthAut_eval_app_ge38_cap ef1 ef2 hne2 hcap
          refine ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, g, L ++ [x], ?_, hg36, ?_⟩
          · rw [apps_snoc, eg]
          · simp only [List.length_append, List.length_singleton]; omega
    · rcases ihf with ⟨ef, hnf⟩ | ⟨ef, hf, eff⟩ | ⟨ef1, ef2, hf, eff, g, L, eg, hg36, hlen⟩
      · exact .inl ⟨botDepthAut_eval_app_err_left ef, fun h => hnf h.app_inv.1⟩
      · by_cases h36 : ((botDepthAut d).eval f).val = 36
        · rw [h36] at eff
          have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
          by_cases hd : 0 < d
          · right; right
            have eval_eq := botDepthAut_eval_app_36_pos h36 hne2 hd
            exact ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, f, [x], rfl, eff, by simp only [List.length_singleton]; omega⟩
          · right; left
            have eval_eq := botDepthAut_eval_app_36_zero h36 hne2 hd
            exact ⟨by omega, .app hf hx, by rw [eval_eq]; exact Full.fold_frame hx eff⟩
        · right; left
          have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
          have hr : β ((botDepthAut d).eval f).val 36 < 38 := β_lt ef (by decide)
          have hr' : β ((botDepthAut d).eval f).val
              (if 38 ≤ ((botDepthAut d).eval x).val then 36 else ((botDepthAut d).eval x).val) < 38 := by
            rw [if_pos ex1]; exact hr
          have eval_eq := botDepthAut_eval_app_lt38 ef h36 hne2 hr'
          rw [if_pos ex1] at eval_eq
          refine ⟨by rw [eval_eq]; exact hr, .app hf hx, ?_⟩
          rw [eval_eq, ← eff, ← efx]; rfl
      · right; right
        have hne2 : ((botDepthAut d).eval x).val ≠ 38 + d := by omega
        by_cases hcap : ((botDepthAut d).eval f).val + 1 < 38 + d
        · have eval_eq := botDepthAut_eval_app_ge38_inc ef1 hne2 hcap
          refine ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, g, L ++ [x], ?_, hg36, ?_⟩
          · rw [apps_snoc, eg]
          · simp only [List.length_append, List.length_singleton]; omega
        · have eval_eq := botDepthAut_eval_app_ge38_cap ef1 ef2 hne2 hcap
          refine ⟨by omega, by omega, .app hf hx, Full.fold_frame hx eff, g, L ++ [x], ?_, hg36, ?_⟩
          · rw [apps_snoc, eg]
          · simp only [List.length_append, List.length_singleton]; omega

theorem botDepthAut_sound (d : Nat) (t : Term) (h : (botDepthAut d).obs t = true) :
    PureS t ∧ ∃ f L, t = apps f L ∧ fold f = 36 ∧ d ≤ L.length := by
  have h' : (if d = 0 then decide (((botDepthAut d).eval t).val = 36)
             else decide (((botDepthAut d).eval t).val = 37 + d)) = true := h
  rcases botDepthAut_spec d t with ⟨e, _⟩ | ⟨e1, hp, ef⟩ | ⟨e1, e2, hp, _, f, L, et, hf36, hlen⟩
  · cases d with
    | zero =>
      rw [if_pos rfl, decide_eq_true_eq] at h'; exfalso; omega
    | succ d' =>
      rw [if_neg (Nat.succ_ne_zero d'), decide_eq_true_eq] at h'; exfalso; omega
  · cases d with
    | zero =>
      rw [if_pos rfl, decide_eq_true_eq] at h'
      rw [h'] at ef
      exact ⟨hp, t, [], rfl, ef, Nat.le_refl 0⟩
    | succ d' =>
      rw [if_neg (Nat.succ_ne_zero d'), decide_eq_true_eq] at h'; exfalso; omega
  · cases d with
    | zero => exfalso; omega
    | succ d' =>
      rw [if_neg (Nat.succ_ne_zero d'), decide_eq_true_eq] at h'
      exact ⟨hp, f, L, et, hf36, by omega⟩

theorem botDepthAut_complete (d : Nat) : ∀ (L : List Term) {f : Term},
    PureS (apps f L) → fold f = 36 → d ≤ L.length → (botDepthAut d).obs (apps f L) = true := by
  have key : ∀ (n : Nat) (L : List Term) {f : Term}, L.length ≤ n →
      PureS (apps f L) → fold f = 36 →
      (d = 0 ∧ ((botDepthAut d).eval (apps f L)).val = 36) ∨
      (0 < d ∧ 36 ≤ ((botDepthAut d).eval (apps f L)).val ∧
        ((botDepthAut d).eval (apps f L)).val < 38 + d ∧
        (L.length = 0 → ((botDepthAut d).eval (apps f L)).val = 36 ∨ 38 ≤ ((botDepthAut d).eval (apps f L)).val) ∧
        (0 < L.length → Nat.min (37 + L.length) (37 + d) ≤ ((botDepthAut d).eval (apps f L)).val)) := by
    intro n
    induction n with
    | zero =>
      intro L f hlen hf hf36
      cases L with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [apps] at hf ⊢
        rcases botDepthAut_spec d f with ⟨_, hnf⟩ | ⟨_, _, ef⟩ | ⟨e1, e2, _, _, _, _, _, _, _⟩
        · exact absurd hf hnf
        · by_cases hd : d = 0
          · exact .inl ⟨hd, by omega⟩
          · exact .inr ⟨by omega, by omega, by omega, fun _ => .inl (by omega), fun h => by simp at h⟩
        · by_cases hd : d = 0
          · omega
          · exact .inr ⟨by omega, by omega, by omega, fun _ => .inr e1, fun h => by simp at h⟩
    | succ n ih =>
      intro L f hlen hp hf36
      rcases snoc_cases L with rfl | ⟨L₀, x, rfl⟩
      · simp only [apps] at hp ⊢
        rcases botDepthAut_spec d f with ⟨_, hnf⟩ | ⟨_, _, ef⟩ | ⟨e1, e2, _, _, _, _, _, _, _⟩
        · exact absurd hp hnf
        · by_cases hd : d = 0
          · exact .inl ⟨hd, by omega⟩
          · exact .inr ⟨by omega, by omega, by omega, fun _ => .inl (by omega), fun h => by simp at h⟩
        · by_cases hd : d = 0
          · omega
          · exact .inr ⟨by omega, by omega, by omega, fun _ => .inr e1, fun h => by simp at h⟩
      · rw [apps_snoc] at hp ⊢
        have hpL₀ := hp.app_inv.1
        have hpx := hp.app_inv.2
        have hlen₀ : L₀.length ≤ n := by simp at hlen; omega
        have hx_ne : ((botDepthAut d).eval x).val ≠ 38 + d := by
          rcases botDepthAut_spec d x with ⟨_, hnx⟩ | ⟨ex, _, _⟩ | ⟨_, ex2, _, _, _, _, _, _, _⟩
          · exact absurd hpx hnx
          · omega
          · omega
        rcases ih L₀ hlen₀ hpL₀ hf36 with ⟨hd0, e36⟩ | ⟨hd, hge, hlt, h0, hpos⟩
        · exact .inl ⟨hd0, botDepthAut_eval_app_36_zero e36 hx_ne (by omega)⟩
        · right
          by_cases h36 : ((botDepthAut d).eval (apps f L₀)).val = 36
          · have eval_eq := botDepthAut_eval_app_36_pos h36 hx_ne hd
            have hL0 : L₀.length = 0 := by
              by_cases hlen' : L₀.length = 0
              · exact hlen'
              · have := hpos (by omega)
                simp only [Nat.min_def] at this
                split at this <;> omega
            refine ⟨hd, by omega, by omega, fun h => by simp at h, fun _ => ?_⟩
            simp only [List.length_append, List.length_singleton, hL0, Nat.min_def]
            split <;> omega
          · have hge38 : 38 ≤ ((botDepthAut d).eval (apps f L₀)).val := by
              rcases Nat.eq_zero_or_pos L₀.length with hlen' | hlen'
              · exact (h0 hlen').resolve_left h36
              · have := hpos hlen'
                simp only [Nat.min_def] at this
                split at this <;> omega
            by_cases hcap : ((botDepthAut d).eval (apps f L₀)).val + 1 < 38 + d
            · have eval_eq := botDepthAut_eval_app_ge38_inc hge38 hx_ne hcap
              refine ⟨hd, by omega, by omega, fun h => by simp at h, fun _ => ?_⟩
              rcases Nat.eq_zero_or_pos L₀.length with hlen' | hlen'
              · simp only [List.length_append, List.length_singleton, hlen', Nat.min_def]
                split <;> omega
              · have := hpos hlen'
                simp only [List.length_append, List.length_singleton, Nat.min_def] at this ⊢
                split at this <;> split <;> omega
            · have eval_eq := botDepthAut_eval_app_ge38_cap hge38 hlt hx_ne hcap
              refine ⟨hd, by omega, by omega, fun h => by simp at h, fun _ => ?_⟩
              simp only [List.length_append, List.length_singleton, Nat.min_def]
              split <;> omega
  intro L f hp hf36 hlen
  rcases key L.length L (Nat.le_refl _) hp hf36 with ⟨hd0, e36⟩ | ⟨hd, _, hlt, _, hpos⟩
  · show (if d = 0 then decide (((botDepthAut d).eval (apps f L)).val = 36)
          else decide (((botDepthAut d).eval (apps f L)).val = 37 + d)) = true
    rw [if_pos hd0, decide_eq_true_eq]; exact e36
  · have h1 := hpos (by omega)
    have hmin : Nat.min (37 + L.length) (37 + d) = 37 + d := Nat.min_eq_right (by omega)
    rw [hmin] at h1
    have hval : ((botDepthAut d).eval (apps f L)).val = 37 + d := by omega
    have hdne : d ≠ 0 := by omega
    show (if d = 0 then decide (((botDepthAut d).eval (apps f L)).val = 36)
          else decide (((botDepthAut d).eval (apps f L)).val = 37 + d)) = true
    rw [if_neg hdne, decide_eq_true_eq]; exact hval

/-- Stopping automaton for depth-`d` observers: accepts `PureS` terms that are either HNFs or
have a `fold = 36` head under at least `d` frozen arguments. -/
def stopAut (d : Nat) : TreeAut Bool := orAut pureHnfAut (botDepthAut d) (by show 0 < 39 + d; omega)

/-- **No depth-bounded observer can witness pure-`S` universality**:
no `Univwild.Package` whose observer factors through `InfNF.cut d` (for any fixed depth `d : Nat`)
can satisfy `p.Witnesses`. -/
theorem no_package_of_depth_obs {α : Type} [DecidableEq α] (d : Nat) (g : InfNF.PT → α) :
    ¬ ∃ p : Package α, (∀ v, p.ω v = g (InfNF.cut d v)) ∧ p.Witnesses := by
  rintro ⟨p, hω, hw⟩
  have hsound : SoundCert p.ω p.a (Cert p.aut p.a (stopAut d)) := by
    refine ⟨cert_semidec p.aut p.a (stopAut d), ?_⟩
    rintro t ⟨K, hBK, hAK⟩ hf
    rw [fire_iff] at hf
    obtain ⟨n, hn⟩ := hf
    rcases Nat.lt_or_ge K n with hgt | hle
    · have eorb : orb n t = orb (n - K) (orb K t) := by
        rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [stopAut, orAut_obs, Bool.or_eq_true] at hBK
      rcases hBK with hhnf | hbot
      · obtain ⟨_, hH⟩ := (pureHnfAut_iff _).mp hhnf
        rw [eorb, orb_const_of_hnf hH] at hn
        exact hAK K (Nat.le_refl K) hn
      · obtain ⟨hpK, f, L, eK, hf36, hlen⟩ := botDepthAut_sound d _ hbot
        rw [eK] at hpK
        obtain ⟨g', eg', _, _, _⟩ :=
          steps_bot_apps L.length L (Nat.le_refl _) hpK hf36 (orb_to_steps hpK (n - K))
        have hcut : InfNF.cut d (orb n t) = InfNF.cut d (orb K t) := by
          rw [eorb, eK, eg']
          exact cut_apps_indep d L g' f hlen
        have hobs : p.ω (orb n t) = p.ω (orb K t) := by
          rw [hω, hω, hcut]
        rw [hobs] at hn
        exact hAK K (Nat.le_refl K) hn
    · exact hAK n hle hn
  have hcomp : ∀ t, PureS t → Eternal p.ω p.a t → Cert p.aut p.a (stopAut d) t := by
    intro t ht het
    rcases Nat.decEq (fold t) 36 with hne | h36
    · obtain ⟨K, H, hK, hH, _, _⟩ := fire_bounded_of_hnf p.ω ht hne
      refine ⟨K, ?_, fun n _ hfire => het ((fire_iff p.ω p.a t).mpr ⟨n, hfire⟩)⟩
      rw [stopAut, orAut_obs, Bool.or_eq_true]
      exact .inl ((pureHnfAut_iff _).mpr ⟨orb_pure ht K, (orb_of_hd hK).symm ▸ hH⟩)
    · obtain ⟨K, f, L, hK, _, hf36, hlen, _⟩ := reach_bot_depth d ht h36
      refine ⟨K, ?_, fun n _ hfire => het ((fire_iff p.ω p.a t).mpr ⟨n, hfire⟩)⟩
      rw [stopAut, orAut_obs, Bool.or_eq_true]
      right
      have eK := orb_of_hd hK
      have hpK := orb_pure ht K
      rw [eK] at hpK ⊢
      exact botDepthAut_complete d L hpK hf36 (by omega)
  exact not_universal_of_certifiable p.ω p.a hsound hcomp ⟨p, rfl, rfl, hw⟩

end FireDecidable
