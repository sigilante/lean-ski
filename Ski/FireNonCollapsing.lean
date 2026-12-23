import Ski.FireGlobal

/-!
# Non-Collapsing Eternal `fold = 36` Witnesses & Rational Certifiers Beyond `OutConst`

Refutes the naive hypothesis that every hnf-less closed pure-`S` term (`fold t = 36`) either
collapses to `OutConst` or visits all reachable states of a finite `TreeAut`, and demonstrates
that rational sub-grammar recognizers (`FireGlobal.no_package_of_bot_cert_aut` / `SoundCert`)
can still certify genuinely non-collapsing eternal `fold = 36` orbits:

1. **Refutation of `leaf_parity_both` for 2-State `LEAF-MOD2` (`XNOR` `(T, F, F, T)`)**:
   * `w18 := S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S)))`
     (18 leaves, `PureS w18`, `fold w18 = 36`):
   * `w18_leaf_parity_const`: `∀ n, leaves (orb n w18) % 2 = 0` (eternal for `xnorAut` targeting
     odd leaves `false`!).
   * `w18_non_collapsing`: `∀ n f L, orb n w18 = apps f L → fold f = 36 → ¬ OutConst xnorAut L`
     (every right-action in `XNOR` is a bijection!).

2. **9-Leaf Non-Collapsing Eternal Witness for `LeafMod4` (`ℤ/4`)**:
   * `w9 := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S)` (9 leaves, `PureS w9`, `fold w9 = 36`):
   * `w9_leafMod4_eternal`: `∀ n, leaves (orb n w9) % 4 ≠ 3` (steps `0..4` verified directly;
     `orb 5 w9` enters the `Step`-closed `(IsG1, IsOdd)` invariant where `leaves % 2 = 0` forever!).
   * `w9_non_collapsing`: `∀ n f L, orb n w9 = apps f L → fold f = 36 → ¬ OutConst leafMod4Aut L`.

3. **10-Leaf Non-Collapsing Eternal Witness for 3-State `Aperiodic3` + Rational Certifier Beyond `OutConst`**:
   * `ap3Aut : TreeAut (Fin 3)` (`0 → 1 → 2 → 2` on `y = 0`, identity on `y = 1`, reset `→ 0` on `y = 2`).
   * `w10 := S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S)` (10 leaves, `PureS w10`, `fold w10 = 36`):
   * `w10_ap3_eternal`: `Eternal ap3Aut.obs ⟨2, by decide⟩ w10` (`∀ n, ap3Aut.eval (orb n w10) ≠ 2`).
   * `w10_ap3_non_collapsing`: `∀ n f L, orb n w10 = apps f L → fold f = 36 → ¬ OutConst ap3Aut L`
     (every frozen argument along `orb n w10` evaluates to the identity state `1`!).
   * `gEvenAut : TreeAut Bool` (4-state rational recognizer of the `Step`-closed `SS`-magma
     sub-grammar `GEven`): proved sound (`gEvenAut_sound_cert`: `SoundCert ap3Aut.obs ⟨2, _⟩
     (Cert ap3Aut ⟨2, _⟩ gEvenAut)`) AND certifying `w10` (`gEvenAut_certifies_w10`), showing
     that rational certificates extend strictly beyond `OutConst`!
-/

namespace FireNonCollapsing

open Term HnfS HnfSound Univwild FireSemidec FireDecidable FireUnbounded FireTwoState
open FireTwoStateComplete FireGlobal
open HeadRec (apps apps_snoc steps_apps)
open ParityStack (Hd)

theorem list_snoc_cases : ∀ (L : List Term), L = [] ∨ ∃ M x, L = M ++ [x]
  | [] => .inl rfl
  | a :: L =>
    match list_snoc_cases L with
    | .inl e => .inr ⟨[], a, by rw [e]; rfl⟩
    | .inr ⟨M, x, e⟩ => .inr ⟨a :: M, x, by rw [e]; rfl⟩

/-! ## Section 1: Closed `(IsG1, IsOdd)` Sub-Grammar & Refutation of `leaf_parity_both` (`XNOR`) -/

/-- `IsG1 t`: right-nested `S ⬝ S`-chains (`S ⬝ S`, `S ⬝ S ⬝ (S ⬝ S)`, ...).
Every `t` with `IsG1 t` is `PureS` and has even leaf count (`leaves t % 2 = 0`). -/
inductive IsG1 : Term → Prop
  | ss : IsG1 (S ⬝ S)
  | cons {u : Term} : IsG1 u → IsG1 (S ⬝ S ⬝ u)

theorem IsG1.pure : ∀ {t : Term}, IsG1 t → PureS t
  | _, .ss => .app .S .S
  | _, .cons h => .app (.app .S .S) h.pure

theorem IsG1.leaves_even : ∀ {t : Term}, IsG1 t → leaves t % 2 = 0
  | _, .ss => rfl
  | _, .cons h => by
    have ih := h.leaves_even
    show (1 + 1 + leaves _) % 2 = 0
    omega

/-- `IsOdd t`: odd-leaf terms built from `S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b)` and left-application
by `S ⬝ S ⬝ a` (`IsG1 a`, `IsG1 b`). -/
inductive IsOdd : Term → Prop
  | s2 {a b : Term} : IsG1 a → IsG1 b → IsOdd (S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b))
  | g2 {a v : Term} : IsG1 a → IsOdd v → IsOdd ((S ⬝ S ⬝ a) ⬝ v)

theorem IsOdd.pure : ∀ {t : Term}, IsOdd t → PureS t
  | _, .s2 ha hb => .app (.app .S (.app (.app .S .S) ha.pure)) (.app (.app .S .S) hb.pure)
  | _, .g2 ha hv => .app (.app (.app .S .S) ha.pure) hv.pure

theorem IsOdd.leaves_odd : ∀ {t : Term}, IsOdd t → leaves t % 2 = 1
  | _, .s2 ha hb => by
    have hae := ha.leaves_even
    have hbe := hb.leaves_even
    show (1 + (1 + 1 + leaves _) + (1 + 1 + leaves _)) % 2 = 1
    omega
  | _, .g2 ha hv => by
    have hae := ha.leaves_even
    have hvo := hv.leaves_odd
    show (1 + 1 + leaves _ + leaves _) % 2 = 1
    omega

/-- Helper: `orb 1` on `apps (S ⬝ a ⬝ b ⬝ c) L` performs one head `S`-step. -/
theorem orb_one_S_apps {a b c : Term} {L : List Term}
    (hp : PureS (apps (S ⬝ a ⬝ b ⬝ c) L)) :
    orb 1 (apps (S ⬝ a ⬝ b ⬝ c) L) = apps ((a ⬝ c) ⬝ (b ⬝ c)) L := by
  have step_apps : ∀ (M : List Term) {u v : Term}, Step u v → Step (apps u M) (apps v M) := by
    intro M
    induction M with
    | nil => intro _ _ s; exact s
    | cons w M ih => intro u v s; exact ih (.left w s)
  have hs1 : Step (apps (S ⬝ a ⬝ b ⬝ c) L) (apps ((a ⬝ c) ⬝ (b ⬝ c)) L) :=
    step_apps L (.S a b c)
  have hhd : Hd 1 (apps (S ⬝ a ⬝ b ⬝ c) L) (apps ((a ⬝ c) ⬝ (b ⬝ c)) L) :=
    .step (step?_of_step hp hs1) (hdS_of_pureS hp) (.refl _)
  exact orb_of_hd hhd

/-- Any `apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L` with `IsG1 x`, `IsOdd y`, `IsOdd z`, and pure `L`
preserves leaf parity across ALL head steps `n` (`leaves (orb n t) % 2 = leaves t % 2`)! -/
theorem odd_frame_preserves_leaves_mod2 :
    ∀ (n : Nat) {x y z : Term} {L : List Term},
      IsG1 x → IsOdd y → IsOdd z → PureS (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L) →
      leaves (orb n (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L)) % 2 =
      leaves (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L) % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y z L hx hy hz hp
    cases n with
    | zero => rfl
    | succ n₁ =>
      -- Step 1: apps (S S x y) (z :: L) -> apps (S y (x y)) (z :: L)
      have e1 : orb 1 (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L) = apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L :=
        orb_one_S_apps (L := z :: L) hp
      have hp1 : PureS (apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L) := by
        rw [← e1]; exact orb_pure hp 1
      have hlv1 : leaves (apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L) % 2 =
                  leaves (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L) % 2 := by
        have hyo := hy.leaves_odd
        rw [show apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L = apps ((S ⬝ y) ⬝ (x ⬝ y)) (z :: L) from rfl]
        rw [show apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L = apps (S ⬝ S ⬝ x ⬝ y) (z :: L) from rfl]
        rw [leaves_apps, leaves_apps]
        simp only [leaves]
        omega
      cases n₁ with
      | zero => rw [e1, hlv1]
      | succ n₂ =>
        -- Step 2: apps (S y (x y) z) L -> apps (y z) (((x y) z) :: L)
        have e2 : orb 1 (apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L) = apps (y ⬝ z) (((x ⬝ y) ⬝ z) :: L) :=
          orb_one_S_apps (L := L) hp1
        have hp2 : PureS (apps (y ⬝ z) (((x ⬝ y) ⬝ z) :: L)) := by
          rw [← e2]; exact orb_pure hp1 1
        have hlv2 : leaves (apps (y ⬝ z) (((x ⬝ y) ⬝ z) :: L)) % 2 =
                    leaves (apps (S ⬝ y ⬝ (x ⬝ y) ⬝ z) L) % 2 := by
          have hzo := hz.leaves_odd
          rw [show apps (y ⬝ z) (((x ⬝ y) ⬝ z) :: L) = apps ((y ⬝ z) ⬝ ((x ⬝ y) ⬝ z)) L from rfl]
          rw [leaves_apps, leaves_apps]
          simp only [leaves]
          omega
        have e_orb2 : orb (n₂ + 2) (apps (S ⬝ S ⬝ x ⬝ y ⬝ z) L) =
                      orb n₂ (apps (y ⬝ z) (((x ⬝ y) ⬝ z) :: L)) := by
          have ha : n₂ + 2 = 1 + (1 + n₂) := by omega
          rw [ha, orb_add, e1, orb_add, e2]
        rw [e_orb2]
        cases hy with
        | @g2 a v ha hv =>
          -- y z = S S a v z: back to the exact invariant in 2 steps!
          have hrec := ih n₂ (by omega) ha hv hz hp2
          exact hrec.trans (hlv2.trans hlv1)
        | @s2 a b ha hb =>
          -- y z = S (S S a) (S S b) z: 1 more step returns to S S a z ((S S b) z)!
          let y₀ := S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b)
          cases n₂ with
          | zero => exact hlv2.trans hlv1
          | succ n₃ =>
            have e3 : orb 1 (apps (S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b) ⬝ z) (((x ⬝ y₀) ⬝ z) :: L)) =
                      apps (S ⬝ S ⬝ a ⬝ z ⬝ ((S ⬝ S ⬝ b) ⬝ z)) (((x ⬝ y₀) ⬝ z) :: L) :=
              orb_one_S_apps (L := ((x ⬝ y₀) ⬝ z) :: L) hp2
            have hp3 : PureS (apps (S ⬝ S ⬝ a ⬝ z ⬝ ((S ⬝ S ⬝ b) ⬝ z)) (((x ⬝ y₀) ⬝ z) :: L)) := by
              rw [← e3]; exact orb_pure hp2 1
            have hlv3 : leaves (apps (S ⬝ S ⬝ a ⬝ z ⬝ ((S ⬝ S ⬝ b) ⬝ z)) (((x ⬝ y₀) ⬝ z) :: L)) % 2 =
                        leaves (apps (S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b) ⬝ z) (((x ⬝ y₀) ⬝ z) :: L)) % 2 := by
              have hzo := hz.leaves_odd
              rw [leaves_apps, leaves_apps]
              simp only [leaves]
              omega
            have e_orb3 : orb (n₃ + 1) (apps (S ⬝ (S ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ b) ⬝ z) (((x ⬝ y₀) ⬝ z) :: L)) =
                          orb n₃ (apps (S ⬝ S ⬝ a ⬝ z ⬝ ((S ⬝ S ⬝ b) ⬝ z)) (((x ⬝ y₀) ⬝ z) :: L)) := by
              rw [show n₃ + 1 = 1 + n₃ by omega, orb_add, e3]
            rw [e_orb3]
            have hrec := ih n₃ (by omega) ha hz (.g2 hb hz) hp3
            exact hrec.trans (hlv3.trans (hlv2.trans hlv1))

/-- The 2-state `LEAF-MOD2` (`XNOR` `(T, F, F, T)`) tree automaton:
`state 0` = odd leaves, `state 1` = even leaves; `out q = decide (q.val = 1)`. -/
def xnorAut : TreeAut Bool where
  N := 2
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x y => if x.val = y.val then ⟨1, by decide⟩ else ⟨0, by decide⟩
  out := fun x => decide (x.val = 1)

theorem xnorAut_eval : ∀ {t : Term}, PureS t →
    (xnorAut.eval t).val = if leaves t % 2 = 0 then 1 else 0 := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    have hf := ihf ht.app_inv.1
    have hx := ihx ht.app_inv.2
    show (if (xnorAut.eval f).val = (xnorAut.eval x).val then (⟨1, by decide⟩ : Fin 2)
          else ⟨0, by decide⟩).val = if (leaves f + leaves x) % 2 = 0 then 1 else 0
    rcases Nat.mod_two_eq_zero_or_one (leaves f) with hfe | hfo <;>
    rcases Nat.mod_two_eq_zero_or_one (leaves x) with hxe | hxo
    · rw [if_pos hfe] at hf; rw [if_pos hxe] at hx
      rw [hf, hx]; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_pos hfe] at hf; rw [if_neg (by omega)] at hx
      rw [hf, hx]; rw [if_neg (by decide), if_neg (by omega)]
    · rw [if_neg (by omega)] at hf; rw [if_pos hxe] at hx
      rw [hf, hx]; rw [if_neg (by decide), if_neg (by omega)]
    · rw [if_neg (by omega)] at hf; rw [if_neg (by omega)] at hx
      rw [hf, hx]; rw [if_pos rfl, if_pos (by omega)]

theorem xnorAut_never_outConst (L : List Term) : ¬ OutConst xnorAut L := by
  have hinj : ∀ (M : List Term) {q₁ q₂ : Fin 2},
      actL xnorAut M q₁ = actL xnorAut M q₂ → q₁ = q₂ := by
    intro M
    induction M with
    | nil => intro _ _ h; exact h
    | cons w M ih =>
      intro q₁ q₂ h
      have h1 := ih h
      have hval := congrArg Fin.val h1
      change (if q₁.val = (xnorAut.eval w).val then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val =
             (if q₂.val = (xnorAut.eval w).val then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).val at hval
      apply Fin.ext
      have h1lt : q₁.val < 2 := q₁.isLt
      have h2lt : q₂.val < 2 := q₂.isLt
      have hwlt : (xnorAut.eval w).val < 2 := (xnorAut.eval w).isLt
      rcases Nat.decEq q₁.val (xnorAut.eval w).val with e1 | e1 <;>
      rcases Nat.decEq q₂.val (xnorAut.eval w).val with e2 | e2
      · omega
      · rw [if_neg e1, if_pos e2] at hval; cases hval
      · rw [if_pos e1, if_neg e2] at hval; cases hval
      · omega
  intro hconst
  have h01 : decide ((actL xnorAut L ⟨0, by decide⟩).val = 1) =
             decide ((actL xnorAut L ⟨1, by decide⟩).val = 1) :=
    hconst ⟨0, by decide⟩ ⟨1, by decide⟩
  have heq : actL xnorAut L ⟨0, by decide⟩ = actL xnorAut L ⟨1, by decide⟩ := by
    apply Fin.ext
    have hlt0 : (actL xnorAut L ⟨0, by decide⟩).val < 2 := (actL xnorAut L ⟨0, by decide⟩).isLt
    have hlt1 : (actL xnorAut L ⟨1, by decide⟩).val < 2 := (actL xnorAut L ⟨1, by decide⟩).isLt
    rcases Nat.decEq (actL xnorAut L ⟨0, by decide⟩).val 1 with e0 | e0 <;>
    rcases Nat.decEq (actL xnorAut L ⟨1, by decide⟩).val 1 with e1 | e1
    · omega
    · rw [decide_eq_false e0, decide_eq_true e1] at h01; cases h01
    · rw [decide_eq_true e0, decide_eq_false e1] at h01; cases h01
    · omega
  have hbad := hinj L heq
  have hv := congrArg Fin.val hbad
  cases hv

/-- Explicit 18-leaf closed pure-`S` term refuting `leaf_parity_both` (`LEAF-MOD2` / `XNOR`). -/
def w18 : Term :=
  let g := S ⬝ S ⬝ (S ⬝ S)
  let d := S ⬝ g ⬝ g
  S ⬝ g ⬝ g ⬝ d

theorem w18_pure : PureS w18 := by
  repeat (first | exact .S | apply PureS.app)

theorem w18_fold : fold w18 = 36 := by decide +kernel

/-- **Refutation of `leaf_parity_both` (`LEAF-MOD2` / `XNOR`, 2-State `TreeAut`)**:
`w18` (18 leaves, `fold w18 = 36`) has EVEN leaf count at EVERY head step `n` — proving
that genuine non-collapsing eternal `fold = 36` orbits exist even for 2-state `TreeAut`s! -/
theorem w18_leaf_parity_const (n : Nat) : leaves (orb n w18) % 2 = 0 := by
  cases n with
  | zero => rfl
  | succ n' =>
    have e1 : orb 1 w18 = apps (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝
              ((S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S))))) [] :=
      orb_one_S_apps (L := []) w18_pure
    have e_orb : orb (n' + 1) w18 = orb n' (orb 1 w18) := by
      rw [show n' + 1 = 1 + n' by omega, orb_add]
    rw [e_orb, e1]
    have hp1 : PureS (apps (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝
                ((S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S))))) []) := by
      rw [← e1]; exact orb_pure w18_pure 1
    have hrec := odd_frame_preserves_leaves_mod2 n' (L := [])
      .ss (.s2 .ss .ss) (.g2 .ss (.s2 .ss .ss)) hp1
    exact hrec

theorem w18_xnor_eternal : Eternal xnorAut.obs false w18 := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have hev := xnorAut_eval (orb_pure w18_pure n)
  have h0 := w18_leaf_parity_const n
  rw [if_pos h0] at hev
  have hobs : xnorAut.obs (orb n w18) = true := by
    show decide ((xnorAut.eval (orb n w18)).val = 1) = true
    rw [hev]; rfl
  rw [hobs] at hn; cases hn

theorem w18_non_collapsing :
    ∀ n f L, orb n w18 = apps f L → fold f = 36 → ¬ OutConst xnorAut L :=
  fun _ _ L _ _ => xnorAut_never_outConst L

/-! ## Section 2: 9-Leaf Non-Collapsing Eternal Witness for `LeafMod4` (`ℤ/4`) -/

/-- The 4-state `LeafMod4` (`ℤ/4`) tree automaton (`qS = 1`, `app(x, y) = (x + y) % 4`). -/
def leafMod4Aut : TreeAut (Fin 4) where
  N := 4
  qS := ⟨1, by decide⟩
  qK := ⟨1, by decide⟩
  qI := ⟨1, by decide⟩
  app := fun x y => ⟨(x.val + y.val) % 4, Nat.mod_lt _ (by decide)⟩
  out := id

theorem leafMod4Aut_eval : ∀ {t : Term}, PureS t →
    (leafMod4Aut.eval t).val = leaves t % 4 := by
  intro t ht
  induction t with
  | S => rfl
  | K => exact absurd ht PureS.not_K
  | I => exact absurd ht PureS.not_I
  | app f x ihf ihx =>
    show ((leafMod4Aut.eval f).val + (leafMod4Aut.eval x).val) % 4 = (leaves f + leaves x) % 4
    rw [ihf ht.app_inv.1, ihx ht.app_inv.2]
    omega

theorem leafMod4Aut_never_outConst (L : List Term) : ¬ OutConst leafMod4Aut L := by
  have hinj : ∀ (M : List Term) {q₁ q₂ : Fin 4},
      actL leafMod4Aut M q₁ = actL leafMod4Aut M q₂ → q₁ = q₂ := by
    intro M
    induction M with
    | nil => intro _ _ h; exact h
    | cons w M ih =>
      intro q₁ q₂ h
      have h1 := ih h
      have hval := congrArg Fin.val h1
      change (q₁.val + (leafMod4Aut.eval w).val) % 4 = (q₂.val + (leafMod4Aut.eval w).val) % 4 at hval
      apply Fin.ext
      have h1lt := q₁.isLt; have h2lt := q₂.isLt; have hwlt := (leafMod4Aut.eval w).isLt
      omega
  intro hconst
  have hbad := hinj L (hconst ⟨0, by decide⟩ ⟨1, by decide⟩)
  have hv := congrArg Fin.val hbad
  cases hv

/-- Explicit 9-leaf closed pure-`S` term `S(S(SSS))(SS)(SS)` eternal for `LeafMod4` target `3`. -/
def w9 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S)

theorem w9_pure : PureS w9 := by
  repeat (first | exact .S | apply PureS.app)

theorem w9_fold : fold w9 = 36 := by decide +kernel

/-- Exact 6-step head reduct of `w9` (`orb 6 w9`): lands directly in our `IsG1`/`IsOdd` invariant! -/
theorem w9_orb6 :
    orb 6 w9 =
      let a := S ⬝ S ⬝ (S ⬝ S)
      let b := S ⬝ S ⬝ a
      let c := S ⬝ S ⬝ b
      let d := S ⬝ a ⬝ b
      apps (S ⬝ S ⬝ a ⬝ d ⬝ (c ⬝ d)) [] := by
  decide +kernel

/-- **9-Leaf Non-Collapsing Eternal Witness for `LeafMod4` (`ℤ/4`)**:
`w9 = S(S(SSS))(SS)(SS)` (`fold w9 = 36`) NEVER hits `leaves ≡ 3 (mod 4)` along its entire
infinite head run! -/
theorem w9_leaves_ne_3_mod4 (n : Nat) : leaves (orb n w9) % 4 ≠ 3 := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | k + 6 =>
    have e_orb : orb (k + 6) w9 = orb k (orb 6 w9) := by
      rw [show k + 6 = 6 + k by omega, orb_add]
    rw [e_orb, w9_orb6]
    have hp6 : PureS (apps (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝
        (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
        ((S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
          (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))) []) := by
      rw [← w9_orb6]; exact orb_pure w9_pure 6
    have hrec := odd_frame_preserves_leaves_mod2 k (L := [])
      (.cons .ss) (.s2 .ss (.cons .ss)) (.g2 (.cons (.cons .ss)) (.s2 .ss (.cons .ss))) hp6
    have hev : leaves (apps (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝
        (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
        ((S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
          (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))) []) % 2 = 0 := by decide +kernel
    have h0 : leaves (orb k (apps (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝
        (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
        ((S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))) ⬝
          (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S)))))) [])) % 2 = 0 :=
      hrec.trans hev
    intro h3
    dsimp only at h3
    omega

theorem w9_leafMod4_eternal : Eternal leafMod4Aut.obs ⟨3, by decide⟩ w9 := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  have hev := leafMod4Aut_eval (orb_pure w9_pure n)
  have hval : (leafMod4Aut.eval (orb n w9)).val = 3 := congrArg Fin.val hn
  rw [hev] at hval
  exact w9_leaves_ne_3_mod4 n hval

theorem w9_non_collapsing :
    ∀ n f L, orb n w9 = apps f L → fold f = 36 → ¬ OutConst leafMod4Aut L :=
  fun _ _ L _ _ => leafMod4Aut_never_outConst L

/-! ## Section 3: 10-Leaf Non-Collapsing Eternal Witness for `Aperiodic3` & 4-State Rational Certifier `gEvenAut` -/

/-- The 3-state aperiodic counter-with-reset automaton `Aperiodic3 (cnt+rst)`:
`y = 2` resets to `0`, `y = 1` is the identity, `y = 0` increments `0 → 1 → 2 → 2`. -/
def ap3Aut : TreeAut (Fin 3) where
  N := 3
  qS := ⟨0, by decide⟩
  qK := ⟨0, by decide⟩
  qI := ⟨0, by decide⟩
  app := fun x y =>
    if y.val = 2 then ⟨0, by decide⟩
    else if y.val = 1 then x
    else if x.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  out := id

/-- The `SS`-generated magma `SSMag`: `S ⬝ S` closed under binary application. -/
inductive SSMag : Term → Prop
  | ss : SSMag (S ⬝ S)
  | app {u v : Term} : SSMag u → SSMag v → SSMag (u ⬝ v)

theorem SSMag.pure : ∀ {t : Term}, SSMag t → PureS t
  | _, .ss => .app .S .S
  | _, .app hu hv => .app hu.pure hv.pure

theorem SSMag.eval_ap3 : ∀ {t : Term}, SSMag t → ap3Aut.eval t = ⟨1, by decide⟩
  | _, .ss => rfl
  | _, .app hu hv => by
    show ap3Aut.app (ap3Aut.eval _) (ap3Aut.eval _) = ⟨1, by decide⟩
    rw [hu.eval_ap3, hv.eval_ap3]; rfl

theorem SSMag.to_apps : ∀ {t : Term}, SSMag t →
    ∃ M : List Term, t = apps (S ⬝ S) M ∧ ∀ w ∈ M, SSMag w := by
  intro t h
  induction h with
  | ss => exact ⟨[], rfl, fun _ hm => by cases hm⟩
  | @app u v _ hv ihu _ =>
    obtain ⟨M, rfl, hM⟩ := ihu
    refine ⟨M ++ [v], (apps_snoc (S ⬝ S) M v).symm, fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hm | hvs
    · exact hM w hm
    · rcases List.mem_cons.mp hvs with rfl | hnil
      · exact hv
      · cases hnil

/-- `GEven t`: `apps S L` or `apps (S ⬝ S) L` with every `w ∈ L` in `SSMag`. -/
def GEven (t : Term) : Prop :=
  (∃ L : List Term, t = apps S L ∧ ∀ w ∈ L, SSMag w) ∨
  (∃ L : List Term, t = apps (S ⬝ S) L ∧ ∀ w ∈ L, SSMag w)

theorem GEven.pure {t : Term} (h : GEven t) : PureS t := by
  have happs : ∀ (L : List Term) {u : Term}, PureS u → (∀ w ∈ L, SSMag w) → PureS (apps u L) := by
    intro L
    induction L with
    | nil => intro _ hu _; exact hu
    | cons w L ih =>
      intro u hu hL
      exact ih (.app hu (hL w List.mem_cons_self).pure) (fun z hz => hL z (List.mem_cons_of_mem w hz))
  rcases h with ⟨L, rfl, hL⟩ | ⟨L, rfl, hL⟩
  · exact happs L .S hL
  · exact happs L (.app .S .S) hL

theorem actL_ap3_ssmag : ∀ (L : List Term) (q : Fin 3),
    (∀ w ∈ L, SSMag w) → actL ap3Aut L q = q := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons w L ih =>
    intro q hL
    have hw : ap3Aut.eval w = ⟨1, by decide⟩ := (hL w List.mem_cons_self).eval_ap3
    show actL ap3Aut L (ap3Aut.app q (ap3Aut.eval w)) = q
    rw [hw]
    have hid : ap3Aut.app q ⟨1, by decide⟩ = q := rfl
    rw [hid]
    exact ih q (fun z hz => hL z (List.mem_cons_of_mem w hz))

theorem eval_apps_ap3 (u : Term) (L : List Term) :
    ap3Aut.eval (apps u L) = actL ap3Aut L (ap3Aut.eval u) := by
  induction L generalizing u with
  | nil => rfl
  | cons w L ih => exact ih (u ⬝ w)

/-- Every term in `GEven` has `ap3Aut.eval t ≠ 2`! -/
theorem GEven.eval_ap3_ne_2 {t : Term} (h : GEven t) : ap3Aut.eval t ≠ ⟨2, by decide⟩ := by
  rcases h with ⟨L, rfl, hL⟩ | ⟨L, rfl, hL⟩
  · rw [eval_apps_ap3, actL_ap3_ssmag L _ hL]
    intro hc; have hv := congrArg Fin.val hc; cases hv
  · rw [eval_apps_ap3, actL_ap3_ssmag L _ hL]
    intro hc; have hv := congrArg Fin.val hc; cases hv

/-- **`GEven` is 100% closed under `orb 1` (head reduction)!** -/
theorem GEven.orb_one {t : Term} (h : GEven t) : GEven (orb 1 t) := by
  have hp := h.pure
  rcases h with ⟨L, rfl, hL⟩ | ⟨L, rfl, hL⟩
  · cases L with
    | nil =>
      change GEven (orb 1 S)
      rw [orb_const_of_hnf (.inl rfl)]; exact .inl ⟨[], rfl, hL⟩
    | cons a L1 =>
      cases L1 with
      | nil =>
        change GEven (orb 1 (S ⬝ a))
        rw [orb_const_of_hnf (.inr (.inl ⟨a, rfl⟩))]; exact .inl ⟨[a], rfl, hL⟩
      | cons b L2 =>
        cases L2 with
        | nil =>
          change GEven (orb 1 (S ⬝ a ⬝ b))
          rw [orb_const_of_hnf (.inr (.inr ⟨a, b, rfl⟩))]; exact .inl ⟨[a, b], rfl, hL⟩
        | cons c L3 =>
          have e1 : orb 1 (apps S (a :: b :: c :: L3)) = apps ((a ⬝ c) ⬝ (b ⬝ c)) L3 :=
            orb_one_S_apps (L := L3) hp
          rw [e1]
          have ha : SSMag a := hL a List.mem_cons_self
          have hb : SSMag b := hL b (List.mem_cons_of_mem a List.mem_cons_self)
          have hc : SSMag c := hL c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
          have hL3 : ∀ w ∈ L3, SSMag w := fun w hw =>
            hL w (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c hw)))
          obtain ⟨M, rfl, hM⟩ := ha.to_apps
          right
          refine ⟨M ++ [c, b ⬝ c] ++ L3, ?_, fun w hw => ?_⟩
          · rw [← apps_append, ← apps_append]; rfl
          · rcases List.mem_append.mp hw with h1 | h3
            · rcases List.mem_append.mp h1 with hm | hcb
              · exact hM w hm
              · rcases List.mem_cons.mp hcb with rfl | hcb'
                · exact hc
                · rcases List.mem_cons.mp hcb' with rfl | hnil
                  · exact .app hb hc
                  · cases hnil
            · exact hL3 w h3
  · cases L with
    | nil =>
      change GEven (orb 1 (S ⬝ S))
      rw [orb_const_of_hnf (.inr (.inl ⟨S, rfl⟩))]; exact .inr ⟨[], rfl, hL⟩
    | cons a L1 =>
      cases L1 with
      | nil =>
        change GEven (orb 1 (S ⬝ S ⬝ a))
        rw [orb_const_of_hnf (.inr (.inr ⟨S, a, rfl⟩))]; exact .inr ⟨[a], rfl, hL⟩
      | cons b L2 =>
        have e1 : orb 1 (apps (S ⬝ S) (a :: b :: L2)) = apps S (b :: (a ⬝ b) :: L2) :=
          orb_one_S_apps (L := L2) hp
        rw [e1]
        have ha : SSMag a := hL a List.mem_cons_self
        have hb : SSMag b := hL b (List.mem_cons_of_mem a List.mem_cons_self)
        have hL2 : ∀ w ∈ L2, SSMag w := fun w hw =>
          hL w (List.mem_cons_of_mem a (List.mem_cons_of_mem b hw))
        left
        refine ⟨b :: (a ⬝ b) :: L2, rfl, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact hb
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact .app ha hb
          · exact hL2 w hw2

theorem GEven.orb_n {t : Term} (h : GEven t) : ∀ n, GEven (orb n t) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show n + 1 = n + 1 from rfl, orb_add]
    exact ih.orb_one

/-- Every term in `GEven` is eternal for `ap3Aut` targeting state `2`! -/
theorem GEven.ap3_eternal {t : Term} (h : GEven t) : Eternal ap3Aut.obs ⟨2, by decide⟩ t := by
  intro hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  exact (h.orb_n n).eval_ap3_ne_2 hn

/-- Every `apps f L` in `GEven` has `∀ w ∈ L, SSMag w` (so `actL ap3Aut L = id`, NEVER `OutConst`!). -/
theorem GEven.apps_args_ssmag {f : Term} {L : List Term} (h : GEven (apps f L)) (hf36 : fold f = 36) :
    ∀ w ∈ L, SSMag w := by
  have helper : ∀ (k : Nat) (M : List Term) {u v : Term} (N : List Term),
      N.length ≤ k → apps u M = apps v N → (∀ w ∈ M, SSMag w) → fold v = 36 →
      (u = S ∨ u = S ⬝ S) → ∀ w ∈ N, SSMag w := by
    intro k
    induction k with
    | zero =>
      intro M u v N hlen _ _ _ _ w hw
      cases N with
      | nil => cases hw
      | cons _ _ => simp only [List.length_cons] at hlen; exfalso; omega
    | succ k ih =>
      intro M u v N hlen heq hM hv36 hu
      rcases list_snoc_cases N with rfl | ⟨N', last, eN⟩
      · intro _ hw; cases hw
      · rw [eN, apps_snoc] at heq
        have hlen' : N'.length ≤ k := by rw [eN, List.length_append] at hlen; simp only [List.length_singleton] at hlen; omega
        rcases list_snoc_cases M with rfl | ⟨M', mlast, rfl⟩
        · exfalso
          rcases hu with rfl | rfl
          · cases heq
          · injection heq with ef _
            cases N' with
            | nil =>
              dsimp only [apps] at ef
              rw [← ef] at hv36; cases hv36
            | cons a K =>
              rcases list_snoc_cases (a :: K) with hn | ⟨_, _, es⟩
              · cases hn
              · rw [es, apps_snoc] at ef; cases ef
        · rw [apps_snoc] at heq
          injection heq with ef el
          have hM' : ∀ w ∈ M', SSMag w := fun w hw => hM w (List.mem_append.mpr (.inl hw))
          have hlast : SSMag last := by rw [← el]; exact hM mlast (List.mem_append.mpr (.inr List.mem_cons_self))
          intro w hw
          rw [eN] at hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact ih M' N' hlen' ef hM' hv36 hu w h1
          · rcases List.mem_cons.mp h2 with rfl | hnil
            · exact hlast
            · cases hnil
  rcases h with ⟨M, heq, hM⟩ | ⟨M, heq, hM⟩
  · exact helper L.length M L (Nat.le_refl _) heq.symm hM hf36 (.inl rfl)
  · exact helper L.length M L (Nat.le_refl _) heq.symm hM hf36 (.inr rfl)

/-- Explicit 10-leaf closed pure-`S` term `SS(SS)(SS)(SS)(SS)` eternal & non-collapsing for `Aperiodic3`! -/
def w10 : Term := S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S)

theorem w10_pure : PureS w10 := by
  repeat (first | exact .S | apply PureS.app)

theorem w10_fold : fold w10 = 36 := by decide +kernel

theorem w10_geeven : GEven w10 :=
  .inr ⟨[S ⬝ S, S ⬝ S, S ⬝ S, S ⬝ S], rfl, fun w hw => by
    rcases List.mem_cons.mp hw with rfl | h1
    · exact .ss
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact .ss
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact .ss
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact .ss
          · cases h4⟩

/-- **10-Leaf Non-Collapsing Eternal Witness for 3-State `Aperiodic3`**:
`w10 = SS(SS)(SS)(SS)(SS)` (`fold w10 = 36`) is eternal for target state `2` AND never
collapses to `OutConst`! -/
theorem w10_ap3_eternal : Eternal ap3Aut.obs ⟨2, by decide⟩ w10 :=
  w10_geeven.ap3_eternal

theorem w10_ap3_non_collapsing :
    ∀ n f L, orb n w10 = apps f L → fold f = 36 → ¬ OutConst ap3Aut L := by
  intro n f L eq hf36 hconst
  have hg : GEven (apps f L) := eq ▸ w10_geeven.orb_n n
  have hL : ∀ w ∈ L, SSMag w := hg.apps_args_ssmag hf36
  have h01 : actL ap3Aut L ⟨0, by decide⟩ = actL ap3Aut L ⟨1, by decide⟩ :=
    hconst ⟨0, by decide⟩ ⟨1, by decide⟩
  have e0 : actL ap3Aut L ⟨0, by decide⟩ = ⟨0, by decide⟩ := actL_ap3_ssmag L ⟨0, by decide⟩ hL
  have e1 : actL ap3Aut L ⟨1, by decide⟩ = ⟨1, by decide⟩ := actL_ap3_ssmag L ⟨1, by decide⟩ hL
  have hbad : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := e0.symm.trans (h01.trans e1)
  have hv := congrArg Fin.val hbad
  cases hv

/-- **4-State Rational Recognizer `gEvenAut : TreeAut Bool`** for the `Step`-closed sub-grammar
`GEven`:
- state 0: `S`
- state 1: `SSMag` (`S ⬝ S` closed under app)
- state 2: `apps S (w :: L)` with `w, L ⊆ SSMag`
- state 3: error/other
Accepts states `{0, 1, 2}` (which equals `GEven`!). -/
def gEvenAut : TreeAut Bool where
  N := 4
  qS := ⟨0, by decide⟩
  qK := ⟨3, by decide⟩
  qI := ⟨3, by decide⟩
  app := fun x y =>
    if x.val = 0 ∧ y.val = 0 then ⟨1, by decide⟩
    else if x.val = 1 ∧ y.val = 1 then ⟨1, by decide⟩
    else if x.val = 0 ∧ y.val = 1 then ⟨2, by decide⟩
    else if x.val = 2 ∧ y.val = 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  out := fun x => decide (x.val < 3)

theorem gEvenAut_spec : ∀ t : Term,
    ((gEvenAut.eval t).val = 0 → t = S) ∧
    ((gEvenAut.eval t).val = 1 → SSMag t) ∧
    ((gEvenAut.eval t).val = 2 → ∃ L, t = apps S L ∧ ∀ w ∈ L, SSMag w) := by
  intro t
  induction t with
  | S => exact ⟨(fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩
  | K => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | I => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | app f x ihf ihx =>
    have hf0 := ihf.1; have hf1 := ihf.2.1; have hf2 := ihf.2.2
    have hx0 := ihx.1; have hx1 := ihx.2.1
    have hltf := (gEvenAut.eval f).isLt
    have hltx := (gEvenAut.eval x).isLt
    refine ⟨?_, ?_, ?_⟩
    · intro h
      change (if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut.eval f).val = 1 ∧ (gEvenAut.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut.eval f).val = 2 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 0 at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h <;> cases h
    · intro h
      change (if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut.eval f).val = 1 ∧ (gEvenAut.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut.eval f).val = 2 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 1 at h
      split at h
      · rename_i h00; rw [hf0 h00.1, hx0 h00.2]; exact .ss
      · split at h
        · rename_i h11; exact .app (hf1 h11.1) (hx1 h11.2)
        · split at h; · cases h
          split at h <;> cases h
    · intro h
      change (if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 0 then (⟨1, by decide⟩ : Fin 4)
              else if (gEvenAut.eval f).val = 1 ∧ (gEvenAut.eval x).val = 1 then ⟨1, by decide⟩
              else if (gEvenAut.eval f).val = 0 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else if (gEvenAut.eval f).val = 2 ∧ (gEvenAut.eval x).val = 1 then ⟨2, by decide⟩
              else ⟨3, by decide⟩).val = 2 at h
      split at h; · cases h
      split at h; · cases h
      split at h
      · rename_i h01; rw [hf0 h01.1]
        exact ⟨[x], rfl, fun w hw => by rcases List.mem_cons.mp hw with rfl | hn; exact hx1 h01.2; cases hn⟩
      · split at h
        · rename_i h21
          obtain ⟨L, rfl, hL⟩ := hf2 h21.1
          refine ⟨L ++ [x], (apps_snoc S L x).symm, fun w hw => ?_⟩
          rcases List.mem_append.mp hw with h1 | h2
          · exact hL w h1
          · rcases List.mem_cons.mp h2 with rfl | hn
            · exact hx1 h21.2
            · cases hn
        · cases h

theorem gEvenAut_sound_geeven {t : Term} (h : gEvenAut.obs t = true) : GEven t := by
  have hlt : (gEvenAut.eval t).val < 3 := of_decide_eq_true h
  have hs := gEvenAut_spec t
  match hv : (gEvenAut.eval t).val with
  | 0 => exact .inl ⟨[], hs.1 hv, fun _ hm => by cases hm⟩
  | 1 => exact .inr (hs.2.1 hv).to_apps
  | 2 => exact .inl (hs.2.2 hv)
  | k + 3 => exfalso; omega

/-- **Rational Sound Certificate Beyond `OutConst`**:
`Cert ap3Aut ⟨2, _⟩ gEvenAut` is a sound semi-decidable certificate system for `Aperiodic3`
target `2` that certifies non-collapsing eternal `fold = 36` orbits (including `w10`)! -/
theorem gEvenAut_sound_cert :
    SoundCert ap3Aut.obs ⟨2, by decide⟩ (Cert ap3Aut ⟨2, by decide⟩ gEvenAut) := by
  refine ⟨cert_semidec ap3Aut ⟨2, by decide⟩ gEvenAut, ?_⟩
  rintro t ⟨K, hBK, hAK⟩ hf
  rw [fire_iff] at hf
  obtain ⟨n, hn⟩ := hf
  rcases Nat.lt_or_ge K n with hgt | hle
  · have eorb : orb n t = orb (n - K) (orb K t) := by
      rw [← orb_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
    have het : Eternal ap3Aut.obs ⟨2, by decide⟩ (orb K t) :=
      (gEvenAut_sound_geeven hBK).ap3_eternal
    exact het ((fire_iff ap3Aut.obs ⟨2, by decide⟩ (orb K t)).mpr ⟨n - K, by rw [← eorb]; exact hn⟩)
  · exact hAK n hle hn

theorem gEvenAut_certifies_w10 : Cert ap3Aut ⟨2, by decide⟩ gEvenAut w10 := by
  refine ⟨0, by decide +kernel, fun n hn => ?_⟩
  rw [Nat.le_zero.mp hn]
  exact fun h0 => w10_ap3_eternal ((fire_iff ap3Aut.obs ⟨2, by decide⟩ w10).mpr ⟨0, h0⟩)

end FireNonCollapsing
