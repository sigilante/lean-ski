import Ski.SI3Decidability

/-!
# SI6 — Concrete `{S, B, W, I}` Computational Boundary Under Full `BConv` & Fast-Growing `{S, B, I}` Arithmetic

This module upgrades `Ski.SI3Decidability` (#214, which proved `φ(n) ≥ n` for an abstract
`n`-iterator atom `cnAtom` under reduction `CnSteps`) to **concrete Church numerals `churchSBI n`**
under **full equational conversion `BConv basisSBWI`**, and establishes the sharp positive
fast-growing arithmetic hierarchy strictly inside `{S, B, I}`:

## Part 1 — Constructive Church–Rosser (Confluence) for `basisSBWI`
- Parallel reduction `ParSBWI` and complete development `cdSBWI` (Tait–Martin-Löf method,
  strictly constructive — zero `Classical.choice`):
  - **`parSBWI_cd`**: `ParSBWI t u → ParSBWI u (cdSBWI t)`.
  - **`sbwi_church_rosser`**: `BConv basisSBWI t u → ∃ z, BSteps basisSBWI t z ∧ BSteps basisSBWI u z`.
  - **`sbwi_bconv_to_nf`**: if `BConv basisSBWI t u` and `NF_SBWI u`, then `BSteps basisSBWI t u`.
  - **`iterApp_vars_nf`**: `iterApp k vx vy` is in `NF_SBWI` for every `k : Nat`.

## Part 2 — Concrete `{S, B, W, I}` Church-Function Lower Bound (`n + 1 ≤ k`) Under `BSteps` & `BConv`
- Colored calculus `CTerm` introducing atomic normal-form boxes `c2'` (`cS ⋄ cB ⋄ cI`) and
  `cSB'` (`cS ⋄ cB`) with exact 1-to-1 reduction lifting **`bstep_lift`** / **`bsteps_lift`**
  from concrete `BSteps basisSBWI` (`eraseC t = u`).
- Invariant `NoClosedRightOfSB` + total weight `sbCount t + varCountC 0 t + varCountC 1 t`
  preserved monotonically by every `CStep` rule (`cstep_preserves`, `csteps_weight_mono`):
  - **`sbwi_concrete_church_lower_bound`**: for every term `F : BTerm` (closed or open!), every `n`,
    and every `k`, `BSteps basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) → n + 1 ≤ k`.
  - **`sbwi_bconv_church_lower_bound`**: upgraded via `sbwi_church_rosser` to **full equational
    conversion**: `BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) → n + 1 ≤ k`!
  - **`no_pred_bconv_SBWI`**: no term `F : BTerm` computes Church predecessor
    (`c_{n+2} ↦ c_{n+1}`) on concrete `churchSBI` under full `BConv basisSBWI`.
  - **`no_bounded_test_bconv_SBWI`**: no term `F : BTerm` maps all concrete `churchSBI n`
    into `{c₁, ..., c_B}` under full `BConv basisSBWI` (ruling out `isOne`, `parity`, `mod d`,
    constant maps, and bounded conditional branching).
  - **`no_sublinear_bconv_SBWI`**: no term `F : BTerm` maps even a single `churchSBI n`
    to `iterApp k vx vy` with `k < n + 1` (ruling out `div2`, subtraction, etc.).

## Part 3 — Sharpness: Fast-Growing Positive Arithmetic Strictly Inside `{S, B, I}` (NO `C`, NO `W`)
- **`exp_sbi_spec`**: `BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x) (iterApp ((n + 1) ^ (m + 1)) f x)`.
- **`powSelf_sbi_spec`**: `powSelf_sbi := cS ⋄ cI ⋄ cI` computes `n ↦ n^n`:
  `BSteps basisSBI (powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x) (iterApp ((n + 1) ^ (n + 1)) f x)`.
- **`tower2_sbi_spec`**: `churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1` computes the super-exponential
  hyper-tower `tower2 (m + 1)` (`tower2 0 = 2`, `tower2 (k + 1) = (tower2 k) ^ (tower2 k)` =
  `2, 4, 256, 256^256, ...`) strictly inside `{S, B, I}`!
- Bundled in **`si6_summary`**.
-/

namespace SI6Power
open WeakBases CubeInterior SI3Decidability

/-! ## Part 1: Constructive Church–Rosser (Confluence) for `basisSBWI` -/

section ConfluenceSBWI

/-- Parallel one-step reduction for `basisSBWI` (`{S, B, W, I}`). -/
inductive ParSBWI : BTerm → BTerm → Prop
  | refl (t : BTerm) : ParSBWI t t
  | app {f f' a a' : BTerm} : ParSBWI f f' → ParSBWI a a' → ParSBWI (f ⋄ a) (f' ⋄ a')
  | S {x x' y y' z z' : BTerm} :
      ParSBWI x x' → ParSBWI y y' → ParSBWI z z' →
      ParSBWI (cS ⋄ x ⋄ y ⋄ z) ((x' ⋄ z') ⋄ (y' ⋄ z'))
  | B {x x' y y' z z' : BTerm} :
      ParSBWI x x' → ParSBWI y y' → ParSBWI z z' →
      ParSBWI (cB ⋄ x ⋄ y ⋄ z) (x' ⋄ (y' ⋄ z'))
  | W {x x' y y' : BTerm} :
      ParSBWI x x' → ParSBWI y y' →
      ParSBWI (cW ⋄ x ⋄ y) ((x' ⋄ y') ⋄ y')
  | I {x x' : BTerm} :
      ParSBWI x x' → ParSBWI (cI ⋄ x) x'

/-- Complete development for `basisSBWI`. -/
def cdSBWI : BTerm → BTerm
  | .app (.app (.app (.comb .S) x) y) z => (cdSBWI x ⋄ cdSBWI z) ⋄ (cdSBWI y ⋄ cdSBWI z)
  | .app (.app (.app (.comb .B) x) y) z => cdSBWI x ⋄ (cdSBWI y ⋄ cdSBWI z)
  | .app (.app (.comb .W) x) y => (cdSBWI x ⋄ cdSBWI y) ⋄ cdSBWI y
  | .app (.comb .I) x => cdSBWI x
  | .app f a => cdSBWI f ⋄ cdSBWI a
  | t => t

theorem parSBWI_self_cd : ∀ t : BTerm, ParSBWI t (cdSBWI t)
  | .comb c => .refl (.comb c)
  | .var n => .refl (.var n)
  | .app (.comb .I) x => .I (parSBWI_self_cd x)
  | .app (.app (.comb .W) x) y => .W (parSBWI_self_cd x) (parSBWI_self_cd y)
  | .app (.app (.app (.comb .S) x) y) z =>
      .S (parSBWI_self_cd x) (parSBWI_self_cd y) (parSBWI_self_cd z)
  | .app (.app (.app (.comb .B) x) y) z =>
      .B (parSBWI_self_cd x) (parSBWI_self_cd y) (parSBWI_self_cd z)
  | .app (.comb .S) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.comb .B) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.comb .C) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.comb .W) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.comb .T) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.comb .J) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.var _) a => .app (.refl _) (parSBWI_self_cd a)
  | .app (.app (.comb .S) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.comb .B) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.comb .C) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.comb .T) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.comb .I) x) y => .app (parSBWI_self_cd (.app (.comb .I) x)) (parSBWI_self_cd y)
  | .app (.app (.comb .J) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.var _) x) y => .app (.app (.refl _) (parSBWI_self_cd x)) (parSBWI_self_cd y)
  | .app (.app (.app (.comb .C) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.comb .C) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.comb .W) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.comb .W) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.comb .T) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.comb .T) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.comb .I) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.comb .I) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.comb .J) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.comb .J) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.var n) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.var n) x) y)) (parSBWI_self_cd z)
  | .app (.app (.app (.app p q) x) y) z =>
      .app (parSBWI_self_cd (.app (.app (.app p q) x) y)) (parSBWI_self_cd z)

theorem parSBWI_comb_inv {c : Comb} {u : BTerm} (h : ParSBWI (.comb c) u) : u = .comb c := by
  cases h; rfl

theorem parSBWI_S1_inv {x u : BTerm} (h : ParSBWI (cS ⋄ x) u) :
    ∃ x', u = cS ⋄ x' ∧ ParSBWI x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl x⟩
  | app hf ha => rw [parSBWI_comb_inv hf]; exact ⟨_, rfl, ha⟩

theorem parSBWI_S2_inv {x y u : BTerm} (h : ParSBWI (cS ⋄ x ⋄ y) u) :
    ∃ x' y', u = cS ⋄ x' ⋄ y' ∧ ParSBWI x x' ∧ ParSBWI y y' := by
  cases h with
  | refl => exact ⟨x, y, rfl, .refl x, .refl y⟩
  | app hf ha =>
    obtain ⟨x', hx', hpx⟩ := parSBWI_S1_inv hf
    rw [hx']; exact ⟨x', _, rfl, hpx, ha⟩

theorem parSBWI_B1_inv {x u : BTerm} (h : ParSBWI (cB ⋄ x) u) :
    ∃ x', u = cB ⋄ x' ∧ ParSBWI x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl x⟩
  | app hf ha => rw [parSBWI_comb_inv hf]; exact ⟨_, rfl, ha⟩

theorem parSBWI_B2_inv {x y u : BTerm} (h : ParSBWI (cB ⋄ x ⋄ y) u) :
    ∃ x' y', u = cB ⋄ x' ⋄ y' ∧ ParSBWI x x' ∧ ParSBWI y y' := by
  cases h with
  | refl => exact ⟨x, y, rfl, .refl x, .refl y⟩
  | app hf ha =>
    obtain ⟨x', hx', hpx⟩ := parSBWI_B1_inv hf
    rw [hx']; exact ⟨x', _, rfl, hpx, ha⟩

theorem parSBWI_W1_inv {x u : BTerm} (h : ParSBWI (cW ⋄ x) u) :
    ∃ x', u = cW ⋄ x' ∧ ParSBWI x x' := by
  cases h with
  | refl => exact ⟨x, rfl, .refl x⟩
  | app hf ha => rw [parSBWI_comb_inv hf]; exact ⟨_, rfl, ha⟩

/-- Triangle property: every parallel reduct of `t` reduces in parallel to `cdSBWI t`. -/
theorem parSBWI_cd : ∀ {t u : BTerm}, ParSBWI t u → ParSBWI u (cdSBWI t)
  | t, _, .refl _ => parSBWI_self_cd t
  | _, _, .S hx hy hz =>
      .app (.app (parSBWI_cd hx) (parSBWI_cd hz)) (.app (parSBWI_cd hy) (parSBWI_cd hz))
  | _, _, .B hx hy hz =>
      .app (parSBWI_cd hx) (.app (parSBWI_cd hy) (parSBWI_cd hz))
  | _, _, .W hx hy =>
      .app (.app (parSBWI_cd hx) (parSBWI_cd hy)) (parSBWI_cd hy)
  | .app (.comb .I) x, _, .I hx => by show ParSBWI _ (cdSBWI x); exact parSBWI_cd hx
  | .app (.comb .I) x, _, .app hf ha => by
      rw [parSBWI_comb_inv hf]
      show ParSBWI (cI ⋄ _) (cdSBWI x)
      exact .I (parSBWI_cd ha)
  | .app (.app (.comb .W) x) y, _, .app hf ha => by
      obtain ⟨x', hx', hpx⟩ := parSBWI_W1_inv hf
      rw [hx']
      exact .W (parSBWI_cd hpx) (parSBWI_cd ha)
  | .app (.app (.app (.comb .S) x) y) z, _, .app hf ha => by
      obtain ⟨x', y', hxy, hpx, hpy⟩ := parSBWI_S2_inv hf
      rw [hxy]
      exact .S (parSBWI_cd hpx) (parSBWI_cd hpy) (parSBWI_cd ha)
  | .app (.app (.app (.comb .B) x) y) z, _, .app hf ha => by
      obtain ⟨x', y', hxy, hpx, hpy⟩ := parSBWI_B2_inv hf
      rw [hxy]
      exact .B (parSBWI_cd hpx) (parSBWI_cd hpy) (parSBWI_cd ha)
  | .app (.comb .S) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.comb .B) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.comb .C) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.comb .W) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.comb .T) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.comb .J) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.var n) a, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .S) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .B) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .C) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .T) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .I) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.comb .J) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.var n) x) y, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.comb .C) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.comb .W) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.comb .T) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.comb .I) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.comb .J) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.var n) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)
  | .app (.app (.app (.app p q) x) y) z, _, .app hf ha => .app (parSBWI_cd hf) (parSBWI_cd ha)

theorem parSBWI_diamond {t u₁ u₂ : BTerm} (h1 : ParSBWI t u₁) (h2 : ParSBWI t u₂) :
    ∃ z, ParSBWI u₁ z ∧ ParSBWI u₂ z :=
  ⟨cdSBWI t, parSBWI_cd h1, parSBWI_cd h2⟩

theorem parSBWI_of_bstep {t u : BTerm} (h : BStep basisSBWI t u) : ParSBWI t u := by
  induction h with
  | S x y z _ => exact .S (.refl x) (.refl y) (.refl z)
  | B x y z _ => exact .B (.refl x) (.refl y) (.refl z)
  | C _ _ _ h => cases h
  | W x y _ => exact .W (.refl x) (.refl y)
  | T _ _ h => cases h
  | I x _ => exact .I (.refl x)
  | J _ _ _ _ h => cases h
  | appL a _ ih => exact .app ih (.refl a)
  | appR f _ ih => exact .app (.refl f) ih

theorem bsteps_of_parSBWI {t u : BTerm} (h : ParSBWI t u) : BSteps basisSBWI t u := by
  induction h with
  | refl t => exact .refl t
  | app _ _ ihf iha => exact (BSteps.appL _ ihf).trans (BSteps.appR _ iha)
  | S _ _ _ ihx ihy ihz =>
      exact .step (.S _ _ _ rfl)
        ((BSteps.appL _ ((BSteps.appL _ ihx).trans (BSteps.appR _ ihz))).trans
          (BSteps.appR _ ((BSteps.appL _ ihy).trans (BSteps.appR _ ihz))))
  | B _ _ _ ihx ihy ihz =>
      exact .step (.B _ _ _ rfl)
        ((BSteps.appL _ ihx).trans
          (BSteps.appR _ ((BSteps.appL _ ihy).trans (BSteps.appR _ ihz))))
  | W _ _ ihx ihy =>
      exact .step (.W _ _ rfl)
        ((BSteps.appL _ ((BSteps.appL _ ihx).trans (BSteps.appR _ ihy))).trans
          (BSteps.appR _ ihy))
  | I _ ihx => exact .step (.I _ rfl) ihx

/-- Reflexive-transitive closure of `ParSBWI`. -/
inductive ParSBWIs : BTerm → BTerm → Prop
  | refl (t : BTerm) : ParSBWIs t t
  | step {t u v : BTerm} : ParSBWI t u → ParSBWIs u v → ParSBWIs t v

theorem parSBWIs_trans {t u v : BTerm} (h1 : ParSBWIs t u) (h2 : ParSBWIs u v) :
    ParSBWIs t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem parSBWIs_strip {t u v : BTerm} (h1 : ParSBWI t u) (h2 : ParSBWIs t v) :
    ∃ z, ParSBWIs u z ∧ ParSBWI v z := by
  induction h2 generalizing u with
  | refl _ => exact ⟨u, .refl u, h1⟩
  | step s _ ih =>
    obtain ⟨w, huw, hsw⟩ := parSBWI_diamond h1 s
    obtain ⟨z, hwz, hvz⟩ := ih hsw
    exact ⟨z, .step huw hwz, hvz⟩

theorem parSBWIs_confluent {t u v : BTerm} (h1 : ParSBWIs t u) (h2 : ParSBWIs t v) :
    ∃ z, ParSBWIs u z ∧ ParSBWIs v z := by
  induction h1 generalizing v with
  | refl _ => exact ⟨v, h2, .refl v⟩
  | step s _ ih =>
    obtain ⟨w, huw, hvw⟩ := parSBWIs_strip s h2
    obtain ⟨z, h1z, h2z⟩ := ih huw
    exact ⟨z, h1z, parSBWIs_trans (.step hvw (.refl _)) h2z⟩

theorem parSBWIs_of_bsteps {t u : BTerm} (h : BSteps basisSBWI t u) : ParSBWIs t u := by
  induction h with
  | refl t => exact .refl t
  | step s _ ih => exact .step (parSBWI_of_bstep s) ih

theorem bsteps_of_parSBWIs {t u : BTerm} (h : ParSBWIs t u) : BSteps basisSBWI t u := by
  induction h with
  | refl t => exact .refl t
  | step s _ ih => exact (bsteps_of_parSBWI s).trans ih

/-- **Church–Rosser (Confluence) for `basisSBWI` (`sbwi_church_rosser`)**:
if `BConv basisSBWI t u`, then `t` and `u` have a common `BSteps basisSBWI` reduct `z`. -/
theorem sbwi_church_rosser {t u : BTerm} (h : BConv basisSBWI t u) :
    ∃ z, BSteps basisSBWI t z ∧ BSteps basisSBWI u z := by
  suffices aux : ∃ z, ParSBWIs t z ∧ ParSBWIs u z by
    obtain ⟨z, h1, h2⟩ := aux
    exact ⟨z, bsteps_of_parSBWIs h1, bsteps_of_parSBWIs h2⟩
  induction h with
  | refl t => exact ⟨t, .refl t, .refl t⟩
  | step s => exact ⟨_, .step (parSBWI_of_bstep s) (.refl _), .refl _⟩
  | symm _ ih => obtain ⟨z, h1, h2⟩ := ih; exact ⟨z, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨z1, h1, h2⟩ := ih1
    obtain ⟨z2, h3, h4⟩ := ih2
    obtain ⟨z, hz1, hz2⟩ := parSBWIs_confluent h2 h3
    exact ⟨z, parSBWIs_trans h1 hz1, parSBWIs_trans h4 hz2⟩

/-- Normal form predicate for `basisSBWI`. -/
def NF_SBWI (t : BTerm) : Prop := ∀ u, ¬ BStep basisSBWI t u

theorem bsteps_eq_of_nf {t u : BTerm} (hnf : NF_SBWI t) (h : BSteps basisSBWI t u) : u = t := by
  cases h with
  | refl _ => rfl
  | step s _ => exact (hnf _ s).elim

/-- If `BConv basisSBWI t u` and `u` is a normal form, then `BSteps basisSBWI t u`. -/
theorem sbwi_bconv_to_nf {t u : BTerm} (h : BConv basisSBWI t u) (hnf : NF_SBWI u) :
    BSteps basisSBWI t u := by
  obtain ⟨z, htz, huz⟩ := sbwi_church_rosser h
  rw [bsteps_eq_of_nf hnf huz] at htz
  exact htz

theorem var_nf (n : Nat) : NF_SBWI (.var n) := fun _ h => by cases h

/-- `iterApp k vx vy` is in normal form for `basisSBWI` for every `k : Nat`. -/
theorem iterApp_vars_nf : ∀ k : Nat, NF_SBWI (iterApp k vx vy)
  | 0 => var_nf 1
  | k + 1 => by
    intro u h
    cases h with
    | appL _ h1 => exact var_nf 0 _ h1
    | appR _ h2 => exact iterApp_vars_nf k _ h2

end ConfluenceSBWI

/-! ## Part 2: Concrete `{S, B, W, I}` Church-Function Lower Bound (`n + 1 ≤ k`) Under `BSteps` & `BConv` -/

section ConcreteLowerBound

/-- Colored `{S, B, W, I}` terms with atomic normal-form boxes `c2'` (`cS ⋄ cB ⋄ cI`) and
`cSB'` (`cS ⋄ cB`) for tracking concrete `churchSBI n` through arbitrary `BSteps basisSBWI`. -/
inductive CTerm
  | comb (c : Comb)
  | c2'
  | cSB'
  | var (n : Nat)
  | app (f a : CTerm)
  deriving DecidableEq, Repr

infixl:70 " ⋆ " => CTerm.app

/-- Forget colors, mapping `c2' ↦ cS ⋄ cB ⋄ cI` and `cSB' ↦ cS ⋄ cB`. -/
def eraseC : CTerm → BTerm
  | .comb c => .comb c
  | .c2' => cS ⋄ cB ⋄ cI
  | .cSB' => cS ⋄ cB
  | .var n => .var n
  | .app f a => eraseC f ⋄ eraseC a

/-- Lift an uncolored `BTerm` identically into `CTerm`. -/
def liftC : BTerm → CTerm
  | .comb c => .comb c
  | .var n => .var n
  | .app f a => liftC f ⋆ liftC a

theorem eraseC_liftC : ∀ t : BTerm, eraseC (liftC t) = t
  | .comb _ => rfl
  | .var _ => rfl
  | .app f a => by simp [liftC, eraseC, eraseC_liftC f, eraseC_liftC a]

/-- Colored concrete Church numerals for `n ≥ 1` (`churchC (n + 1)` erases to `churchSBI (n + 1)`). -/
def churchC : Nat → CTerm
  | 0 => .c2'
  | m + 1 => .cSB' ⋆ churchC m

theorem eraseC_churchC : ∀ m : Nat, eraseC (churchC m) = churchSBI (m + 1)
  | 0 => rfl
  | m + 1 => by simp [churchC, churchSBI, eraseC, eraseC_churchC m]

/-- Colored one-step reduction matching `BStep basisSBWI` 1-to-1 under `eraseC`. -/
inductive CStep : CTerm → CTerm → Prop
  | S (x y z : CTerm) : CStep (.comb .S ⋆ x ⋆ y ⋆ z) ((x ⋆ z) ⋆ (y ⋆ z))
  | B (x y z : CTerm) : CStep (.comb .B ⋆ x ⋆ y ⋆ z) (x ⋆ (y ⋆ z))
  | W (x y : CTerm)   : CStep (.comb .W ⋆ x ⋆ y) ((x ⋆ y) ⋆ y)
  | I (x : CTerm)     : CStep (.comb .I ⋆ x) x
  | C2 (g : CTerm)    : CStep (.c2' ⋆ g) ((.comb .B ⋆ g) ⋆ (.comb .I ⋆ g))
  | CSB (r g : CTerm) : CStep (.cSB' ⋆ r ⋆ g) ((.comb .B ⋆ g) ⋆ (r ⋆ g))
  | appL {f f' : CTerm} (a : CTerm) : CStep f f' → CStep (f ⋆ a) (f' ⋆ a)
  | appR (f : CTerm) {a a' : CTerm} : CStep a a' → CStep (f ⋆ a) (f ⋆ a')

inductive CSteps : CTerm → CTerm → Prop
  | refl (t : CTerm) : CSteps t t
  | step {t u v : CTerm} : CStep t u → CSteps u v → CSteps t v

theorem eraseC_eq_comb {t : CTerm} {c : Comb} (h : eraseC t = .comb c) : t = .comb c := by
  cases t <;> simp [eraseC] at h
  rw [h]

theorem eraseC_eq_S1 {t : CTerm} {x : BTerm} (h : eraseC t = cS ⋄ x) :
    (t = .cSB' ∧ x = cB) ∨ ∃ tx, t = .comb .S ⋆ tx ∧ eraseC tx = x := by
  cases t with
  | cSB' => simp [eraseC] at h; exact .inl ⟨rfl, h.symm⟩
  | app f a =>
    simp [eraseC] at h
    exact .inr ⟨a, by rw [eraseC_eq_comb h.1], h.2⟩
  | _ => simp [eraseC] at h

theorem eraseC_eq_S2 {t : CTerm} {x y : BTerm} (h : eraseC t = cS ⋄ x ⋄ y) :
    (t = .c2' ∧ x = cB ∧ y = cI) ∨
    (∃ ty, t = .cSB' ⋆ ty ∧ x = cB ∧ eraseC ty = y) ∨
    (∃ tx ty, t = .comb .S ⋆ tx ⋆ ty ∧ eraseC tx = x ∧ eraseC ty = y) := by
  cases t with
  | c2' => simp [eraseC] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | app f a =>
    simp [eraseC] at h
    rcases eraseC_eq_S1 h.1 with ⟨rf, rx⟩ | ⟨tx, rf, ex⟩
    · exact .inr (.inl ⟨a, by rw [rf], rx, h.2⟩)
    · exact .inr (.inr ⟨tx, a, by rw [rf], ex, h.2⟩)
  | _ => simp [eraseC] at h

theorem eraseC_eq_B1 {t : CTerm} {x : BTerm} (h : eraseC t = cB ⋄ x) :
    ∃ tx, t = .comb .B ⋆ tx ∧ eraseC tx = x := by
  cases t with
  | app f a => simp [eraseC] at h; exact ⟨a, by rw [eraseC_eq_comb h.1], h.2⟩
  | _ => simp [eraseC] at h

theorem eraseC_eq_B2 {t : CTerm} {x y : BTerm} (h : eraseC t = cB ⋄ x ⋄ y) :
    ∃ tx ty, t = .comb .B ⋆ tx ⋆ ty ∧ eraseC tx = x ∧ eraseC ty = y := by
  cases t with
  | app f a =>
    simp [eraseC] at h
    obtain ⟨tx, rf, ex⟩ := eraseC_eq_B1 h.1
    exact ⟨tx, a, by rw [rf], ex, h.2⟩
  | _ => simp [eraseC] at h

theorem eraseC_eq_W1 {t : CTerm} {x : BTerm} (h : eraseC t = cW ⋄ x) :
    ∃ tx, t = .comb .W ⋆ tx ∧ eraseC tx = x := by
  cases t with
  | app f a => simp [eraseC] at h; exact ⟨a, by rw [eraseC_eq_comb h.1], h.2⟩
  | _ => simp [eraseC] at h

theorem bstep_not_cSB (u : BTerm) : ¬ BStep basisSBWI (cS ⋄ cB) u := by
  intro h
  cases h with
  | appL _ h1 => cases h1
  | appR _ h2 => cases h2

theorem bstep_not_c2 (u : BTerm) : ¬ BStep basisSBWI (cS ⋄ cB ⋄ cI) u := by
  intro h
  cases h with
  | appL _ h1 => exact bstep_not_cSB _ h1
  | appR _ h2 => cases h2

/-- **Exact 1-to-1 Lifting of `BStep basisSBWI` to `CStep`**:
every concrete `{S, B, W, I}` step on `eraseC t` lifts to a `CStep` on `t`. -/
theorem bstep_lift : ∀ {t : CTerm} {u : BTerm},
    BStep basisSBWI (eraseC t) u → ∃ t', CStep t t' ∧ eraseC t' = u := by
  intro t u h
  generalize he : eraseC t = e at h
  induction h generalizing t with
  | S x y z _ =>
    cases t with
    | app f a =>
      simp [eraseC] at he
      rcases eraseC_eq_S2 he.1 with ⟨rf, rx, ry⟩ | ⟨ty, rf, rx, ey⟩ | ⟨tx, ty, rf, ex, ey⟩
      · rw [rf]; exact ⟨(.comb .B ⋆ a) ⋆ (.comb .I ⋆ a), .C2 a, by simp [eraseC, rx, ry, he.2]⟩
      · rw [rf]; exact ⟨(.comb .B ⋆ a) ⋆ (ty ⋆ a), .CSB ty a, by simp [eraseC, rx, ey, he.2]⟩
      · rw [rf]; exact ⟨(tx ⋆ a) ⋆ (ty ⋆ a), .S tx ty a, by simp [eraseC, ex, ey, he.2]⟩
    | _ => simp [eraseC] at he
  | B x y z _ =>
    cases t with
    | app f a =>
      simp [eraseC] at he
      obtain ⟨tx, ty, rf, ex, ey⟩ := eraseC_eq_B2 he.1
      rw [rf]; exact ⟨tx ⋆ (ty ⋆ a), .B tx ty a, by simp [eraseC, ex, ey, he.2]⟩
    | _ => simp [eraseC] at he
  | C _ _ _ hb => cases hb
  | W x y _ =>
    cases t with
    | app f a =>
      simp [eraseC] at he
      obtain ⟨tx, rf, ex⟩ := eraseC_eq_W1 he.1
      rw [rf]; exact ⟨(tx ⋆ a) ⋆ a, .W tx a, by simp [eraseC, ex, he.2]⟩
    | _ => simp [eraseC] at he
  | T _ _ hb => cases hb
  | I x _ =>
    cases t with
    | app f a =>
      simp [eraseC] at he
      rw [eraseC_eq_comb he.1]
      exact ⟨a, .I a, he.2⟩
    | _ => simp [eraseC] at he
  | J _ _ _ _ hb => cases hb
  | appL a hs ih =>
    cases t with
    | c2' => simp [eraseC] at he; rw [← he.1] at hs; exact (bstep_not_cSB _ hs).elim
    | cSB' => simp [eraseC] at he; rw [← he.1] at hs; cases hs
    | app tf ta =>
      simp [eraseC] at he
      obtain ⟨tf', htf', ef'⟩ := ih he.1
      exact ⟨tf' ⋆ ta, .appL ta htf', by simp [eraseC, ef', he.2]⟩
    | _ => simp [eraseC] at he
  | appR f hs ih =>
    cases t with
    | c2' => simp [eraseC] at he; rw [← he.2] at hs; cases hs
    | cSB' => simp [eraseC] at he; rw [← he.2] at hs; cases hs
    | app tf ta =>
      simp [eraseC] at he
      obtain ⟨ta', hta', ea'⟩ := ih he.2
      exact ⟨tf ⋆ ta', .appR tf hta', by simp [eraseC, he.1, ea']⟩
    | _ => simp [eraseC] at he

theorem bsteps_lift {t : CTerm} {u : BTerm} (h : BSteps basisSBWI (eraseC t) u) :
    ∃ t', CSteps t t' ∧ eraseC t' = u := by
  generalize he : eraseC t = e at h
  induction h generalizing t with
  | refl _ => exact ⟨t, .refl t, he⟩
  | step hs _ ih =>
    rw [← he] at hs
    obtain ⟨t₁, h1, e1⟩ := bstep_lift hs
    obtain ⟨t₂, h2, e2⟩ := ih e1
    exact ⟨t₂, .step h1 h2, e2⟩

/-- Number of colored Church-spine boxes (`c2'` and `cSB'`) in a `CTerm`. -/
def sbCount : CTerm → Nat
  | .c2' => 1
  | .cSB' => 1
  | .comb _ => 0
  | .var _ => 0
  | .app f a => sbCount f + sbCount a

/-- Number of occurrences of free variable `v` in a `CTerm`. -/
def varCountC (v : Nat) : CTerm → Nat
  | .var n => if n.beq v then 1 else 0
  | .app f a => varCountC v f + varCountC v a
  | _ => 0

theorem sbCount_liftC : ∀ t : BTerm, sbCount (liftC t) = 0
  | .comb _ => rfl
  | .var _ => rfl
  | .app f a => by simp [liftC, sbCount, sbCount_liftC f, sbCount_liftC a]

theorem varCountC_liftC (v : Nat) : ∀ t : BTerm, varCountC v (liftC t) = varCount v t
  | .comb _ => rfl
  | .var n => by unfold liftC varCountC varCount; cases n.beq v <;> rfl
  | .app f a => by simp [liftC, varCountC, varCount, varCountC_liftC v f, varCountC_liftC v a]

theorem sbCount_churchC : ∀ m : Nat, sbCount (churchC m) = m + 1
  | 0 => rfl
  | m + 1 => by simp [churchC, sbCount, sbCount_churchC m]; omega

theorem varCountC_churchC (v : Nat) : ∀ m : Nat, varCountC v (churchC m) = 0
  | 0 => rfl
  | m + 1 => by simp [churchC, varCountC, varCountC_churchC v m]

theorem varCountC_eraseC_eq (v : Nat) : ∀ t : CTerm, varCount v (eraseC t) = varCountC v t
  | .comb _ => rfl
  | .c2' => rfl
  | .cSB' => rfl
  | .var n => by unfold eraseC varCountC varCount; cases n.beq v <;> rfl
  | .app f a => by simp [eraseC, varCount, varCountC, varCountC_eraseC_eq v f, varCountC_eraseC_eq v a]

theorem sbCount_eq_zero_of_eraseC_iterApp : ∀ (k : Nat) {t : CTerm},
    eraseC t = iterApp k vx vy → sbCount t = 0 := by
  intro k
  induction k with
  | zero =>
    intro t h
    cases t <;> simp [eraseC, iterApp] at h
    rfl
  | succ k ih =>
    intro t h
    cases t with
    | app f a =>
      simp [eraseC, iterApp] at h
      have hf : sbCount f = 0 := by
        cases f <;> simp [eraseC] at h
        rfl
      exact by simp [sbCount, hf, ih h.2]
    | _ => simp [eraseC, iterApp] at h

/-- Active tag predicate: contains a colored box (`c2'`/`cSB'`), `vx`, or `vy`. -/
def hasActiveC (t : CTerm) : Prop :=
  1 ≤ sbCount t ∨ 1 ≤ varCountC 0 t ∨ 1 ≤ varCountC 1 t

/-- Total weight `sbCount t + varCountC 0 t + varCountC 1 t`. -/
def weightC (t : CTerm) : Nat := sbCount t + varCountC 0 t + varCountC 1 t

theorem weightC_pos_of_hasActiveC {t : CTerm} (h : hasActiveC t) : 1 ≤ weightC t := by
  unfold weightC; rcases h with h1 | h2 | h3 <;> omega

/-- `NoClosedRightOfSB t`: in every subterm `p ⋆ q`, if `1 ≤ sbCount p`, then `hasActiveC q`. -/
def NoClosedRightOfSB : CTerm → Prop
  | .app p q => NoClosedRightOfSB p ∧ NoClosedRightOfSB q ∧ (1 ≤ sbCount p → hasActiveC q)
  | _ => True

theorem noClosedRightOfSB_of_zero : ∀ {t : CTerm}, sbCount t = 0 → NoClosedRightOfSB t
  | .comb _, _ => trivial
  | .c2', h => by simp [sbCount] at h
  | .cSB', h => by simp [sbCount] at h
  | .var _, _ => trivial
  | .app _ _, h => by
    simp only [sbCount] at h
    exact ⟨noClosedRightOfSB_of_zero (by omega), noClosedRightOfSB_of_zero (by omega),
      fun h1 => by exfalso; omega⟩

theorem noClosedRightOfSB_churchC : ∀ m : Nat, NoClosedRightOfSB (churchC m)
  | 0 => trivial
  | m + 1 =>
      ⟨trivial, noClosedRightOfSB_churchC m, fun _ => .inl (by rw [sbCount_churchC]; omega)⟩

theorem cstep_varCountC_mono (v : Nat) {t u : CTerm} (h : CStep t u) :
    varCountC v t ≤ varCountC v u := by
  induction h with
  | S _ _ _ => simp only [varCountC]; omega
  | B _ _ _ => simp only [varCountC]; omega
  | W _ _ => simp only [varCountC]; omega
  | I _ => simp only [varCountC]; omega
  | C2 _ => simp only [varCountC]; omega
  | CSB _ _ => simp only [varCountC]; omega
  | appL _ _ ih => simp only [varCountC]; omega
  | appR _ _ ih => simp only [varCountC]; omega

/-- `CStep` preserves `hasActiveC` and `NoClosedRightOfSB`, and is non-decreasing on `weightC`. -/
theorem cstep_preserves {t u : CTerm} (h : CStep t u) (hnc : NoClosedRightOfSB t) :
    NoClosedRightOfSB u ∧ (hasActiveC t → hasActiveC u) ∧ weightC t ≤ weightC u := by
  induction h with
  | S x y z =>
    rcases hnc with ⟨⟨⟨_, hx, _⟩, hy, hxy⟩, hz, hxyz⟩
    have ha_imp : hasActiveC (.comb .S ⋆ x ⋆ y ⋆ z) → hasActiveC ((x ⋆ z) ⋆ (y ⋆ z)) := by
      intro ha; unfold hasActiveC at ha ⊢; simp only [sbCount, varCountC] at ha ⊢
      rcases ha with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    refine ⟨⟨⟨hx, hz, fun hsx => hxyz (by simp [sbCount]; omega)⟩,
             ⟨hy, hz, fun hsy => hxyz (by simp [sbCount]; omega)⟩,
             fun hsxz => ?_⟩, ha_imp, ?_⟩
    · simp only [sbCount] at hsxz
      rcases Nat.lt_or_ge 0 (sbCount x) with hx1 | hx0
      · have hy_act : hasActiveC y := hxy (by simp [sbCount]; omega)
        unfold hasActiveC at hy_act ⊢; simp only [sbCount, varCountC]
        rcases hy_act with h1 | h2 | h3
        · exact .inl (by omega)
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))
      · exact .inl (by simp [sbCount]; omega)
    · unfold weightC; simp only [sbCount, varCountC]; omega
  | B x y z =>
    rcases hnc with ⟨⟨⟨_, hx, _⟩, hy, hxy⟩, hz, hxyz⟩
    have ha_imp : hasActiveC (.comb .B ⋆ x ⋆ y ⋆ z) → hasActiveC (x ⋆ (y ⋆ z)) := by
      intro ha; unfold hasActiveC at ha ⊢; simp only [sbCount, varCountC] at ha ⊢
      rcases ha with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    refine ⟨⟨hx, ⟨hy, hz, fun hsy => hxyz (by simp [sbCount]; omega)⟩, fun hsx => ?_⟩, ha_imp, ?_⟩
    · have hy_act : hasActiveC y := hxy (by simp [sbCount]; omega)
      unfold hasActiveC at hy_act ⊢; simp only [sbCount, varCountC]
      rcases hy_act with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    · unfold weightC; simp only [sbCount, varCountC]; omega
  | W x y =>
    rcases hnc with ⟨⟨_, hx, _⟩, hy, hxy⟩
    have ha_imp : hasActiveC (.comb .W ⋆ x ⋆ y) → hasActiveC ((x ⋆ y) ⋆ y) := by
      intro ha; unfold hasActiveC at ha ⊢; simp only [sbCount, varCountC] at ha ⊢
      rcases ha with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    refine ⟨⟨⟨hx, hy, fun hsx => hxy (by simp [sbCount]; omega)⟩, hy, fun hsxy => ?_⟩, ha_imp, ?_⟩
    · simp only [sbCount] at hsxy
      rcases Nat.lt_or_ge 0 (sbCount x) with hx1 | hx0
      · exact hxy (by simp [sbCount]; omega)
      · exact .inl (by omega)
    · unfold weightC; simp only [sbCount, varCountC]; omega
  | I x =>
    rcases hnc with ⟨_, hx, _⟩
    have ha_imp : hasActiveC (.comb .I ⋆ x) → hasActiveC x := by
      intro ha; unfold hasActiveC at ha ⊢; simp only [sbCount, varCountC, Nat.zero_add] at ha ⊢
      exact ha
    exact ⟨hx, ha_imp, by unfold weightC; simp only [sbCount, varCountC]; omega⟩
  | C2 g =>
    rcases hnc with ⟨_, hg, h2g⟩
    have hg_act : hasActiveC g := h2g (by simp [sbCount])
    have hg_pos : 1 ≤ weightC g := weightC_pos_of_hasActiveC hg_act
    have hnc_out : NoClosedRightOfSB ((.comb .B ⋆ g) ⋆ (.comb .I ⋆ g)) := by
      refine ⟨⟨trivial, hg, fun h => by simp [sbCount] at h⟩,
              ⟨trivial, hg, fun h => by simp [sbCount] at h⟩, fun hsb => ?_⟩
      simp only [sbCount] at hsb
      exact .inl (by simp [sbCount]; omega)
    have ha_out : hasActiveC ((.comb .B ⋆ g) ⋆ (.comb .I ⋆ g)) := by
      unfold hasActiveC at hg_act ⊢; simp only [sbCount, varCountC]
      rcases hg_act with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    refine ⟨hnc_out, fun _ => ha_out, ?_⟩
    unfold weightC at hg_pos ⊢; simp only [sbCount, varCountC]; omega
  | CSB r g =>
    rcases hnc with ⟨⟨_, hr, _⟩, hg, hrg⟩
    have hg_act : hasActiveC g := hrg (by simp [sbCount])
    have hg_pos : 1 ≤ weightC g := weightC_pos_of_hasActiveC hg_act
    have hnc_out : NoClosedRightOfSB ((.comb .B ⋆ g) ⋆ (r ⋆ g)) := by
      refine ⟨⟨trivial, hg, fun h => by simp [sbCount] at h⟩,
              ⟨hr, hg, fun _ => hg_act⟩, fun hsb => ?_⟩
      simp only [sbCount] at hsb
      exact .inl (by simp [sbCount]; omega)
    have ha_out : hasActiveC ((.comb .B ⋆ g) ⋆ (r ⋆ g)) := by
      unfold hasActiveC at hg_act ⊢; simp only [sbCount, varCountC]
      rcases hg_act with h1 | h2 | h3
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    refine ⟨hnc_out, fun _ => ha_out, ?_⟩
    unfold weightC at hg_pos ⊢; simp only [sbCount, varCountC]; omega
  | @appL f f' a hs ih =>
    rcases hnc with ⟨hf, ha, hfa⟩
    obtain ⟨hf', hact_f, hw_f⟩ := ih hf
    have hfa' : 1 ≤ sbCount f' → hasActiveC a := by
      intro hsb
      have hzero : ∀ {p q : CTerm}, CStep p q → sbCount p = 0 → sbCount q = 0 := by
        intro p q hpq
        induction hpq with
        | S _ _ _ => simp [sbCount]; intro hx hy hz; exact ⟨⟨hx, hz⟩, hy, hz⟩
        | B _ _ _ => simp [sbCount]; intro hx hy hz; exact ⟨hx, hy, hz⟩
        | W _ _ => simp [sbCount]
        | I _ => simp [sbCount]
        | C2 _ => simp [sbCount]
        | CSB _ _ => simp [sbCount]
        | appL _ _ ih1 => simp [sbCount]; intro h1 h2; exact ⟨ih1 h1, h2⟩
        | appR _ _ ih1 => simp [sbCount]; intro h1 h2; exact ⟨h1, ih1 h2⟩
      rcases Nat.eq_zero_or_pos (sbCount f) with hf0 | hfpos
      · exfalso; have := hzero hs hf0; omega
      · exact hfa hfpos
    have hact_all : hasActiveC (f ⋆ a) → hasActiveC (f' ⋆ a) := by
      intro hact
      unfold hasActiveC at hact ⊢
      simp only [sbCount, varCountC] at hact ⊢
      rcases hact with h1 | h2 | h3
      · rcases Nat.lt_or_ge 0 (sbCount a) with ha1 | ha0
        · exact .inl (by omega)
        · have hf_act : hasActiveC f' := hact_f (.inl (by omega))
          unfold hasActiveC at hf_act
          rcases hf_act with k1 | k2 | k3
          · exact .inl (by omega)
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
      · rcases Nat.lt_or_ge 0 (varCountC 0 a) with ha1 | ha0
        · exact .inr (.inl (by omega))
        · have := cstep_varCountC_mono 0 hs; exact .inr (.inl (by omega))
      · rcases Nat.lt_or_ge 0 (varCountC 1 a) with ha1 | ha0
        · exact .inr (.inr (by omega))
        · have := cstep_varCountC_mono 1 hs; exact .inr (.inr (by omega))
    refine ⟨⟨hf', ha, hfa'⟩, hact_all, ?_⟩
    unfold weightC at hw_f ⊢; simp only [sbCount, varCountC]; omega
  | @appR f a a' hs ih =>
    rcases hnc with ⟨hf, ha, hfa⟩
    obtain ⟨ha', hact_a, hw_a⟩ := ih ha
    have hact_all : hasActiveC (f ⋆ a) → hasActiveC (f ⋆ a') := by
      intro hact
      unfold hasActiveC at hact ⊢
      simp only [sbCount, varCountC] at hact ⊢
      rcases hact with h1 | h2 | h3
      · rcases Nat.lt_or_ge 0 (sbCount f) with hf1 | hf0
        · exact .inl (by omega)
        · have ha_act : hasActiveC a' := hact_a (.inl (by omega))
          unfold hasActiveC at ha_act
          rcases ha_act with k1 | k2 | k3
          · exact .inl (by omega)
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
      · rcases Nat.lt_or_ge 0 (varCountC 0 f) with hf1 | hf0
        · exact .inr (.inl (by omega))
        · have := cstep_varCountC_mono 0 hs; exact .inr (.inl (by omega))
      · rcases Nat.lt_or_ge 0 (varCountC 1 f) with hf1 | hf0
        · exact .inr (.inr (by omega))
        · have := cstep_varCountC_mono 1 hs; exact .inr (.inr (by omega))
    refine ⟨⟨hf, ha', fun hsf => hact_a (hfa hsf)⟩, hact_all, ?_⟩
    unfold weightC at hw_a ⊢; simp only [sbCount, varCountC]; omega

theorem csteps_weight_mono {t u : CTerm} (h : CSteps t u) (hnc : NoClosedRightOfSB t) :
    weightC t ≤ weightC u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    obtain ⟨hnc', _, hw⟩ := cstep_preserves hs hnc
    exact Nat.le_trans hw (ih hnc')

/-- **Concrete `{S, B, W, I}` Church-Function Lower Bound (`sbwi_concrete_church_lower_bound`)**:
for EVERY term `F : BTerm` (closed or open!), EVERY concrete Church numeral `churchSBI n` (`c_{n+1}`),
and EVERY `k : Nat`, if `BSteps basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)`, then
**`n + 1 ≤ k`**! -/
theorem sbwi_concrete_church_lower_bound (F : BTerm) (n k : Nat)
    (hred : BSteps basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)) :
    n + 1 ≤ k := by
  cases n with
  | zero =>
    -- n = 0 (c_1 = cI): non-erasing varCount 0 monotonicity gives 1 ≤ k directly!
    have hmono : varCount 0 (F ⋄ churchSBI 0 ⋄ vx ⋄ vy) ≤ varCount 0 (iterApp k vx vy) :=
      varCount_mono 0 hred
    rw [varCount_iterApp_0] at hmono
    simp only [varCount] at hmono
    omega
  | succ m =>
    let t₀ : CTerm := liftC F ⋆ churchC m ⋆ .var 0 ⋆ .var 1
    have he₀ : eraseC t₀ = F ⋄ churchSBI (m + 1) ⋄ vx ⋄ vy := by
      simp [t₀, eraseC, eraseC_liftC, eraseC_churchC]
    rw [← he₀] at hred
    obtain ⟨t₁, hcs, he₁⟩ := bsteps_lift hred
    have hnc₀ : NoClosedRightOfSB t₀ := by
      refine ⟨⟨⟨noClosedRightOfSB_of_zero (sbCount_liftC F), noClosedRightOfSB_churchC m,
                fun h => by rw [sbCount_liftC] at h; exfalso; omega⟩,
               trivial, fun _ => .inr (.inl (by simp [varCountC]))⟩,
              trivial, fun _ => .inr (.inr (by simp [varCountC]))⟩
    have hw := csteps_weight_mono hcs hnc₀
    have hsb₁ : sbCount t₁ = 0 := sbCount_eq_zero_of_eraseC_iterApp k he₁
    have hv0₁ : varCountC 0 t₁ = k := by
      rw [← varCountC_eraseC_eq 0 t₁, he₁, varCount_iterApp_0]
    have hv1₁ : varCountC 1 t₁ = 1 := by
      rw [← varCountC_eraseC_eq 1 t₁, he₁]
      have h1 : ∀ j, varCount 1 (iterApp j vx vy) = 1 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => simp [iterApp, varCount, ih]
      exact h1 k
    have hsb₀ : sbCount t₀ = m + 1 := by
      simp [t₀, sbCount, sbCount_liftC, sbCount_churchC]
    have hv0₀ : varCountC 0 t₀ = varCount 0 F + 1 := by
      simp [t₀, varCountC, varCountC_liftC, varCountC_churchC]
    have hv1₀ : varCountC 1 t₀ = varCount 1 F + 1 := by
      simp [t₀, varCountC, varCountC_liftC, varCountC_churchC]
    unfold weightC at hw
    rw [hsb₀, hv0₀, hv1₀, hsb₁, hv0₁, hv1₁] at hw
    omega

/-- **Full-Conversion Concrete `{S, B, W, I}` Church-Function Lower Bound (`sbwi_bconv_church_lower_bound`)**:
for EVERY term `F : BTerm`, EVERY concrete Church numeral `churchSBI n` (`c_{n+1}`),
and EVERY `k : Nat`, if **`BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)`**, then
**`n + 1 ≤ k`**! -/
theorem sbwi_bconv_church_lower_bound (F : BTerm) (n k : Nat)
    (hconv : BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)) :
    n + 1 ≤ k :=
  sbwi_concrete_church_lower_bound F n k (sbwi_bconv_to_nf hconv (iterApp_vars_nf k))

/-- **No Concrete Church Predecessor in `{S, B, W, I}` Under Full `BConv` (`no_pred_bconv_SBWI`)**:
no term `F : BTerm` maps `churchSBI (n + 1)` (`c_{n+2}`) to `iterApp (n + 1) vx vy` (`c_{n+1}`)
under `BConv basisSBWI`. -/
theorem no_pred_bconv_SBWI :
    ¬ ∃ F : BTerm,
      ∀ n : Nat, BConv basisSBWI (F ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy) := by
  rintro ⟨F, hpred⟩
  have h := sbwi_bconv_church_lower_bound F 1 1 (hpred 0)
  omega

/-- **No Concrete Bounded Test / Branching in `{S, B, W, I}` Under Full `BConv` (`no_bounded_test_bconv_SBWI`)**:
no term `F : BTerm` maps all concrete Church numerals `churchSBI n` into `{c₁, ..., c_B}`
under `BConv basisSBWI` (ruling out `isOne`, `parity`, `mod d`, constant maps, and bounded dispatch). -/
theorem no_bounded_test_bconv_SBWI (B : Nat) :
    ¬ ∃ F : BTerm,
      ∀ n : Nat, ∃ k, k ≤ B ∧ BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) := by
  rintro ⟨F, htest⟩
  obtain ⟨k, hkB, hconv⟩ := htest B
  have h := sbwi_bconv_church_lower_bound F B k hconv
  omega

/-- **No Sublinear Value Anywhere in `{S, B, W, I}` Under Full `BConv`**:
for any `n, k` with `k < n + 1`, no term `F : BTerm` maps `churchSBI n` to `c_k` under `BConv basisSBWI`. -/
theorem no_sublinear_bconv_SBWI (F : BTerm) {n k : Nat}
    (hlt : k < n + 1) :
    ¬ BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) :=
  fun hc => by have := sbwi_bconv_church_lower_bound F n k hc; omega

end ConcreteLowerBound

/-! ## Part 3: Sharpness — Fast-Growing Positive Arithmetic Strictly Inside `{S, B, I}` (NO `C`, NO `W`) -/

section FastGrowingSBI

theorem iterApp_add (a b : Nat) (f x : BTerm) :
    iterApp a f (iterApp b f x) = iterApp (a + b) f x := by
  induction a with
  | zero => simp [iterApp]
  | succ a ih => simp [iterApp, ih, Nat.succ_add]

theorem bsteps_iterApp_arg {bs : Basis} (k : Nat) (f : BTerm) {x y : BTerm}
    (h : BSteps bs x y) : BSteps bs (iterApp k f x) (iterApp k f y) := by
  induction k with
  | zero => exact h
  | succ k ih => exact BSteps.appR f ih

theorem bsteps_iterApp_mul {bs : Basis} (k M : Nat) (hfn f : BTerm)
    (hstep : ∀ y, BSteps bs (hfn ⋄ y) (iterApp M f y)) (x : BTerm) :
    BSteps bs (iterApp k hfn x) (iterApp (k * M) f x) := by
  induction k generalizing x with
  | zero => simp [iterApp]; exact .refl x
  | succ k ih =>
    have h1 : BSteps bs (hfn ⋄ iterApp k hfn x) (iterApp M f (iterApp k hfn x)) :=
      hstep (iterApp k hfn x)
    have h2 : BSteps bs (iterApp M f (iterApp k hfn x)) (iterApp M f (iterApp (k * M) f x)) :=
      bsteps_iterApp_arg M f (ih x)
    rw [iterApp_add, show M + k * M = (k + 1) * M by rw [Nat.succ_mul, Nat.add_comm]] at h2
    exact h1.trans h2

theorem iterApp_churchSBI (n : Nat) : ∀ (m : Nat) (f x : BTerm),
    BSteps basisSBI (iterApp m (churchSBI n) f ⋄ x) (iterApp ((n + 1) ^ m) f x)
  | 0, f, x => by simp [iterApp, Nat.pow_zero]; exact .refl _
  | m + 1, f, x => by
    have h1 : BSteps basisSBI (churchSBI n ⋄ iterApp m (churchSBI n) f ⋄ x)
        (iterApp (n + 1) (iterApp m (churchSBI n) f) x) :=
      churchSBI_spec n (iterApp m (churchSBI n) f) x
    have h2 : BSteps basisSBI (iterApp (n + 1) (iterApp m (churchSBI n) f) x)
        (iterApp ((n + 1) * (n + 1) ^ m) f x) :=
      bsteps_iterApp_mul (n + 1) ((n + 1) ^ m) (iterApp m (churchSBI n) f) f
        (fun y => iterApp_churchSBI n m f y) x
    rw [show (n + 1) * (n + 1) ^ m = (n + 1) ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at h2
    exact h1.trans h2

/-- **Exponentiation Strictly Inside `{S, B, I}` (`exp_sbi_spec`)**:
`churchSBI m ⋄ churchSBI n ⋄ f ⋄ x →*_{SBI} f^{(n+1)^(m+1)} x` (exponentiation `n^m` is `I`!). -/
theorem exp_sbi_spec (m n : Nat) (f x : BTerm) :
    BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (m + 1)) f x) :=
  (BSteps.appL x (churchSBI_spec m (churchSBI n) f)).trans (iterApp_churchSBI n (m + 1) f x)

/-- Self-exponentiation `n ↦ n^n` inside `{S, B, I}`: `powSelf_sbi := cS ⋄ cI ⋄ cI` (`M`). -/
def powSelf_sbi : BTerm := cS ⋄ cI ⋄ cI

theorem powSelf_sbi_inBasis : InBasis basisSBI powSelf_sbi := ⟨⟨rfl, rfl⟩, rfl⟩

/-- **`n ↦ n^n` Strictly Inside `{S, B, I}` (`powSelf_sbi_spec`)**:
`powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x →*_{SBI} f^{(n+1)^(n+1)} x`. -/
theorem powSelf_sbi_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBI (powSelf_sbi ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (n + 1)) f x) := by
  have hM : BSteps basisSBI (powSelf_sbi ⋄ churchSBI n) (churchSBI n ⋄ churchSBI n) :=
    .step (.S cI cI (churchSBI n) rfl)
      (.step (.appL (cI ⋄ churchSBI n) (.I (churchSBI n) rfl))
        (.step (.appR (churchSBI n) (.I (churchSBI n) rfl)) (.refl _)))
  exact (BSteps.appL x (BSteps.appL f hM)).trans (exp_sbi_spec n n f x)

/-- Super-exponential hyper-tower `tower2 0 = 2`, `tower2 (k + 1) = (tower2 k) ^ (tower2 k)`
(`2, 4, 256, 256^256, ...`). -/
def tower2 : Nat → Nat
  | 0 => 2
  | k + 1 => tower2 k ^ tower2 k

theorem tower2_pos : ∀ k : Nat, 1 ≤ tower2 k
  | 0 => by decide
  | k + 1 => by
    have hk := tower2_pos k
    show 1 ≤ tower2 k ^ tower2 k
    exact Nat.one_le_pow _ _ hk

theorem churchSBI_powSelf_step (t : BTerm) (N : Nat)
    (ht : ∀ f x, BSteps basisSBI (t ⋄ f ⋄ x) (iterApp N f x)) :
    ∀ f x, BSteps basisSBI ((powSelf_sbi ⋄ t) ⋄ f ⋄ x) (iterApp (N ^ N) f x) := by
  intro f x
  have hM : BSteps basisSBI (powSelf_sbi ⋄ t) (t ⋄ t) :=
    .step (.S cI cI t rfl)
      (.step (.appL (cI ⋄ t) (.I t rfl))
        (.step (.appR t (.I t rfl)) (.refl _)))
  have h1 : BSteps basisSBI ((powSelf_sbi ⋄ t) ⋄ f ⋄ x) (iterApp N t f ⋄ x) :=
    (BSteps.appL x (BSteps.appL f hM)).trans (BSteps.appL x (ht t f))
  have h2 : ∀ j (g y : BTerm), BSteps basisSBI (iterApp j t g ⋄ y) (iterApp (N ^ j) g y) := by
    intro j
    induction j with
    | zero => intro g y; simp [iterApp, Nat.pow_zero]; exact .refl _
    | succ j ih =>
      intro g y
      have ha : BSteps basisSBI (t ⋄ iterApp j t g ⋄ y) (iterApp N (iterApp j t g) y) :=
        ht (iterApp j t g) y
      have hb : BSteps basisSBI (iterApp N (iterApp j t g) y) (iterApp (N * N ^ j) g y) :=
        bsteps_iterApp_mul N (N ^ j) (iterApp j t g) g (fun z => ih g z) y
      rw [show N * N ^ j = N ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at hb
      exact ha.trans hb
  exact h1.trans (h2 N f x)

/-- **Super-Exponential Hyper-Tower Strictly Inside `{S, B, I}` (`tower2_sbi_spec`)**:
`churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1` computes `tower2 (m + 1)` (`4, 256, 256^256, ...`)
strictly inside `{S, B, I}` (NO `C`, NO `W`)! -/
theorem tower2_sbi_spec (m : Nat) (f x : BTerm) :
    BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1 ⋄ f ⋄ x)
      (iterApp (tower2 (m + 1)) f x) := by
  have h1 : BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1)
      (iterApp (m + 1) powSelf_sbi (churchSBI 1)) :=
    churchSBI_spec m powSelf_sbi (churchSBI 1)
  have h2 : ∀ k g y, BSteps basisSBI (iterApp k powSelf_sbi (churchSBI 1) ⋄ g ⋄ y)
      (iterApp (tower2 k) g y) := by
    intro k
    induction k with
    | zero => exact fun g y => churchSBI_spec 1 g y
    | succ k ih => exact churchSBI_powSelf_step _ (tower2 k) ih
  exact (BSteps.appL x (BSteps.appL f h1)).trans (h2 (m + 1) f x)

end FastGrowingSBI

/-! ## Summary Theorem -/

/-- **SI6 Summary — Exact Computational Portrait of `{S, B, W, I}`**:
1. **Concrete Full-Conversion Lower Bound**: EVERY term `F : BTerm` (closed or open!) satisfies
   `BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) → n + 1 ≤ k`, ruling out
   concrete Church `pred`, `isOne`, `parity`, and all bounded tests under full `BConv basisSBWI`.
2. **Positive Fast-Growing Sharpness**: even strictly weaker `{S, B, I}` (without `W` or `C`)
   already computes exponentiation `n^m` and super-exponential hyper-towers `tower2 (m + 1)`. -/
theorem si6_summary :
    (∀ F n k,
      BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy) → n + 1 ≤ k) ∧
    (¬ ∃ F,
      ∀ n, BConv basisSBWI (F ⋄ churchSBI (n + 1) ⋄ vx ⋄ vy) (iterApp (n + 1) vx vy)) ∧
    (∀ B, ¬ ∃ F,
      ∀ n, ∃ k, k ≤ B ∧ BConv basisSBWI (F ⋄ churchSBI n ⋄ vx ⋄ vy) (iterApp k vx vy)) ∧
    (∀ m n f x, BSteps basisSBI (churchSBI m ⋄ churchSBI n ⋄ f ⋄ x)
      (iterApp ((n + 1) ^ (m + 1)) f x)) ∧
    (∀ m f x, BSteps basisSBI (churchSBI m ⋄ powSelf_sbi ⋄ churchSBI 1 ⋄ f ⋄ x)
      (iterApp (tower2 (m + 1)) f x)) :=
  ⟨sbwi_bconv_church_lower_bound,
   no_pred_bconv_SBWI,
   no_bounded_test_bconv_SBWI,
   exp_sbi_spec,
   tower2_sbi_spec⟩

end SI6Power
