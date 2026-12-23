import Ski.NcfpPlain
import Ski.NcfpXplus
import Ski.NcfpC
import Ski.BExp
open Term

/-!
# Pointwise fixed points in closed pure S (`f ⬝ t =_β t`, Open Question A6)

This module attacks Open Question A6: whether any closed pure-`S` term `f` has a pointwise fixed
point `t` (`Conv.Convertible (f ⬝ t) t`).

Using S1's 38-block conversion invariant `HnfS.fold` (`Ncfp.fold_conv`), the right-multiplication
graph `b ↦ β a b`, `Ncfp`'s last-frame / SS-chain / tail-discipline machinery (`lemma_L`,
`lemma_TD`, `lemma_SS_sz`, `ss_bound`, `no_S_p_p`, `no_SSS_p`, `ncfp_S`, `ncfp_gcomb`,
`ncfp_depth2`), `NcfpXplus.lemma_P3`, and `BExp`'s shape/tower theorems (`shape1`, `shape3`,
`shape6`, `tower_of_fold`), we prove:

1. **Right-multiplication acyclicity (21 of 38 blocks of `t`)**:
   * `no_wrap_conv_of_acyclic`: for all 20 acyclic blocks `fold t` (`0 < rRank (fold t)`),
     no non-empty left-application wrap `Wrap (g ⬝ t) u` is convertible to `t`.
   * `no_wrap_conv_17`: for block `17` (literal towers `S^k (S S)`), no non-empty
     left-application wrap `Wrap (g ⬝ t) u` is convertible to `t`.
   * `no_left_chain_fp`: combining both, 21 of 38 blocks of `t` admit no left-application
     chain fixed point `h₁ ⬝ (h₂ ⬝ ⋯ (h_k ⬝ t)) =_β t` for any closed pure-`S` `hᵢ` (`k ≥ 1`).

2. **Acyclic right-comb / 1-item HNF obstruction (including non-normalizing teeth)**:
   * `no_fp_S_acyclic`: for every closed pure-`S` `x` (normalizing or not) with
     `0 < rRank (fold x)` (20 of 38 blocks), and every closed pure-`S` `t`,
     `¬ Convertible (S ⬝ x ⬝ t) t`.
   * `no_fp_S_tower`: for every literal tower `x = BExp.tower k` (covering `fold x ∈ {1,2,4,8,17}`),
     `¬ Convertible (S ⬝ x ⬝ t) t`.
   * `no_fp_hnf1_norm`: for every closed normalizing `f` with a 1-item HNF `S ⬝ x`,
     `¬ Convertible (f ⬝ t) t`.

3. **Unconditional `S (S t) v` obstruction (arbitrary, possibly hnf-less `v`)**:
   * `no_S_St_v`: for every closed pure-`S` `t` and `v` (normalizing or not, hnf-less or not),
     `¬ Convertible t (S ⬝ (S ⬝ t) ⬝ v)`.
   * Corollary `no_fp_block7`: no `f` of block `7` (`f = S (S S) S`) has a pointwise fixed point.
   * Also `no_fp_block3` (`f = S S S`) and `no_fp_block6` (`f = S S (S S)` or `S S S S`).

4. **Main A6 Block Classification**:
   * `no_fp_of_dead_f_block`: 13 of 38 blocks of `f` (`fold f ∈ {0, 1, 2, 3, 4, 5, 6, 7, 8, 11,
     17, 19, 20}`) have no pointwise fixed point `t` at all (normalizing or not).
   * `no_hnf_fp_of_bot_block`: the 12 bottom-only blocks of `f` (`16, 23, 24, 25, 26, 31, 32, 33,
     34, 35, 36, 37`) have no HNF fixed point (`HasHnf t`).
   * `no_hnfless_fp_of_nonbot_block`: the 26 non-bottom blocks of `f` have no hnf-less fixed
     point (`¬ HasHnf t`).
   * `pointwise_fp_restricts_t`: for **every** closed pure-`S` `f` and `t`, if
     `Convertible (f ⬝ t) t`, then `fold t = 25 ∨ fold t = 31 ∨ fold t = 36`.
     Thus **35 of 38 blocks of `t`** are unconditionally eliminated for full A6.

What remains open (not proved here): `f ⬝ t =_β t` in the 3 surviving `t`-blocks:
* `fold t = 25` with `fold f ∈ {10 (non-normalizing x of block 12), 13}`,
* `fold t = 31` with `fold f ∈ {9, 12, 14, 15, 18, 21, 22, 27, 28, 29, 30}`,
* `fold t = 36` (hnf-less `t`) with `fold f ∈ {16, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 37}`.
-/

namespace PointwiseFixedPoint
open HnfS HeadRec Conv Ncfp BExp

/-! ## Section 1: Right-multiplication rank certificate -/

/-- Rank on the 38 blocks for right-multiplication edges `b ↦ β a b`.
Positive rank identifies the 20 acyclic blocks (`cannot_cycle`); rank 0 identifies the 18
blocks that can participate in a right-multiplication cycle (`can_cycle`). -/
def rRankTable : List Nat :=
  [5, 4, 3, 2, 2, 1, 1, 2, 1, 0, 0, 1, 0, 1, 1, 2, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0,
   0, 0, 0, 1, 0, 1]

/-- The right-multiplication rank of a block. -/
def rRank (b : Nat) : Nat := rRankTable.getD b 0

/-- Finite certificate: every edge `b ↦ β a b` never increases `rRank`, and strictly lowers
`rRank` whenever `0 < rRank b`. -/
def rRankB : Bool :=
  r38.all fun a => r38.all fun b =>
    decide (rRank (β a b) ≤ rRank b) &&
      (!(decide (0 < rRank b)) || decide (rRank (β a b) < rRank b))

theorem rRankB_eq : rRankB = true := by decide +kernel

theorem rRank_le {a b : Nat} (ha : a < 38) (hb : b < 38) : rRank (β a b) ≤ rRank b := by
  have h := rRankB_eq
  simp only [rRankB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact (h a ha b hb).1

theorem rRank_lt {a b : Nat} (ha : a < 38) (hb : b < 38) (hpos : 0 < rRank b) :
    rRank (β a b) < rRank b := by
  have h := rRankB_eq
  simp only [rRankB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact (h a ha b hb).2.resolve_left (fun hn => hn hpos)

/-- Block 17 only reaches block 17 (in the right-multiplication graph) via `a = 0` (`S`);
all other `a` send block 17 into the 17-node SCC, which never returns to block 17. -/
def blk17SCC : List Nat :=
  [9, 10, 12, 18, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36]

def blk17B : Bool :=
  (r38.all fun a => (a == 0 && β a 17 == 17) || (a != 0 && (β a 17 ∈ blk17SCC))) &&
  (blk17SCC.all fun b => r38.all fun a => β a b ∈ blk17SCC) &&
  !(17 ∈ blk17SCC)

theorem blk17B_eq : blk17B = true := by decide +kernel

theorem blk17_step {a : Nat} (ha : a < 38) :
    (a = 0 ∧ β a 17 = 17) ∨ (a ≠ 0 ∧ β a 17 ∈ blk17SCC) := by
  have h := blk17B_eq
  simp only [blk17B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact h.1.1 a ha

theorem blk17SCC_closed {a b : Nat} (ha : a < 38) (hb : b ∈ blk17SCC) :
    β a b ∈ blk17SCC := by
  have h := blk17B_eq
  simp only [blk17B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.1.2 b hb a ha

theorem not_mem_17_scc : 17 ∉ blk17SCC := by decide

/-! ## Section 2: No left-application chain fixed points for 21 of 38 blocks -/

/-- Wrapping a term on the left never increases `rRank (fold ·)`. -/
theorem wrap_rRank_le {G H : Term} (hw : Wrap G H) : PureS H → rRank (fold H) ≤ rRank (fold G) := by
  induction hw with
  | refl => intro _; exact Nat.le_refl _
  | @wrap d H' _ ih =>
    intro hp
    have hd := hp.app_inv.1
    have hH' := hp.app_inv.2
    exact Nat.le_trans (rRank_le (fold_lt hd) (fold_lt hH')) (ih hH')

/-- If `Wrap G H` and `PureS H`, then `PureS G`. -/
theorem wrap_pure {G H : Term} (hw : Wrap G H) : PureS H → PureS G := by
  induction hw with
  | refl => intro h; exact h
  | wrap _ _ ih => intro h; exact ih h.app_inv.2

/-- A non-empty left-application wrap strictly lowers `rRank (fold ·)` on the 20 acyclic blocks. -/
theorem wrap_rRank_lt {g G H : Term} (hw : Wrap (g ⬝ G) H) (hH : PureS H)
    (hpos : 0 < rRank (fold G)) : rRank (fold H) < rRank (fold G) := by
  have h1 := wrap_rRank_le hw hH
  have hp : PureS (g ⬝ G) := wrap_pure hw hH
  have h2 := rRank_lt (fold_lt hp.app_inv.1) (fold_lt hp.app_inv.2) hpos
  exact Nat.lt_of_le_of_lt h1 h2

/-- **No wrap fixed point for the 20 acyclic blocks**: if `0 < rRank (fold t)` then no
non-empty left-application wrap `Wrap (g ⬝ t) u` is convertible to `t`. -/
theorem no_wrap_conv_of_acyclic {t g u : Term} (ht : PureS t) (hu : PureS u)
    (hpos : 0 < rRank (fold t)) (hw : Wrap (g ⬝ t) u) : ¬ Convertible u t := by
  intro hc
  have ef := fold_conv hu ht hc
  have hlt := wrap_rRank_lt hw hu hpos
  rw [ef] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Wrapping a term in `blk17SCC` stays in `blk17SCC`. -/
theorem wrap_blk17SCC {G H : Term} (hw : Wrap G H) :
    PureS H → fold G ∈ blk17SCC → fold H ∈ blk17SCC := by
  induction hw with
  | refl => intro _ h; exact h
  | @wrap d H' _ ih =>
    intro hp hG
    exact blk17SCC_closed (fold_lt hp.app_inv.1) (ih hp.app_inv.2 hG)

/-- Iterated `S` application: `iterS k t = S (S ⋯ (S t))`. -/
def iterS : Nat → Term → Term
  | 0, t => t
  | k + 1, t => S ⬝ iterS k t

/-- A wrap of a block-17 term that stays at block 17 must wrap only by literal `S`. -/
theorem wrap_17_is_iterS {G H : Term} (hw : Wrap G H) :
    PureS H → fold G = 17 → fold H = 17 → ∃ k, H = iterS k G := by
  induction hw with
  | refl => intro _ _ _; exact ⟨0, rfl⟩
  | @wrap d H' hw' ih =>
    intro hp hG hH
    have hd := hp.app_inv.1
    have hH' := hp.app_inv.2
    -- Prove fold H' = 17 (if not, then along hw' some step left 17 into blk17SCC, contradiction).
    have hstep : ∀ {X Y : Term}, Wrap X Y → PureS Y → fold X = 17 →
        fold Y = 17 ∨ fold Y ∈ blk17SCC := by
      intro X Y w
      induction w with
      | refl => intro _ hX; exact .inl hX
      | @wrap e Z _ ihw =>
        intro hZ hX
        rcases ihw hZ.app_inv.2 hX with h17 | hscc
        · rcases blk17_step (fold_lt hZ.app_inv.1) with ⟨_, h1⟩ | ⟨_, h2⟩
          · left; show β (fold e) (fold Z) = 17; rw [h17]; exact h1
          · right; show β (fold e) (fold Z) ∈ blk17SCC; rw [h17]; exact h2
        · right; exact blk17SCC_closed (fold_lt hZ.app_inv.1) hscc
    rcases hstep hw' hH' hG with h17 | hscc
    · rcases blk17_step (fold_lt hd) with ⟨ed, _⟩ | ⟨_, hscc'⟩
      · have eS : d = S := (fold_eq_zero hd).mp ed
        obtain ⟨k, ek⟩ := ih hH' hG h17
        exact ⟨k + 1, by rw [eS, ek]; rfl⟩
      · exfalso
        have : fold (d ⬝ H') ∈ blk17SCC := by
          show β (fold d) (fold H') ∈ blk17SCC; rw [h17]; exact hscc'
        rw [hH] at this
        exact not_mem_17_scc this
    · exfalso
      have : fold (d ⬝ H') ∈ blk17SCC := blk17SCC_closed (fold_lt hd) hscc
      rw [hH] at this
      exact not_mem_17_scc this

theorem iterS_shift : ∀ (k : Nat) (t : Term), iterS k (S ⬝ t) = iterS (k + 1) t
  | 0, _ => rfl
  | k + 1, t => by show S ⬝ iterS k (S ⬝ t) = S ⬝ iterS (k + 1) t; rw [iterS_shift k t]

/-- `S^{k+1} t` is never convertible to `t` (special case of `Ncfp.ncfp_gcomb`). -/
theorem no_iterS_succ_conv (k : Nat) {t : Term} (ht : PureS t) : ¬ Convertible (iterS (k + 1) t) t := by
  have hctx : ∀ m : Nat, ∃ E : Phi.Ctx, GComb E ∧ E ≠ .hole ∧ E.plug t = iterS (m + 1) t := by
    intro m
    induction m with
    | zero => exact ⟨.app .s .hole, .s1 .hole, (by intro h; cases h), rfl⟩
    | succ m ih =>
      obtain ⟨E, hE, _, eE⟩ := ih
      exact ⟨.app .s E, .s1 hE, (by intro h; cases h), by show S ⬝ E.plug t = S ⬝ iterS (m + 1) t; rw [eE]⟩
  intro hc
  obtain ⟨E, hE, hne, eE⟩ := hctx k
  rw [← eE] at hc
  exact ncfp_gcomb ht hE hne hc.symm

/-- **No wrap fixed point for block 17**: if `fold t = 17` then no non-empty left-application
wrap `Wrap (g ⬝ t) u` is convertible to `t`. -/
theorem no_wrap_conv_17 {t g u : Term} (ht : PureS t) (hu : PureS u)
    (h17 : fold t = 17) (hw : Wrap (g ⬝ t) u) : ¬ Convertible u t := by
  intro hc
  have hu17 : fold u = 17 := (fold_conv hu ht hc).trans h17
  have hgt : PureS (g ⬝ t) := wrap_pure hw hu
  rcases blk17_step (fold_lt hgt.app_inv.1) with ⟨eg, _⟩ | ⟨_, hscc⟩
  · have eS : g = S := (fold_eq_zero hgt.app_inv.1).mp eg
    have hgt17 : fold (g ⬝ t) = 17 := by
      show β (fold g) (fold t) = 17; rw [eg, h17]; rfl
    obtain ⟨k, ek⟩ := wrap_17_is_iterS hw hu hgt17 hu17
    rw [eS, iterS_shift k t] at ek
    rw [ek] at hc
    exact no_iterS_succ_conv k ht hc
  · have h1 : fold (g ⬝ t) ∈ blk17SCC := by
      show β (fold g) (fold t) ∈ blk17SCC; rw [h17]; exact hscc
    have h2 : fold u ∈ blk17SCC := wrap_blk17SCC hw hu h1
    rw [hu17] at h2
    exact not_mem_17_scc h2

/-- **21 of 38 blocks of `t` admit no left-application chain fixed point** `Wrap (g ⬝ t) u =_β t`
(covering all 20 acyclic blocks plus block 17). -/
theorem no_left_chain_fp {t g u : Term} (ht : PureS t) (hu : PureS u)
    (hb : 0 < rRank (fold t) ∨ fold t = 17) (hw : Wrap (g ⬝ t) u) : ¬ Convertible u t := by
  rcases hb with hpos | h17
  · exact no_wrap_conv_of_acyclic ht hu hpos hw
  · exact no_wrap_conv_17 ht hu h17 hw

/-! ## Section 3: Acyclic right-comb / 1-item HNF obstruction (non-normalizing teeth allowed) -/

/-- Strengthened `Ncfp.link`: in a head run `y ⬝ a ↠ S ⬝ S ⬝ y' ⬝ a'`, either `a' = a` and
`y ↠ S ⬝ S ⬝ y'`, or `a'` is a non-empty left-application wrap of `a`. -/
theorem link_wrap {y a y' a' : Term} (hp : PureS (y ⬝ a)) (h : Steps (y ⬝ a) (S ⬝ S ⬝ y' ⬝ a')) :
    (a' = a ∧ Steps y (S ⬝ S ⬝ y')) ∨ ∃ g, PureS g ∧ Wrap (g ⬝ a) a' := by
  rcases split h rfl hp with ⟨e', he, hs⟩ | ⟨f, g, h1, h2⟩
  · injection he with e1 e2
    rw [← e1] at hs
    exact .inl ⟨e2, hs⟩
  · have hfg := steps_pure hp.app_inv.1 h1
    have ha := hp.app_inv.2
    have hg := hfg.app_inv.2
    have hp' : PureS (f ⬝ a ⬝ (g ⬝ a)) :=
      .app (.app hfg.app_inv.1.app_inv.2 ha) (.app hg ha)
    obtain ⟨u', G', e, hw⟩ := last_wrap h2 rfl hp'
    injection e with _ e2
    rw [← e2] at hw
    exact .inr ⟨g, hg, hw⟩

/-- Existence of a non-literal term convertible to `t` when `t =_β S ⬝ x ⬝ t`. -/
theorem nonlit_of_S_fp {x t : Term} (hx : PureS x) (ht : PureS t)
    (hfp : Convertible (S ⬝ x ⬝ t) t) :
    ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t →
      ∃ u₀ x₀ y₀, PureS u₀ ∧ PureS x₀ ∧ PureS y₀ ∧
        Convertible x₀ x ∧ Convertible (y₀ ⬝ x₀) t ∧ Steps u₀ (S ⬝ S ⬝ y₀ ⬝ x₀) := by
  intro n
  induction n with
  | zero =>
    intro u hsz _ _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have h2 : Convertible u (S ⬝ x ⬝ t) := hcu.trans hfp.symm
    obtain ⟨x₀, u₁, hs, hcx, hcu₁⟩ := hnf2_conv hu hx ht h2
    have hpu := steps_pure hu hs
    have hx₀ := hpu.app_inv.1.app_inv.2
    have hu₁ := hpu.app_inv.2
    rcases Decidable.em (u = S ⬝ x₀ ⬝ u₁) with e | ne
    · have hlt : sz u₁ < sz u := by rw [e]; exact sz_arg_lt (S ⬝ x₀) u₁
      exact ih u₁ (by omega) hu₁ hcu₁
    · obtain ⟨y₀, hlast, eu₁⟩ := lemma_L' hu hs ne
      have hpl := steps_pure hu hlast
      have hy₀ := hpl.app_inv.1.app_inv.2
      rw [eu₁] at hcu₁
      exact ⟨u, x₀, y₀, hu, hx₀, hy₀, hcx, hcu₁, hlast⟩

/-- Iterated SS-chain step for `Convertible (S ⬝ x ⬝ t) t` when `x` is in an acyclic block:
neither literal reduction (blocked by `no_S_p_p`) nor wrap growth (blocked by
`no_wrap_conv_of_acyclic`) can occur, so the SS-chain extends forever. -/
theorem sspath_of_S_acyclic {x t : Term} (hx : PureS x) (ht : PureS t)
    (hpos : 0 < rRank (fold x)) (hfp : Convertible (S ⬝ x ⬝ t) t)
    {x₀ y₀ : Term} (hx₀ : PureS x₀) (hy₀ : PureS y₀)
    (hcx₀ : Convertible x₀ x) (hcy₀ : Convertible (y₀ ⬝ x₀) t) :
    ∀ k : Nat, ∃ y, PureS y ∧ SSPath k y₀ y ∧ Convertible (y ⬝ x₀) t := by
  intro k
  induction k with
  | zero => exact ⟨y₀, hy₀, .zero y₀, hcy₀⟩
  | succ k ih =>
    obtain ⟨y, hy, path, hcy⟩ := ih
    have h2 : Convertible (y ⬝ x₀) (S ⬝ x ⬝ t) := hcy.trans hfp.symm
    obtain ⟨x', u', hs, hcx', hcu'⟩ := hnf2_conv (.app hy hx₀) hx ht h2
    have hps := steps_pure (.app hy hx₀) hs
    have hx' := hps.app_inv.1.app_inv.2
    rcases Decidable.em (y ⬝ x₀ = S ⬝ x' ⬝ u') with e | ne
    · -- Literal case: `u' = x₀`, so `x =_β x₀ =_β t`, giving `t =_β S ⬝ t ⬝ t` (`no_S_p_p`).
      injection e with _ e2
      rw [← e2] at hcu'
      have hxt : Convertible x t := hcx₀.symm.trans hcu'
      have hStt : Convertible t (S ⬝ t ⬝ t) := by
        obtain ⟨w, h1, h2⟩ := conv_iff_join.mp hxt
        have hSxt : Convertible (S ⬝ x ⬝ t) (S ⬝ t ⬝ t) :=
          conv_iff_join.mpr ⟨S ⬝ w ⬝ t, WSteps.left t (WSteps.right S h1), WSteps.left t (WSteps.right S h2)⟩
        exact hfp.symm.trans hSxt
      exact absurd hStt (no_S_p_p ht)
    · obtain ⟨y', hlast, eu'⟩ := lemma_L' (.app hy hx₀) hs ne
      have hpl := steps_pure (.app hy hx₀) hlast
      have hy' := hpl.app_inv.1.app_inv.2
      rcases link_wrap (.app hy hx₀) hlast with ⟨ex', hy_step⟩ | ⟨g, _, hw⟩
      · rw [ex'] at eu'
        rw [eu'] at hcu'
        exact ⟨y', hy', path.snoc hy_step, hcu'⟩
      · -- Wrap case: `Wrap (g ⬝ x₀) x'` with `x' =_β x =_β x₀`, impossible for acyclic `fold x`.
        have hpos₀ : 0 < rRank (fold x₀) := by
          rw [fold_conv hx₀ hx hcx₀]; exact hpos
        have hc' : Convertible x' x₀ := hcx'.trans hcx₀.symm
        exact absurd hc' (no_wrap_conv_of_acyclic hx₀ hx' hpos₀ hw)

/-- **Acyclic right-comb fixed-point obstruction**: for every closed pure-`S` `x` (normalizing or
not!) with `0 < rRank (fold x)` (20 of 38 blocks), and every closed pure-`S` `t`,
`¬ Convertible (S ⬝ x ⬝ t) t`. -/
theorem no_fp_S_acyclic {x t : Term} (hx : PureS x) (ht : PureS t)
    (hpos : 0 < rRank (fold x)) : ¬ Convertible (S ⬝ x ⬝ t) t := by
  intro hfp
  obtain ⟨_, x₀, y₀, _, hx₀, hy₀, hcx₀, hcy₀, _⟩ :=
    nonlit_of_S_fp hx ht hfp (sz t) t (Nat.le_refl _) ht (.refl t)
  obtain ⟨y, _, path, _⟩ :=
    sspath_of_S_acyclic hx ht hpos hfp hx₀ hy₀ hcx₀ hcy₀ (2 * sz y₀ + 1)
  have hb := ss_bound (sz y₀) y₀ (Nat.le_refl _) hy₀ (2 * sz y₀ + 1) y path
  omega

/-- Every literal tower `BExp.tower k` is a normal form (hence normalizing). -/
theorem tower_nf : ∀ k : Nat, Normal (tower k)
  | 0 => by
    intro u s
    cases s with
    | left _ s' => cases s'
    | right _ s' => cases s'
  | k + 1 => by
    intro u s
    cases s with
    | left _ s' => cases s'
    | right _ s' => exact tower_nf k _ s'

theorem tower_normalizing (k : Nat) : Normalizing (tower k) :=
  ⟨tower k, .refl _, tower_nf k⟩

/-- **Normalizing 1-item HNF obstruction**: no normalizing `x` satisfies `S ⬝ x ⬝ t =_β t`. -/
theorem no_fp_S_norm {x t : Term} (hx : PureS x) (hnx : Normalizing x) (ht : PureS t) :
    ¬ Convertible (S ⬝ x ⬝ t) t := by
  intro hfp
  have hE : GComb (.app (.app .s (Tower.ofTerm x)) .hole) :=
    .s2 hx hnx .hole
  have hne : (.app (.app .s (Tower.ofTerm x)) .hole : Phi.Ctx) ≠ .hole := by
    intro h; cases h
  have eplug : (.app (.app .s (Tower.ofTerm x)) .hole : Phi.Ctx).plug t = S ⬝ x ⬝ t := by
    show S ⬝ (Tower.ofTerm x).plug t ⬝ t = S ⬝ x ⬝ t
    rw [Tower.plug_ofTerm hx t]
  rw [← eplug] at hfp
  exact ncfp_gcomb ht hE hne hfp.symm

/-- No literal tower `x = BExp.tower k` satisfies `S ⬝ x ⬝ t =_β t`. -/
theorem no_fp_S_tower (k : Nat) {t : Term} (ht : PureS t) :
    ¬ Convertible (S ⬝ tower k ⬝ t) t :=
  no_fp_S_norm (tower_pure k) (tower_normalizing k) ht

/-- No normalizing closed pure-`S` `f` with a 1-item HNF `S ⬝ x` has a pointwise fixed point `t`. -/
theorem no_fp_hnf1_norm {f x t : Term} (hf : PureS f) (hnf : Normalizing f) (ht : PureS t)
    (hs : Steps f (S ⬝ x)) : ¬ Convertible (f ⬝ t) t := by
  have ef := hnf1_literal hf hs
  rw [ef] at hf hnf ⊢
  have hx := hf.app_inv.2
  have hnx : Normalizing x := by
    obtain ⟨w, hw, nfw⟩ := hnf
    obtain ⟨x', ew, hwx⟩ := hnf1_wsteps hf hw
    rw [ew] at nfw
    refine ⟨x', hwx, ?_⟩
    intro u s
    exact nfw (S ⬝ u) (.right S s)
  exact no_fp_S_norm hx hnx ht

/-! ## Section 4: Unconditional `S (S t) v` obstruction and `HNF2` blocks 3, 6, 7 -/

/-- Finite check: `β (β 0 (β 0 b)) v = b` implies `b = 31`. -/
def sStvB : Bool :=
  r38.all fun b => r38.all fun v =>
    (β (β 0 (β 0 b)) v != b) || (b == 31)

theorem sStvB_eq : sStvB = true := by decide +kernel

theorem fold_of_S_St_v {t v : Term} (ht : PureS t) (hv : PureS v)
    (hc : Convertible t (S ⬝ (S ⬝ t) ⬝ v)) : fold t = 31 := by
  have ef := fold_conv ht (.app (.app .S (.app .S ht)) hv) hc
  have h := sStvB_eq
  simp only [sStvB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  exact (h (fold t) (fold_lt ht) (fold v) (fold_lt hv)).resolve_left (fun hn => hn ef.symm)

/-- Finite check: if `x ≠ 0` and `q ≠ 0` and `β x q` is the block of `S S y` (`β 1 y`), then
`x = 1`. -/
def xqSSB : Bool :=
  r38.all fun x => r38.all fun q => r38.all fun y =>
    (x == 0) || (q == 0) || (β x q != β 1 y) || (x == 1)

theorem xqSSB_eq : xqSSB = true := by decide +kernel

theorem xq_SS_is_1 {x q y : Term} (hx : PureS x) (hq : PureS q) (hy : PureS y)
    (hnx : x ≠ S) (hnq : q ≠ S) (hs : Steps (x ⬝ q) (S ⬝ S ⬝ y)) : x = S ⬝ S := by
  have ex0 : fold x ≠ 0 := fun h => hnx ((fold_eq_zero hx).mp h)
  have eq0 : fold q ≠ 0 := fun h => hnq ((fold_eq_zero hq).mp h)
  have ef : β (fold x) (fold q) = β 1 (fold y) :=
    (fold_wsteps hs.weak (.app hx hq)).2.symm
  have h := xqSSB_eq
  simp only [xqSSB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  have h1 := h (fold x) (fold_lt hx) (fold q) (fold_lt hq) (fold y) (fold_lt hy)
  have ex1 : fold x = 1 := by
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact absurd h1 ex0
    · exact absurd h1 eq0
    · exact absurd ef h1
    · exact h1
  exact shape1 hx ex1

/-- **Unconditional `S (S t) v` obstruction**: for every closed pure-`S` `t` and every closed
pure-`S` `v` (normalizing or not, hnf-less or not), `¬ Convertible t (S ⬝ (S ⬝ t) ⬝ v)`. -/
theorem no_S_St_v {t v : Term} (ht : PureS t) (hv : PureS v) :
    ¬ Convertible t (S ⬝ (S ⬝ t) ⬝ v) := by
  intro hfp
  have ht31 : fold t = 31 := fold_of_S_St_v ht hv hfp
  suffices aux : ∀ (n : Nat) (u : Term), sz u ≤ n → PureS u → Convertible u t → False from
    aux (sz t) t (Nat.le_refl _) ht (.refl t)
  intro n
  induction n with
  | zero =>
    intro u hsz _ _
    have := sz_pos u
    exfalso; omega
  | succ n ih =>
    intro u hsz hu hcu
    have h2 : Convertible u (S ⬝ (S ⬝ t) ⬝ v) := hcu.trans hfp
    obtain ⟨a, b, hs, hca, _⟩ := hnf2_conv hu (.app .S ht) hv h2
    have hps := steps_pure hu hs
    have ha := hps.app_inv.1.app_inv.2
    obtain ⟨u', ea, hcu'⟩ := hnf1_conv ha ht hca
    rw [ea] at hs ha
    have hu' := ha.app_inv.2
    have hu'31 : fold u' = 31 := (fold_conv hu' ht hcu').trans ht31
    have hu'neS : u' ≠ S := by
      intro e; rw [e] at hu'31; exact absurd hu'31 (by decide)
    -- Literal case: `u = S (S u') b`.
    rcases Decidable.em (u = S ⬝ (S ⬝ u') ⬝ b) with eu | neu
    · have hlt : sz u' < sz u := by
        rw [eu]
        exact Nat.lt_trans (sz_arg_lt S u')
          (Nat.lt_trans (sz_arg_lt S (S ⬝ u')) (sz_fun_lt (S ⬝ (S ⬝ u')) b))
      exact ih u' (by omega) hu' hcu'
    · -- Non-literal case: apply Lemma TD (`NcfpTheta.lemma_TD`).
      obtain ⟨y, _, _, hTD⟩ := lemma_TD hu (plus_of_steps_ne hs neu)
      rcases hTD with ⟨um, eum, _⟩ | ⟨x, p, q, hsx, hnx, epq, hxq⟩
      · -- Case (A): `u = um ⬝ (S ⬝ u')`, so `sz u' < sz u`.
        have hlt : sz u' < sz u := by
          rw [eum]; exact Nat.lt_trans (sz_arg_lt S u') (sz_arg_lt um (S ⬝ u'))
        exact ih u' (by omega) hu' hcu'
      · -- Case (B): `S ⬝ u' = p ⬝ q`, so `p = S`, `q = u'`, and `x = S ⬝ S`.
        injection epq with ep eq
        rw [← ep] at hsx
        rw [← eq] at hsx hxq
        have hpx := steps_pure hu hsx
        have hx := hpx.app_inv.1.app_inv.1.app_inv.2
        have hy := (steps_pure (.app hx hu') hxq).app_inv.2
        have ex : x = S ⬝ S := xq_SS_is_1 hx hu' hy hnx hu'neS hxq
        rw [ex] at hsx
        -- Now `Steps u (S ⬝ (S ⬝ S) ⬝ S ⬝ u')`.
        rcases Decidable.em (u = S ⬝ (S ⬝ S) ⬝ S ⬝ u') with eu2 | neu2
        · have hlt : sz u' < sz u := by rw [eu2]; exact sz_arg_lt _ u'
          exact ih u' (by omega) hu' hcu'
        · -- Take the last step `F' → S ⬝ (S ⬝ S) ⬝ S ⬝ u'` and apply `lemma_P3`.
          obtain ⟨F', hsF, sF⟩ := plus_last (plus_of_steps_ne hsx neu2)
          rcases lemma_P3 (steps_pure hu hsF) sF with ⟨b', eF, eu'b⟩ | ⟨b', _, eS⟩
          · -- `F' = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ S` and `u' = b' ⬝ S`.
            rw [eF] at hsF
            rcases Decidable.em (u = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ S) with euF | neuF
            · have hlt : sz u' < sz u := by
                rw [eu'b, euF]
                show sz b' + 1 < (1 + (1 + (1 + 1)) + sz b') + 1
                omega
              exact ih u' (by omega) hu' hcu'
            · -- `Plus u (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b' ⬝ S)`, so `u = e ⬝ l` by `step_app`; apply `last_root`.
              obtain ⟨_, s0, _⟩ := plus_of_steps_ne hsF neuF
              obtain ⟨e₀, l₀, eu₀l⟩ := step_app s0
              rcases last_root hsF eu₀l hu with ⟨u₀, eF', hsu₀⟩ | ⟨_, _, _, _, _, eS', _⟩
              · injection eF' with eF1 eF2
                rw [← eF1] at hsu₀
                rw [← eF2] at eu₀l
                -- `u = e₀ ⬝ S` and `Steps e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                have hu₀ : PureS e₀ := by rw [eu₀l] at hu; exact hu.app_inv.1
                rcases Decidable.em (e₀ = S ⬝ (S ⬝ (S ⬝ S)) ⬝ b') with e0 | ne0
                · have hlt : sz u' < sz u := by
                    rw [eu'b, eu₀l, e0]
                    show sz b' + 1 < (1 + (1 + (1 + 1)) + sz b') + 1
                    omega
                  exact ih u' (by omega) hu' hcu'
                · -- Apply `lemma_TD` to `Plus e₀ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ b')`.
                  obtain ⟨y', eb', _, hTD2⟩ := lemma_TD hu₀ (plus_of_steps_ne hsu₀ ne0)
                  rcases hTD2 with ⟨um', eum', hss⟩ | ⟨x', p', q', hsx', hnx', epq', hxq'⟩
                  · -- Case (A): `sz um' = sz y' + 2` by `lemma_SS_sz`, so `sz u' = sz y' + 4 < sz y' + 6 = sz u`.
                    have hum' : PureS um' := by rw [eum'] at hu₀; exact hu₀.app_inv.1
                    have hsz_um' := lemma_SS_sz hum' hss
                    have hlt : sz u' < sz u := by
                      rw [eu'b, eb', eu₀l, eum']
                      show (sz y' + (1 + (1 + 1))) + 1 < (sz um' + (1 + (1 + 1))) + 1
                      omega
                    exact ih u' (by omega) hu' hcu'
                  · -- Case (B): `S ⬝ (S ⬝ S) = p' ⬝ q'`, so `p' = S`, `q' = S ⬝ S`, `x' = S ⬝ S`, `y' = S ⬝ S`,
                    -- giving `fold u' = 12 ≠ 31`.
                    injection epq' with ep' eq'
                    rw [← ep'] at hsx'
                    rw [← eq'] at hsx' hxq'
                    have hpx' := steps_pure hu₀ hsx'
                    have hx' := hpx'.app_inv.1.app_inv.1.app_inv.2
                    have hq' : PureS (S ⬝ S) := .app .S .S
                    have hy' := (steps_pure (.app hx' hq') hxq').app_inv.2
                    have hq'neS : S ⬝ S ≠ S := by intro h; cases h
                    have ex' : x' = S ⬝ S := xq_SS_is_1 hx' hq' hy' hnx' hq'neS hxq'
                    rw [ex'] at hxq'
                    have ey' : S ⬝ S ⬝ y' = S ⬝ S ⬝ (S ⬝ S) :=
                      InfNF.steps_from_hnf (.inr (.inr ⟨S, S ⬝ S, rfl⟩)) hxq'
                    injection ey' with _ ey''
                    rw [ey''] at eb'
                    rw [eu'b, eb'] at hu'31
                    exact absurd hu'31 (by decide)
              · injection eS' with _ eS''
                cases eS''
          · cases eS

/-- Block 7 is literally `S ⬝ (S ⬝ S) ⬝ S`. -/
def blk7B : Bool :=
  (r38.all fun u => r38.all fun v => (β u v != 7) || (u == 2 && v == 0)) &&
  (r38.all fun u => r38.all fun v => (β u v != 2) || (u == 0 && v == 1))

theorem blk7B_eq : blk7B = true := by decide +kernel

theorem shape7 {f : Term} (hf : PureS f) (h7 : fold f = 7) : f = S ⬝ (S ⬝ S) ⬝ S := by
  have hb := blk7B_eq
  simp only [blk7B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  cases hf with
  | S => cases h7
  | @app u v hu hv =>
    obtain ⟨eu, ev⟩ := (hb.1 (fold u) (fold_lt hu) (fold v) (fold_lt hv)).resolve_left
      (fun hn => hn h7)
    have evS : v = S := (fold_eq_zero hv).mp ev
    cases hu with
    | S => cases eu
    | @app a b ha hb' =>
      obtain ⟨ea, eb⟩ := (hb.2 (fold a) (fold_lt ha) (fold b) (fold_lt hb')).resolve_left
        (fun hn => hn eu)
      rw [(fold_eq_zero ha).mp ea, shape1 hb' eb, evS]

/-- **Block 3 obstruction**: no `f` of block 3 (`S S S`) has a pointwise fixed point. -/
theorem no_fp_block3 {f t : Term} (hf : PureS f) (ht : PureS t) (h3 : fold f = 3) :
    ¬ Convertible (f ⬝ t) t := by
  rw [shape3 hf h3]
  intro hc
  exact no_SSS_p ht hc.symm

/-- **Block 6 obstruction**: no `f` of block 6 (`S S (S S)` or `S S S S`) has a pointwise
fixed point. -/
theorem no_fp_block6 {f t : Term} (hf : PureS f) (ht : PureS t) (h6 : fold f = 6) :
    ¬ Convertible (f ⬝ t) t := by
  intro hc
  have h1 : Convertible (S ⬝ S ⬝ (S ⬝ S) ⬝ t) t := by
    rcases shape6 hf h6 with e | e
    · rw [← e]; exact hc
    · rw [e] at hc
      have hs : WSteps (S ⬝ S ⬝ S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) :=
        .step (.S S S S) (.refl _)
      exact (Convertible.of_wsteps (WSteps.left t hs)).symm.trans hc
  have h2 : Convertible t (S ⬝ t ⬝ (S ⬝ S ⬝ t)) :=
    h1.symm.trans (Convertible.of_wsteps (.step (.S S (S ⬝ S) t) (.refl _)))
  have hE : PlainD 2 (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm S)) .hole)) :=
    .two .hole (.two (.nf .S ⟨S, .refl _, fun _ s => by cases s⟩) .hole)
  have hh : Holed (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm S)) .hole)) :=
    .left _ (.right _ .hole)
  have hne : (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm S)) .hole) : Phi.Ctx) ≠ .hole := by
    intro h; cases h
  have eplug : (.app (.app .s .hole) (.app (.app .s (Tower.ofTerm S)) .hole) : Phi.Ctx).plug t =
      S ⬝ t ⬝ (S ⬝ S ⬝ t) := by
    show S ⬝ t ⬝ (S ⬝ (Tower.ofTerm S).plug t ⬝ t) = S ⬝ t ⬝ (S ⬝ S ⬝ t)
    rw [Tower.plug_ofTerm .S t]
  rw [← eplug] at h2
  exact ncfp_depth2 ht hE hh hne h2

/-- **Block 7 obstruction**: no `f` of block 7 (`S (S S) S`) has a pointwise fixed point. -/
theorem no_fp_block7 {f t : Term} (hf : PureS f) (ht : PureS t) (h7 : fold f = 7) :
    ¬ Convertible (f ⬝ t) t := by
  rw [shape7 hf h7]
  intro hc
  have hs : WSteps (S ⬝ (S ⬝ S) ⬝ S ⬝ t) (S ⬝ (S ⬝ t) ⬝ (t ⬝ (S ⬝ t))) :=
    .step (.S (S ⬝ S) S t) (.step (.S S t (S ⬝ t)) (.refl _))
  have h2 : Convertible t (S ⬝ (S ⬝ t) ⬝ (t ⬝ (S ⬝ t))) :=
    hc.symm.trans (Convertible.of_wsteps hs)
  exact no_S_St_v ht (.app ht (.app .S ht)) h2

/-! ## Section 5: Main A6 Block Classification Theorems -/

/-- The 9 unconditionally dead 1-item HNF blocks of `f`. -/
def deadHnf1Blocks : List Nat := [1, 2, 4, 5, 8, 11, 17, 19, 20]

/-- Finite check: every `f` with `fold f ∈ deadHnf1Blocks` is literally `S ⬝ x` with either
`0 < rRank (fold x)` or `fold x ∈ [8, 17]` (hence a literal tower). -/
def deadHnf1B : Bool :=
  deadHnf1Blocks.all fun a =>
    r38.all fun u => r38.all fun v =>
      (β u v != a) || (u == 0 && (decide (0 < rRank v) || v == 8 || v == 17))

theorem deadHnf1B_eq : deadHnf1B = true := by decide +kernel

theorem no_fp_of_dead_hnf1 {f t : Term} (hf : PureS f) (ht : PureS t)
    (ha : fold f ∈ deadHnf1Blocks) : ¬ Convertible (f ⬝ t) t := by
  have hb := deadHnf1B_eq
  simp only [deadHnf1B, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hb
  cases hf with
  | S => exact absurd ha (by decide)
  | @app u x hu hx =>
    have h1 := (hb (fold (u ⬝ x)) ha (fold u) (fold_lt hu) (fold x) (fold_lt hx)).resolve_left
      (fun hn => hn rfl)
    have eu : u = S := (fold_eq_zero hu).mp h1.1
    rw [eu]
    rcases h1.2 with (hpos | h8) | h17
    · exact no_fp_S_acyclic hx ht hpos
    · obtain ⟨k, ek⟩ := tower_of_fold hx (by simp [h8])
      rw [ek]; exact no_fp_S_tower k ht
    · obtain ⟨k, ek⟩ := tower_of_fold hx (by simp [h17])
      rw [ek]; exact no_fp_S_tower k ht

/-- The 13 unconditionally dead blocks of `f` for A6 (`f ⬝ t =_β t`). -/
def deadFBlocks : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 19, 20]

/-- **13 of 38 blocks of `f` have no pointwise fixed point at all** (normalizing or not). -/
theorem no_fp_of_dead_f_block {f t : Term} (hf : PureS f) (ht : PureS t)
    (ha : fold f ∈ deadFBlocks) : ¬ Convertible (f ⬝ t) t := by
  simp only [deadFBlocks, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h11 | h17 | h19 | h20
  · rw [(fold_eq_zero hf).mp h0]; intro hc; exact ncfp_S ht hc.symm
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h1]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h2]; decide)
  · exact no_fp_block3 hf ht h3
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h4]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h5]; decide)
  · exact no_fp_block6 hf ht h6
  · exact no_fp_block7 hf ht h7
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h8]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h11]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h17]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h19]; decide)
  · exact no_fp_of_dead_hnf1 hf ht (by rw [h20]; decide)

/-- The 12 bottom-only blocks of `f`. -/
def botOnlyBlocks : List Nat := [16, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 37]

def botSplitB : Bool :=
  r38.all fun a =>
    if a ∈ botOnlyBlocks then
      r38.all fun b => (β a b != b) || (b == 36)
    else
      β a 36 != 36

theorem botSplitB_eq : botSplitB = true := by decide +kernel

/-- **Bottom-only blocks have no HNF fixed point**: for the 12 blocks in `botOnlyBlocks`,
`HasHnf t` rules out `Convertible (f ⬝ t) t`. -/
theorem no_hnf_fp_of_bot_block {f t : Term} (hf : PureS f) (ht : PureS t)
    (ha : fold f ∈ botOnlyBlocks) (hhnf : HasHnf t) : ¬ Convertible (f ⬝ t) t := by
  intro hc
  have ef : β (fold f) (fold t) = fold t := fold_conv (.app hf ht) ht hc
  have h := botSplitB_eq
  simp only [botSplitB, r38, List.all_eq_true, List.mem_range] at h
  have ha' := h (fold f) (fold_lt hf)
  rw [if_pos ha] at ha'
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at ha'
  have ht36 : fold t = 36 := (ha' (fold t) (fold_lt ht)).resolve_left (fun hn => hn ef)
  exact ((Conv.stable_iff ht).mp ht36) hhnf

/-- **Non-bottom blocks have no hnf-less fixed point**: for the 26 blocks outside `botOnlyBlocks`,
`¬ HasHnf t` rules out `Convertible (f ⬝ t) t`. -/
theorem no_hnfless_fp_of_nonbot_block {f t : Term} (hf : PureS f) (ht : PureS t)
    (ha : fold f ∉ botOnlyBlocks) (hno : ¬ HasHnf t) : ¬ Convertible (f ⬝ t) t := by
  intro hc
  have ht36 : fold t = 36 := (Conv.stable_iff ht).mpr hno
  have ef : β (fold f) (fold t) = fold t := fold_conv (.app hf ht) ht hc
  rw [ht36] at ef
  have h := botSplitB_eq
  simp only [botSplitB, r38, List.all_eq_true, List.mem_range] at h
  have ha' := h (fold f) (fold_lt hf)
  rw [if_neg ha] at ha'
  simp only [bne_iff_ne, ne_eq] at ha'
  exact ha' ef

/-- Finite certificate: every pair `(a, b)` with `β a b = b` and `a ∉ deadFBlocks` has
`b ∈ {25, 31, 36}`. -/
def survivingTB : Bool :=
  r38.all fun a => r38.all fun b =>
    (β a b != b) || (a ∈ deadFBlocks) || (b == 25) || (b == 31) || (b == 36)

theorem survivingTB_eq : survivingTB = true := by decide +kernel

/-- **Main A6 Block-Obstruction Theorem (35 of 38 blocks of `t` unconditionally eliminated)**:
for every closed pure-`S` `f` and `t`, if `Convertible (f ⬝ t) t`, then
`fold t = 25 ∨ fold t = 31 ∨ fold t = 36`. -/
theorem pointwise_fp_restricts_t {f t : Term} (hf : PureS f) (ht : PureS t)
    (hc : Convertible (f ⬝ t) t) : fold t = 25 ∨ fold t = 31 ∨ fold t = 36 := by
  have ef : β (fold f) (fold t) = fold t := fold_conv (.app hf ht) ht hc
  have h := survivingTB_eq
  simp only [survivingTB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne,
    ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  have h1 := h (fold f) (fold_lt hf) (fold t) (fold_lt ht)
  rcases h1 with (((h1 | h1) | h1) | h1) | h1
  · exact absurd ef h1
  · exact absurd hc (no_fp_of_dead_f_block hf ht h1)
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

end PointwiseFixedPoint
