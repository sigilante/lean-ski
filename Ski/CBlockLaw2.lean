import Ski.CBlockLaw
open Term

/-!
# CBlockLaw2: the `CBlock` shape with ANY first argument closes into no checked cycle (Goal H)

WHAT IS PROVED (`cblock_no_cycle_general`).  No checked `KCert` has a phase whose template is `x0 t0 t1 post…`
(the driver slot `0` at the head, ANY first argument `t0`, then at least one further item) with `drv = 0`, the
driver context acting as `u ↦ S (S u) S` (`∀ u, fill (cx 0) u = S (S u) S`), and every slot context
non-degenerate (`∀ l < k, NonDeg (cx l)`: it keeps its hole and is an application): for such a certificate
`check c t = false` for every `t`.  `Ski/CBlockLaw.lean` proved this for a BARE first argument `t0 = x a`
without the `NonDeg` hypothesis (`cblock_no_cycle`); `cblock_no_cycle_bare` records that the bare case is an
instance of the general law, and `cb_no_cycle'` that the block-level instance `OrbitImage.CBlock.cb` satisfies
the new hypotheses too (`cb_nd`: both of its contexts are `NonDeg`).  `0 < k` is derived from `hcx`
(`k_pos_of_cblock`: with no contexts `cx 0 = S`, which no `fill` turns into `S (S u) S`).

THE ARGUMENT.  (A) FIRST-ARGUMENT SHAPE (`cblock_first_arg`).  The block equation `subst sw t0 = S ⋆ subst sr t0`
(`cblock_block`) forces `t0 = S (S (… (S (x b))))` (`chainS n (x b)`) with `b ≤ k`.  Induction on `t0`: an atom
`S`, `K`, `I` is fixed by both substitutions, and `u = S ⋆ u` fails; a variable `x l` with `l > k` likewise
(`sw l = sr l = x l`); a variable with `l ≤ k` is the base case `n = 0` (the bare case is NOT excluded at the
block level: `CBlock.cb` has `t0 = x 1`).  For `t0 = f ⋆ g`, injectivity gives `sw f = S` and
`sw g = sr f ⋆ sr g`.  `sw f = S` forces `f = S` or `f = x k` with `zn = S` (`sw_eq_S`): a slot variable `x l`,
`l < k`, is written as `x l` (`wr l = 0`) or, its context being an application by `NonDeg`, as an application
(`itrT_succ_app`); the case `f = x k`, `zn = S` is impossible because then `sw g = x k ⋆ sr g` would be headed by
`x k`, which no written form is when `zn = S` (`sw_no_xk_head`, with `sw_ne_xk`: the function part of `sw (x l)`
for `wr l ≥ 1` is the context's function part filled with `itrT (cx l) (x l) (wr l - 1)`, which holds `x l ≠ x k`;
`sw (x k) = zn = S` is no application; for `g = g₁ ⋆ g₂` the head `sw g₁ = x k` would need `g₁ = x k` with
`zn = x k ≠ S`).  So `f = S` and `sw g = S ⋆ sr g` is the same equation for `g`; induct.
(B) TRACING (`cblock_only_b`).  With `t0 = chainS n (x b)` the residue `subst sr t0 ⋆ (S ⋆ subst sr t0)` holds
only the variables of `sr (x b)`, hence only `x b` among slot variables (`occ_of_sr`, `occ_chainS`); by
`cblock_trace` every live slot `j ∉ {0, b}` is absent from `t1 :: post`, and from `x0 t0`, so from the template.
(C) THE TWIN.  Slot `0` is live, so `OrbitLaw.twin` gives a live `j' ≠ 0` with `cx j' = cx 0`; by (B) `j' = b`, so
`b < k`.  Peeling the `n` copies of `S` from the block equation (`subst_chainS`, `chainS_peel`) gives
`sw b = S ⋆ sr b`; but slot `b`'s written term `itrT (cx 0) (x b) (wr b)` is `x b` or `S (S _) S`, never `S ⋆ _`.

WHAT IS NOT COVERED: driver contexts other than `S (S [·]) S`; the atom context `S` with `wr l ≥ 1` (then the
written form of a slot variable is `S` and (A) fails; [H] `hND` could be weakened to `∀ l < k, cx l ≠ S`, not done);
drivers other than slot `0` at the head (a renaming of the slots, not done here); templates with no item after
`t0` (`t1` is required).  With these hypotheses (every context NonDeg, live or not; drv = 0; head `x0`; ≥ 2 items)
this closes the C-driver class of Goal H's target (L) in the
stronger form "no checked certificate at all": nothing is said about which twin or which coupling; every
`KCert` with such a phase fails `check`.  The `S`-specific part is the block shape (`cblock_block`).
-/

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_itrT occ_itrT_inv occ_subst occ_subst_of occ_ton)
open OrbitImage.OrbitCouple (sr sw)
open RoundCert (subst fill)
local infixl:100 " ⋆ " => Tm.app

/-! ## Right-nested `S`-spines -/

/-- `chainS n v = S (S (… (S v)))`: `n` copies of `S` applied, right-nested, to `v`. -/
def chainS : Nat → Tm → Tm
  | 0, v => v
  | n + 1, v => .S ⋆ chainS n v

theorem subst_chainS (σ : Nat → Tm) : ∀ (n : Nat) (v : Tm), subst σ (chainS n v) = chainS n (subst σ v)
  | 0, _ => rfl
  | n + 1, v => by
    show Tm.S ⋆ subst σ (chainS n v) = Tm.S ⋆ chainS n (subst σ v)
    rw [subst_chainS σ n v]

/-- Peeling: `S^n u = S (S^n v)` gives `u = S v`. -/
theorem chainS_peel : ∀ (n : Nat) {u v : Tm}, chainS n u = .S ⋆ chainS n v → u = .S ⋆ v
  | 0, _, _, h => h
  | n + 1, u, v, h => by
    have h' : Tm.S ⋆ chainS n u = .S ⋆ (.S ⋆ chainS n v) := h
    exact chainS_peel n (StallLaw.Tm.app.inj h').2

/-- The only variable of `S^n (x b)` is `x b`. -/
theorem occ_chainS {j b : Nat} : ∀ n, occ j (chainS n (.x b)) = true → j = b
  | 0, h => by
    have h' : occ j (.x b) = true := h
    simp only [occ, decide_eq_true_eq] at h'; exact h'.symm
  | n + 1, h => by
    have h' : occ j (Tm.S ⋆ chainS n (.x b)) = true := h
    rcases occ_app.1 h' with h1 | h1
    · cases h1
    · exact occ_chainS n h1

/-! ## The written forms of variables -/

/-- The three regions of the write substitution. -/
theorem sw_cases (c : KCert) (p : Phase) (l : Nat) :
    (l < c.k ∧ sw c p l = MultiCert.itrT (c.cx l) (.x l) (p.wrAt l)) ∨
    (l = c.k ∧ sw c p l = p.zn) ∨ (c.k < l ∧ sw c p l = .x l) := by
  by_cases h1 : l < c.k
  · exact Or.inl ⟨h1, by simp only [sw, subK, if_pos h1]⟩
  · by_cases h2 : l = c.k
    · exact Or.inr (Or.inl ⟨h2, by simp only [sw, subK, if_neg h1, if_pos h2]⟩)
    · exact Or.inr (Or.inr ⟨Nat.lt_of_le_of_ne (Nat.not_lt.1 h1) (fun h => h2 h.symm),
        by simp only [sw, subK, if_neg h1, if_neg h2]⟩)

theorem sr_k (c : KCert) (p : Phase) : sr c p c.k = .x c.k := by
  simp [sr, subK]

/-- With an application context, one more layer is an application whose parts are the context's parts filled. -/
theorem itrT_succ_app {cx f a : Tm} (hcx : cx = f ⋆ a) (t : Tm) (w : Nat) :
    MultiCert.itrT cx t (w + 1) =
      subst (fun _ => MultiCert.itrT cx t w) f ⋆ subst (fun _ => MultiCert.itrT cx t w) a := by
  subst hcx; rfl

/-- A written form is `S` only for `S` itself, or for the rotating `x k` when `zn = S`. -/
theorem sw_eq_S (c : KCert) (p : Phase) (hND : ∀ l, l < c.k → NonDeg (c.cx l)) :
    ∀ f : Tm, subst (sw c p) f = .S → f = .S ∨ (f = .x c.k ∧ p.zn = .S)
  | .S, _ => Or.inl rfl
  | .K, h => by have h' : Tm.K = .S := h; cases h'
  | .I, h => by have h' : Tm.I = .S := h; cases h'
  | .app f a, h => by have h' : subst (sw c p) f ⋆ subst (sw c p) a = .S := h; cases h'
  | .x l, h => by
    have h' : sw c p l = .S := h
    rcases sw_cases c p l with ⟨hl, e⟩ | ⟨hl, e⟩ | ⟨hl, e⟩
    · exfalso
      rw [e] at h'
      obtain ⟨-, f', a', hcx⟩ := hND l hl
      generalize p.wrAt l = w at h'
      cases w with
      | zero => have h'' : Tm.x l = .S := h'; cases h''
      | succ w => rw [itrT_succ_app hcx] at h'; cases h'
    · rw [e] at h'; exact Or.inr ⟨by rw [hl], h'⟩
    · rw [e] at h'; cases h'

/-- When `zn = S`, no written form is `x k`. -/
theorem sw_ne_xk (c : KCert) (p : Phase) (hND : ∀ l, l < c.k → NonDeg (c.cx l)) (hzn : p.zn = .S) :
    ∀ g : Tm, subst (sw c p) g = .x c.k → False
  | .S, h => by have h' : Tm.S = .x c.k := h; cases h'
  | .K, h => by have h' : Tm.K = .x c.k := h; cases h'
  | .I, h => by have h' : Tm.I = .x c.k := h; cases h'
  | .app f a, h => by have h' : subst (sw c p) f ⋆ subst (sw c p) a = .x c.k := h; cases h'
  | .x l, h => by
    have h' : sw c p l = .x c.k := h
    rcases sw_cases c p l with ⟨hl, e⟩ | ⟨hl, e⟩ | ⟨hl, e⟩
    · rw [e] at h'
      obtain ⟨-, f', a', hcx⟩ := hND l hl
      generalize p.wrAt l = w at h'
      cases w with
      | zero =>
        have h'' : Tm.x l = .x c.k := h'
        cases h''; exact Nat.lt_irrefl _ hl
      | succ w => rw [itrT_succ_app hcx] at h'; cases h'
    · rw [e, hzn] at h'; cases h'
    · rw [e] at h'; cases h'; exact Nat.lt_irrefl _ hl

/-- When `zn = S`, no written form is headed by `x k`. -/
theorem sw_no_xk_head (c : KCert) (p : Phase) (hND : ∀ l, l < c.k → NonDeg (c.cx l)) (hzn : p.zn = .S) :
    ∀ (g R : Tm), subst (sw c p) g = .x c.k ⋆ R → False
  | .S, R, h => by have h' : Tm.S = .x c.k ⋆ R := h; cases h'
  | .K, R, h => by have h' : Tm.K = .x c.k ⋆ R := h; cases h'
  | .I, R, h => by have h' : Tm.I = .x c.k ⋆ R := h; cases h'
  | .app f a, R, h => by
    have h' : subst (sw c p) f ⋆ subst (sw c p) a = .x c.k ⋆ R := h
    exact sw_ne_xk c p hND hzn f (StallLaw.Tm.app.inj h').1
  | .x l, R, h => by
    have h' : sw c p l = .x c.k ⋆ R := h
    rcases sw_cases c p l with ⟨hl, e⟩ | ⟨hl, e⟩ | ⟨hl, e⟩
    · rw [e] at h'
      obtain ⟨hv, f', a', hcx⟩ := hND l hl
      generalize p.wrAt l = w at h'
      cases w with
      | zero => have h'' : Tm.x l = .x c.k ⋆ R := h'; cases h''
      | succ w =>
        rw [itrT_succ_app hcx] at h'
        have hf := (StallLaw.Tm.app.inj h').1
        -- the function part of the context, filled with `itrT (cx l) (x l) w`, is `x k`; but the filling holds `x l`
        have ho : occ l (MultiCert.itrT (c.cx l) (.x l) w) = true := occ_itrT l _ _ hv (by simp [occ]) w
        revert hf
        cases f' with
        | S => intro hf; have hf' : Tm.S = .x c.k := hf; cases hf'
        | K => intro hf; have hf' : Tm.K = .x c.k := hf; cases hf'
        | I => intro hf; have hf' : Tm.I = .x c.k := hf; cases hf'
        | app f1 f2 =>
          intro hf
          have hf' : subst (fun _ => MultiCert.itrT (c.cx l) (.x l) w) f1 ⋆
              subst (fun _ => MultiCert.itrT (c.cx l) (.x l) w) f2 = .x c.k := hf
          cases hf'
        | x m =>
          intro hf
          have hf' : MultiCert.itrT (c.cx l) (.x l) w = .x c.k := hf
          rw [hf'] at ho
          simp only [occ, decide_eq_true_eq] at ho
          rw [ho] at hl
          exact Nat.lt_irrefl _ hl
    · rw [e, hzn] at h'; cases h'
    · rw [e] at h'; cases h'

/-! ## (A) The first argument is an `S`-spine on one variable -/

/-- **First-argument shape.**  `subst sw t0 = S ⋆ subst sr t0` forces `t0 = S^n (x b)` with `b ≤ k`. -/
theorem cblock_first_arg (c : KCert) (p : Phase) (hND : ∀ l, l < c.k → NonDeg (c.cx l)) :
    ∀ t0 : Tm, subst (sw c p) t0 = .S ⋆ subst (sr c p) t0 → ∃ n b, t0 = chainS n (.x b) ∧ b ≤ c.k
  | .S, h => by have h' : Tm.S = .S ⋆ .S := h; cases h'
  | .K, h => by have h' : Tm.K = .S ⋆ .K := h; cases h'
  | .I, h => by have h' : Tm.I = .S ⋆ .I := h; cases h'
  | .x l, h => by
    refine ⟨0, l, rfl, ?_⟩
    apply Nat.le_of_not_lt
    intro hlt'
    have h' : sw c p l = .S ⋆ sr c p l := h
    rw [sw, subK_hi _ _ _ _ hlt'] at h'
    cases h'
  | .app f g, h => by
    have h' : subst (sw c p) f ⋆ subst (sw c p) g = .S ⋆ (subst (sr c p) f ⋆ subst (sr c p) g) := h
    obtain ⟨h1, h2⟩ := StallLaw.Tm.app.inj h'
    rcases sw_eq_S c p hND f h1 with rfl | ⟨rfl, hzn⟩
    · obtain ⟨n, b, hg, hb⟩ := cblock_first_arg c p hND g h2
      exact ⟨n + 1, b, by rw [hg]; rfl, hb⟩
    · exfalso
      have h2' : subst (sw c p) g = .x c.k ⋆ subst (sr c p) g := by
        rw [h2]; show sr c p c.k ⋆ _ = _; rw [sr_k]
      exact sw_no_xk_head c p hND hzn g _ h2'

/-! ## (B) Tracing: only the driver and the spine's variable are live -/

/-- **Only the driver and the first argument's variable are live.**  Under the hypotheses of `cblock_block` with
first argument `S^n (x b)`, every slot `j < k` whose context keeps its hole and whose variable occurs in the
template is `0` or `b`. -/
theorem cblock_only_b (c : KCert) (p : Phase) {n b : Nat} {t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ chainS n (.x b)) (t1 :: post)) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) (ho : occ j p.top = true) : j = 0 ∨ j = b := by
  have hs := cblock_shift c p htop hk hcx hr0 hw0 hb
  rw [htop] at ho
  rcases occ_ton_cases j _ _ ho with h | ⟨y, hy, h⟩
  · rcases occ_app.1 h with h | h
    · simp only [occ, decide_eq_true_eq] at h; exact Or.inl h.symm
    · exact Or.inr (occ_chainS n h)
  · by_cases hjb : j = b
    · exact Or.inr hjb
    · exfalso
      have hR : occ j (subst (sr c p) (chainS n (.x b)) ⋆ (.S ⋆ subst (sr c p) (chainS n (.x b)))) = false := by
        cases h' : occ j (subst (sr c p) (chainS n (.x b)) ⋆ (.S ⋆ subst (sr c p) (chainS n (.x b)))) with
        | false => rfl
        | true =>
          exfalso
          have hT : occ j (subst (sr c p) (chainS n (.x b))) = true := by
            rcases occ_app.1 h' with h1 | h1
            · exact h1
            · rcases occ_app.1 h1 with h2 | h2
              · cases h2
              · exact h2
          exact hjb (occ_chainS n (occ_of_sr c p hj _ hT))
      have := cblock_trace c p hj hv (t1 :: post) _ p.push hR hs y hy
      rw [h] at this; cases this

/-! ## (C) The twin closes the shape -/

/-- A driver context acting as `u ↦ S (S u) S` needs at least one context (`k = 0` gives `cx 0 = S`). -/
theorem k_pos_of_cblock (c : KCert) (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) : 0 < c.k := by
  cases hl : c.ctxs with
  | nil =>
    exfalso
    have e : c.cx 0 = .S := by simp [KCert.cx, hl]
    have h := hcx .S
    rw [e] at h
    have h' : Tm.S = .S ⋆ (.S ⋆ .S) ⋆ .S := h
    cases h'
  | cons a l => simp [KCert.k, hl]

/-- **The `CBlock` shape with any first argument closes into no checked cycle.**  A `KCert` with a phase `i`
whose template is `x0 t0 t1 post…` (any `t0`), with `drv = 0`, the driver context acting as `u ↦ S (S u) S`, and
every slot context `NonDeg`, fails `check` for every term `t`.  Proof: `check` gives the block test and
`rd 0 = 1`, `wr 0 = 0`; `cblock_block` gives `subst sw t0 = S ⋆ subst sr t0`, so `t0 = S^n (x b)`
(`cblock_first_arg`); slot `0` is live, so `OrbitLaw.twin` gives a live twin `j' ≠ 0` with the same context;
`cblock_only_b` forces `j' = b`; peeling the spine gives `sw b = S ⋆ sr b`, but slot `b`'s written term is `x b`
or `S (S _) S`. -/
theorem cblock_no_cycle_general (c : KCert) (i : Nat) {t0 t1 : Tm} {post : List Tm}
    (htop : (c.ph i).top = ton (.x 0 ⋆ t0) (t1 :: post)) (hd : (c.ph i).drv = 0)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hND : ∀ l, l < c.k → NonDeg (c.cx l))
    (t : Term) : check c t = false := by
  cases hc : check c t with
  | false => rfl
  | true =>
    exfalso
    have hk : 0 < c.k := k_pos_of_cblock c hcx
    have hok := c.phaseOk_all hc i
    have hb : trun (c.ph i).blockLen (c.blockStart (c.ph i)) = some (c.blockEnd (c.ph i)) := hok.2.1
    have hr0 : (c.ph i).rdAt 0 = 1 := by have := hok.2.2.1; rwa [hd] at this
    have hw0 : (c.ph i).wrAt 0 = 0 := by have := hok.2.2.2.1; rwa [hd] at this
    obtain ⟨-, e0, -⟩ := cblock_block c (c.ph i) htop hk hcx hr0 hw0 hb
    obtain ⟨n, b, ht0, -⟩ := cblock_first_arg c (c.ph i) hND t0 e0
    subst ht0
    have hv0 : hasVar (c.cx 0) = true := hasVar_of_cblock hcx
    have hlive : OrbitImage.OrbitLaw.Live c i 0 :=
      ⟨hk, by rw [htop]; exact occ_ton 0 _ _ (occ_app.2 (Or.inl (by simp [occ]))), hv0⟩
    obtain ⟨j', ⟨hj'k, hj'o, hj'v⟩, hne, hcxj, -⟩ := OrbitImage.OrbitLaw.twin c hc i 0 hlive
    rw [hd] at hne
    have hjb : j' = b := by
      rcases cblock_only_b c (c.ph i) htop hk hcx hr0 hw0 hb hj'k hj'v hj'o with h | h
      · exact absurd h hne
      · exact h
    subst hjb
    -- peel the n copies of S: slot j' itself is written as S ⋆ its read form
    rw [subst_chainS, subst_chainS] at e0
    have e1 : subst (sw c (c.ph i)) (.x j') = .S ⋆ subst (sr c (c.ph i)) (.x j') := chainS_peel n e0
    -- slot j' has the driver's context; its written term is x j' or S (S _) S, never S ⋆ _
    have swa : subst (sw c (c.ph i)) (.x j') = MultiCert.itrT (c.cx j') (.x j') ((c.ph i).wrAt j') := by
      show sw c (c.ph i) j' = _; simp only [sw, subK, if_pos hj'k]
    rw [swa, hcxj] at e1
    generalize (c.ph i).wrAt j' = w at e1
    cases w with
    | zero => cases e1
    | succ w =>
      have : fill (c.cx 0) (MultiCert.itrT (c.cx 0) (.x j') w) = _ := hcx (MultiCert.itrT (c.cx 0) (.x j') w)
      rw [MultiCert.itrT, this] at e1
      cases e1

/-- The bare case `t0 = x a` of the general law.  Compare `cblock_no_cycle` (`Ski/CBlockLaw.lean`): it needs `a < k`
but no `hND`; this one needs `hND` but no bound on `a`; neither implies the other. -/
theorem cblock_no_cycle_bare (c : KCert) (i : Nat) {a : Nat} {t1 : Tm} {post : List Tm}
    (htop : (c.ph i).top = ton (.x 0 ⋆ .x a) (t1 :: post)) (hd : (c.ph i).drv = 0)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hND : ∀ l, l < c.k → NonDeg (c.cx l))
    (t : Term) : check c t = false :=
  cblock_no_cycle_general c i htop hd hcx hND t

/-! ## Non-vacuity: `OrbitImage.CBlock.cb` satisfies the new hypotheses -/

/-- Both contexts of `cb` (`S (S [·]) S` and `S [·]`) are non-degenerate. -/
theorem cb_nd : ∀ l, l < OrbitImage.CBlock.cb.k → NonDeg (OrbitImage.CBlock.cb.cx l)
  | 0, _ => ⟨rfl, _, _, rfl⟩
  | 1, _ => ⟨rfl, _, _, rfl⟩
  | l + 2, h => by
    have e : OrbitImage.CBlock.cb.k = 2 := rfl
    rw [e] at h
    exact absurd h (Nat.not_lt.2 (Nat.le_add_left 2 l))

/-- `cb` closes into no checked cycle, by the general law (compare `cb_no_cycle`, by the bare law). -/
theorem cb_no_cycle' (t : Term) : check OrbitImage.CBlock.cb t = false :=
  cblock_no_cycle_general OrbitImage.CBlock.cb 0 cb_top cb_drv cb_cx cb_nd t

/-! ### A compound first argument that passes the block test (Wizard's instance) -/

/-- `cb` with the template `x0 (S x1) x2` and `zn = (S x1) (S (S x1))`: the block test passes
(`block_ok2`, kernel), so the compound branch of `cblock_first_arg` is reachable; the law still closes it. -/
def phB : Phase :=
  { top := .x 0 ⋆ (.S ⋆ .x 1) ⋆ .x 2, drv := 0, blockLen := 2, rd := [1, 0], wr := [0, 1],
    zn := (.S ⋆ .x 1) ⋆ (.S ⋆ (.S ⋆ .x 1)), push := [.x 2], frameLen := 1, cr := [0, 0], src := [0, 1],
    ex := [0, 0], fz := .S, fpush := [] }
def cb2 : KCert :=
  { ctxs := [.S ⋆ (.S ⋆ .x 0) ⋆ .S, .S ⋆ .x 0], bases := [Term.S, Term.S], phases := [phB],
    trLen := 0, n0 := [0, 0], z0 := Term.S }
theorem block_ok2 : trun phB.blockLen (cb2.blockStart phB) = some (cb2.blockEnd phB) := by decide +kernel
theorem top2 : (cb2.ph 0).top = ton (.x 0 ⋆ (.S ⋆ .x 1)) [.x 2] := rfl
theorem nd2 : ∀ l, l < cb2.k → NonDeg (cb2.cx l)
  | 0, _ => ⟨rfl, _, _, rfl⟩
  | 1, _ => ⟨rfl, _, _, rfl⟩
  | l + 2, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 2 l))
theorem cb2_no_cycle (t : Term) : check cb2 t = false :=
  cblock_no_cycle_general cb2 0 top2 rfl (fun _ => rfl) nd2 t

end Dilemma
