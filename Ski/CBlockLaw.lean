import Ski.Horn
open Term

/-!
# CBlockLaw: the `CBlock` shape closes into no checked cycle (Goal H)

WHAT IS PROVED (`cblock_no_cycle`).  No checked `KCert` has a phase whose template is `x0 (x a) t1 post…`
(the driver slot `0` at the head, a BARE slot `x a`, `a < k`, as its first argument, then at least one further
item) with `drv = 0` and the driver context acting as `u ↦ S (S u) S` (`∀ u, fill (cx 0) u = S (S u) S`):
for such a certificate `check c t = false` for every `t`.  The block-level instance `OrbitImage.CBlock.cb`
(template `x0 x1 x2`, contexts `S (S [·]) S` and `S [·]`) satisfies the four hypotheses (`cb_top`, `cb_a`,
`cb_drv`, `cb_cx`), so `cb` closes into no checked cycle whatever phases, frame or transient are added to it
(`cb_no_cycle`); its block test alone passes (`CBlock.block_ok`), so the obstruction is the cycle, not the block.

THE ARGUMENT.  (1) The block computation `cblock_block`/`cblock_shift` (`Ski/Horn.lean`): under the block test
the written forms of `t1, post…` are the residue `T0 (S T0)` followed by the READ forms of `t1, post…`, where
`T0 = itrT (cx a) (x a) (rd a)` holds only the variable `x a`.  (2) VARIABLE TRACING (`cblock_only_a`): a slot
`j ∉ {0, a}`, `j < k`, whose context keeps its hole (`hasVar (cx j)`), occurs in the written form of an item if
it occurs in the item (`occ_sw_of`), and occurs in the read form of an item only if it occurs in the item
(`occ_of_sr`); so along the shift equation `x j` occurs in no item of `t1 :: post`, hence not in the template
(`cblock_trace`, by induction along the list; the final `push` element is irrelevant).  (3) THE TWIN.  Slot `0`
is live at the phase (its context keeps its hole: `hasVar_of_cblock`), so `OrbitLaw.twin` gives a live slot
`j' ≠ drv = 0` with `cx j' = cx 0`; by (2) `j' = a`, so `cx a = S (S [·]) S`.  But `cblock_block` writes
`S ⋆ T0` into slot `a`'s position, while slot `a`'s written term `itrT (cx a) (x a) (wr a)` is `x a` (`wr a = 0`)
or `S (S _) S` (`wr a ≥ 1`): neither is `S ⋆ T0`.
NOT COVERED HERE: driver contexts other than `S (S [·]) S`; a COMPOUND first argument (closed under `NonDeg` for every
context by `Ski/CBlockLaw2.lean`); drivers other than slot 0.
WHAT IS NOT COVERED: driver contexts other than `S (S [·]) S`; a COMPOUND first argument (`t0` not a bare slot:
`cblock_block` still gives the shape, but the tracing needs the first argument to hold one slot variable);
drivers other than slot `0` (a renaming of the slots, not done here); the shape with no item after `x a`
(`post` empty is allowed, `t1` is required — the template must have at least two arguments).  The `S`-specific
part is the block shape (`cblock_block`); `OrbitLaw.twin` survives `K` (see `Ski/OneLoop.lean`).
-/

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_itrT occ_itrT_inv occ_subst occ_subst_of occ_ton)
open OrbitImage.OrbitCouple (sr sw)
open RoundCert (subst fill)
local infixl:100 " ⋆ " => Tm.app

/-- **The shift.**  Under the hypotheses of `cblock_block`, the written forms of `t1, post…` followed by `push`
are the residue followed by the READ forms of `t1, post…`: every template item's written form is the previous
item's read form. -/
theorem cblock_shift (c : KCert) (p : Phase) {t0 t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ t0) (t1 :: post)) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    (t1 :: post).map (subst (sw c p)) ++ p.push =
      (subst (sr c p) t0 ⋆ (.S ⋆ subst (sr c p) t0)) :: (t1 :: post).map (subst (sr c p)) := by
  have a0 : sr c p 0 = .S ⋆ (.S ⋆ .x 0) ⋆ .S := by
    simp only [sr, subK, if_pos hk, hr0]; exact hcx _
  have b0 : sw c p 0 = .x 0 := by simp only [sw, subK, if_pos hk, hw0]; rfl
  have es : c.blockStart p = ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ subst (sr c p) t0) ((t1 :: post).map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (Tm.app (sr c p 0) (subst (sr c p) t0)) _ = _
    rw [a0]
  have ee : c.blockEnd p = ton (.x 0 ⋆ subst (sw c p) t0) ((t1 :: post).map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton]
    show ton (ton (Tm.app (sw c p 0) (subst (sw c p) t0)) _) p.push = _
    rw [b0, ← TwinLaw.ton_append]
  obtain ⟨hL, -, -⟩ := cblock_block c p htop hk hcx hr0 hw0 hb
  generalize hT0 : subst (sr c p) t0 = T0 at es ⊢
  generalize hL0 : (t1 :: post).map (subst (sr c p)) = L at es ⊢
  have st1 : tstep (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = some (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) :=
    FirstArrival.tstep_ton L rfl
  have st2 : tstep (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = some (ton (.x 0 ⋆ (.S ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ T0))) L) :=
    FirstArrival.tstep_ton L rfl
  have hs1 : thdS (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = true := by rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs2 : thdS (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = true := by rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  rw [es, hL] at hb
  simp only [trun, hs1, st1, hs2, st2, if_true, Option.bind_some, Option.some.injEq] at hb
  rw [ee] at hb
  have ht := congrArg targs hb
  rw [StallLaw.targs_ton, StallLaw.targs_ton] at ht
  simp only [targs] at ht
  have ht' : [Tm.S ⋆ T0, T0 ⋆ (.S ⋆ T0)] ++ L =
      [subst (sw c p) t0] ++ ((t1 :: post).map (subst (sw c p)) ++ p.push) := by
    simpa [List.append_assoc] using ht
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
  exact ht'.2.symm

/-! ## Variable tracing through the block substitutions -/

/-- A term without variables is fixed by every substitution. -/
theorem subst_of_hasVar_false (σ : Nat → Tm) : ∀ {t : Tm}, hasVar t = false → subst σ t = t
  | .app f a, h => by
    simp only [hasVar, Bool.or_eq_false_iff] at h
    show Tm.app (subst σ f) (subst σ a) = _
    rw [subst_of_hasVar_false σ h.1, subst_of_hasVar_false σ h.2]
  | .S, _ | .K, _ | .I, _ => rfl
  | .x _, h => by cases h

/-- A context acting as `u ↦ S (S u) S` keeps its hole. -/
theorem hasVar_of_cblock {cx : Tm} (hcx : ∀ u, fill cx u = .S ⋆ (.S ⋆ u) ⋆ .S) : hasVar cx = true := by
  cases h : hasVar cx with
  | true => rfl
  | false =>
    exfalso
    have e0 : fill cx (.x 0) = cx := subst_of_hasVar_false _ h
    have e1 : fill cx (.x 1) = cx := subst_of_hasVar_false _ h
    have := (hcx (.x 0)).symm.trans (e0.trans (e1.symm.trans (hcx (.x 1))))
    simp at this

/-- A slot variable occurs in the READ form of an item only if it occurs in the item (`sr` maps every variable
to a term holding at most that variable, and `x k` to itself). -/
theorem occ_of_sr (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) (u : Tm)
    (h : occ j (subst (sr c p) u) = true) : occ j u = true := by
  obtain ⟨l, hl, h2⟩ := occ_subst j _ u h
  simp only [sr, subK] at h2
  by_cases hlk : l < c.k
  · rw [if_pos hlk] at h2
    have := occ_itrT_inv _ _ _ _ h2
    simp only [occ, decide_eq_true_eq] at this
    subst this; exact hl
  · rw [if_neg hlk] at h2
    by_cases hlk' : l = c.k
    · rw [if_pos hlk'] at h2
      simp only [occ, decide_eq_true_eq] at h2
      exact absurd h2.symm (Nat.ne_of_lt hj)
    · rw [if_neg hlk'] at h2
      simp only [occ, decide_eq_true_eq] at h2
      subst h2; exact hl

/-- A live slot variable (`hasVar (cx j)`) occurring in an item occurs in its WRITTEN form. -/
theorem occ_sw_of (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) (u : Tm)
    (h : occ j u = true) : occ j (subst (sw c p) u) = true := by
  apply occ_subst_of _ _ u j h
  simp only [sw, subK, if_pos hj]
  exact occ_itrT _ _ _ hv (by simp [occ]) _

/-- **Tracing along the shift.**  If the written forms of a list of items, followed by anything, are a term `R`
followed by the items' read forms, then a live slot variable absent from `R` is absent from every item. -/
theorem cblock_trace (c : KCert) (p : Phase) {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) :
    ∀ (L : List Tm) (R : Tm) (push : List Tm), occ j R = false →
      L.map (subst (sw c p)) ++ push = R :: L.map (subst (sr c p)) → ∀ u ∈ L, occ j u = false
  | [], _, _, _, _, _, hu => by cases hu
  | u :: L, R, push, hR, e, v, hv' => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
    have hu : occ j u = false := by
      cases h : occ j u with
      | false => rfl
      | true =>
        have := occ_sw_of c p hj hv u h
        rw [e.1, hR] at this; cases this
    have hsr : occ j (subst (sr c p) u) = false := by
      cases h : occ j (subst (sr c p) u) with
      | false => rfl
      | true => have := occ_of_sr c p hj u h; rw [hu] at this; cases this
    rcases List.mem_cons.1 hv' with rfl | hvL
    · exact hu
    · exact cblock_trace c p hj hv L _ push hsr e.2 v hvL

/-- **Only the driver and its bare first argument are live.**  Under the hypotheses of `cblock_block` with a
bare first argument `x a`, every slot `j < k` whose context keeps its hole and whose variable occurs in the
template is `0` or `a`. -/
theorem cblock_only_a (c : KCert) (p : Phase) {a : Nat} {t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ .x a) (t1 :: post)) (ha : a < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) (ho : occ j p.top = true) : j = 0 ∨ j = a := by
  have hk : 0 < c.k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have hs := cblock_shift c p htop hk hcx hr0 hw0 hb
  rw [htop] at ho
  rcases occ_ton_cases j _ _ ho with h | ⟨y, hy, h⟩
  · simp only [occ, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · by_cases hja : j = a
    · exact Or.inr hja
    · exfalso
      have hR : occ j (subst (sr c p) (.x a) ⋆ (.S ⋆ subst (sr c p) (.x a))) = false := by
        cases h' : occ j (subst (sr c p) (.x a) ⋆ (.S ⋆ subst (sr c p) (.x a))) with
        | false => rfl
        | true =>
          exfalso
          have hT : occ j (subst (sr c p) (.x a)) = true := by
            rcases occ_app.1 h' with h1 | h1
            · exact h1
            · rcases occ_app.1 h1 with h2 | h2
              · cases h2
              · exact h2
          have := occ_of_sr c p hj _ hT
          simp only [occ, decide_eq_true_eq] at this
          exact hja this.symm
      have := cblock_trace c p hj hv (t1 :: post) _ p.push hR hs y hy
      rw [h] at this; cases this

/-! ## The twin closes the shape -/

/-- **The `CBlock` shape closes into no checked cycle.**  A `KCert` with a phase `i` whose template is
`x0 (x a) t1 post…` (`a < k`), with `drv = 0` and the driver context acting as `u ↦ S (S u) S`, fails `check`
for every term `t`.  Proof: `check` gives the block test and `rd 0 = 1`, `wr 0 = 0`; slot `0` is live, so
`OrbitLaw.twin` gives a live twin `j' ≠ 0` with the same context; `cblock_only_a` forces `j' = a`; but then slot
`a`'s written term is `x a` or `S (S _) S`, while `cblock_block` writes `S ⋆ T0` into its position. -/
theorem cblock_no_cycle (c : KCert) (i : Nat) {a : Nat} {t1 : Tm} {post : List Tm}
    (htop : (c.ph i).top = ton (.x 0 ⋆ .x a) (t1 :: post)) (ha : a < c.k) (hd : (c.ph i).drv = 0)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (t : Term) : check c t = false := by
  cases hc : check c t with
  | false => rfl
  | true =>
    exfalso
    have hk : 0 < c.k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hok := c.phaseOk_all hc i
    have hb : trun (c.ph i).blockLen (c.blockStart (c.ph i)) = some (c.blockEnd (c.ph i)) := hok.2.1
    have hr0 : (c.ph i).rdAt 0 = 1 := by have := hok.2.2.1; rwa [hd] at this
    have hw0 : (c.ph i).wrAt 0 = 0 := by have := hok.2.2.2.1; rwa [hd] at this
    have hv0 : hasVar (c.cx 0) = true := hasVar_of_cblock hcx
    have hlive : OrbitImage.OrbitLaw.Live c i 0 :=
      ⟨hk, by rw [htop]; exact occ_ton 0 _ _ (occ_app.2 (Or.inl (by simp [occ]))), hv0⟩
    obtain ⟨j', ⟨hj'k, hj'o, hj'v⟩, hne, hcxj, -⟩ := OrbitImage.OrbitLaw.twin c hc i 0 hlive
    rw [hd] at hne
    have hja : j' = a := by
      rcases cblock_only_a c (c.ph i) htop ha hcx hr0 hw0 hb hj'k hj'v hj'o with h | h
      · exact absurd h hne
      · exact h
    subst hja
    -- slot a has the driver's context; its written term is x a or S (S _) S, never S ⋆ T0
    obtain ⟨-, e0, -⟩ := cblock_block c (c.ph i) htop hk hcx hr0 hw0 hb
    have swa : subst (sw c (c.ph i)) (.x j') = MultiCert.itrT (c.cx j') (.x j') ((c.ph i).wrAt j') := by
      show sw c (c.ph i) j' = _; simp only [sw, subK, if_pos ha]
    rw [swa, hcxj] at e0
    generalize (c.ph i).wrAt j' = w at e0
    cases w with
    | zero => cases e0
    | succ w =>
      have : fill (c.cx 0) (MultiCert.itrT (c.cx 0) (.x j') w) = _ := hcx (MultiCert.itrT (c.cx 0) (.x j') w)
      rw [MultiCert.itrT, this] at e0
      cases e0

/-! ## Non-vacuity: the block-level instance `OrbitImage.CBlock.cb` has the shape -/

theorem cb_top : (OrbitImage.CBlock.cb.ph 0).top = ton (.x 0 ⋆ .x 1) [.x 2] := rfl
theorem cb_a : 1 < OrbitImage.CBlock.cb.k := by decide
theorem cb_drv : (OrbitImage.CBlock.cb.ph 0).drv = 0 := rfl
theorem cb_cx : ∀ u, fill (OrbitImage.CBlock.cb.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S := fun _ => rfl

/-- **`cb` closes into no checked cycle** (the fixed certificate `cb`: one phase, fixed frame; the same holds for any
KCert keeping `cx 0` and `phA` as a phase, by `cblock_no_cycle`).  Its block test alone passes (`CBlock.block_ok`), yet
`check cb t = false` for every `t`; `cb` fails already at the twin step (its other slot has context `S [·]`). -/
theorem cb_no_cycle (t : Term) : check OrbitImage.CBlock.cb t = false :=
  cblock_no_cycle OrbitImage.CBlock.cb 0 cb_top cb_a cb_drv cb_cx t

end Dilemma
