import Ski.OrbitLaw
open Term

/-!
# OrbitCouple: where coupling cannot sit (frozen arguments, spectator tails)

Goal C of the orbit-image program ("coupling in pure S: build it or bound it").  NO genuinely coupled checked
certificate is constructed here.  This module proves two laws about the open head run that explain why the three
planned designs fail, and from them outcome-(i) results for two explicit, inhabited classes (`HeadSS`, `Breed3`).

SETTING.  `KCert`, `check`, `PhaseOk` are those of `Ski/MultiCounter.lean`; `GenuineCoupled`, `GenuineCoupledAt`,
`NonDeg`, `occ`, `hasVar` those of `Ski/OrbitImage.lean`; `Live` that of `Ski/OrbitLaw.lean`.  The open head run
is `StallLaw.trun` (S rule only).

LAW 1 (frozen arguments; driver context `SS[·]`).
* `Good d N t`: every occurrence of `x d` in `t` lies inside a copy of `N`.  `good_tstep`, `good_trun`: if the
  head of `N` is not `S`, an open head run from a `Good` term stays `Good`.
* `frozen_args`: an open head run from `S S (x d) A1 A2 more…` (with `x d` not in `A1`, `A2`, `more`) that ends at
  `x d A1' A2' more'…` has `A1' = A1` and `A2' = A2`.  (After two steps the term is `A1 A2 (x d A1 A2) more…`, and
  from then on `x d` occurs only inside copies of the node `x d A1 A2`.)
* `frozen_block`: for a phase whose template is the driver variable applied to `a1`, `a2` and further arguments,
  with driver context `SS[·]` and the driver variable occurring only at the head, a passing block test forces the
  read and write substitutions to agree on `a1` and `a2`.
* `headSS_wr_eq_rd`: in a checked certificate of the class `HeadSS`, every non-driver slot that a template
  mentions, with a non-degenerate context, has `wr = rd` in that phase.
* OUTCOME (i): `headSS_not_genuine : HeadSS c → ¬ GenuineCoupled c t` (any `t`).  The class `HeadSS c`: at every
  phase the template is `x drv a1 a2 rest…` (the driver variable at the head, at least two arguments), the
  driver's context is `SS[·]` (`Ex15.D`), the driver variable does not occur in `a1`, `a2`, and no slot variable
  (`x j`, `j < k`) occurs in `rest`.  Members with a LIVE driver: `headSS_c15` with `c15_checked`, `live_c15`
  (sample 15) and `headSS_c39` with `c39_checked`, `live_c39` (sample 39).  The class constrains neither the
  bases, nor the constants in the template (the `W` of `c15` is arbitrary), nor the number of slots or phases,
  nor the block and frame data.  Unlike `OrbitLaw.loneDriver_not_genuine`, this law uses the coupling condition
  (`wr > rd`) and its class has checked members whose driver is live.

LAW 2 (count law and spectator tail; any contexts).
* `nvs t`: the number of spine arguments of `t` that contain a variable.  `nvs_tstep`: one open head step never
  lowers `nvs` by more than one, and does not lower it at all when the result still has head `S`; `nvs_trun`.
* `trun_inside`: if `3 ≤ nvs u`, an open head run from `u l…` never reads `l`: it ends at `u' l…` with `u'`
  reached from `u`.
* `spectator`: if the prefix `U` of `U H l…` reaches, within the run, a term with at least three
  variable-carrying spine arguments, then the run ends at `u' H l…` with `U` running to `u'` and `2 ≤ nvs u'`.
* `deep_slot_inert`: for a phase whose template is `u0 h post…` (`u0` not mentioning `Z`), a slot `j` (non-degenerate context) that occurs
  in `h` and not in `u0`, and a block start whose prefix reaches `nvs ≥ 3` within the block: a passing block test
  forces `wr j = rd j`, and the template prefix `u0` at the block end has at least two variable-carrying
  arguments.
* `cblock_third_slot`: with `CBlock`'s driver context `S (S [·]) S` on slot 0 (`rd 0 = 1`, `wr 0 = 0`), a template `g Y H post…` (slot 2 directly
  after the written slot `Y`, `Y` unopened) never passes the block test, whatever the other data.
* `two_items`: an open head run from `C i1 i2 H l…`, with `C` closed and `i1`, `i2` variable-headed and free of
  `x j`, ends at `pre H l'…` with `pre` free of `x j` (either the closed part only merges the two items, or it
  inserts a third variable-carrying argument and `trun_inside` applies).
* `breed_third_slot`: slots 0 (driver) and 1 of context `SS[·]`, template `g Y W H post…` with ANY closed constant
  `W`, `Y` read one layer deep: a passing block test forces `wr 2 = rd 2`.
* OUTCOME (i), second class: `breed3_not_genuine : Breed3 c → ¬ GenuineCoupled c t` (any `t`).  `Breed3 c`: at
  least three slots, slots 0 and 1 of context `SS[·]`, and at every phase the driver is slot 0, the template is
  `g Y W H post…` (any closed `W`, no slot variable in `post`) and `rd 1 = 1`.  Member: `c3` on `t3 = B B S B`
  (`check3`, kernel-checked; `breed3_c3`), with the driver and the third slot live (`live_c3`); `c3_class`.

WHAT THE LAWS SAY ABOUT THE THREE DESIGNS (see `notes/P3-B-image.md`, Goal C; [L] = proved here, [H] = hand
argument, not proved in Lean).
1. Breed from `c15` (contexts `[D, D]`, template `g Y W`, hole `W`): [L] impossible for every `W`
   (`headSS_not_genuine`); the failing step is the first one, `S S g' Y W → S Y (g' Y) W`, which freezes `g' Y`.
   With a third slot behind `W` (template `g Y W H post…`) and `Y` read one layer deep: [L] impossible for every
   `W` (`breed3_not_genuine`); the failing step is `S i1 i2 H → i1 H (i2 H)`, the only way `H` is ever read, which
   hands `H` over unchanged to a variable-headed item.  Not proved: the same template with `Y` read two or more
   layers deep (a search over `W` of at most 12 atoms found nothing there).
2. Mold `M` in the template and 3. shared context `Δ`: [H] plus bounded searches (0 hits); only the `CBlock`
   instance of design 3 is [L] (`cblock_third_slot`).

NOT CLAIMED.  No impossibility for `KCert` certificates in general: a driver with another context, a driver that
is not at the head of its template, a slot at argument three or later of a `HeadSS`-like template outside
`Breed3`, and multi-phase mixtures of the two classes are not covered.  Nothing orbit-level, nothing about
universality, census classes or decidability.  The searches are evidence, not proofs.
-/

namespace OrbitImage.OrbitCouple
open StallLaw (Tm cl trun tstep thdS ton targs targs_ton)
open RoundCert (subst fill)
open MultiCert (itrT)
open MultiCounter
open OrbitImage.VarLaw (occ occ_app occ_subst occ_subst_of occ_itrT occ_itrT_inv occ_cl occ_trun)
open OrbitImage.Genuine (GenuineCoupledAt GenuineCoupled genuineCoupledAt_iff)
open OrbitImage.OrbitLaw (Live)

/-! ## Spines and runs -/

theorem ton_append (t : Tm) (l r : List Tm) : ton (ton t l) r = ton t (l ++ r) := by
  show List.foldl Tm.app (List.foldl Tm.app t l) r = List.foldl Tm.app t (l ++ r)
  rw [List.foldl_append]

theorem thdS_ton : ∀ (l : List Tm) (t : Tm), thdS (ton t l) = thdS t
  | [], _ => rfl
  | a :: l, t => (thdS_ton l (.app t a)).trans rfl

theorem tstep_ton {t t' : Tm} (h : tstep t = some t') : ∀ l : List Tm, tstep (ton t l) = some (ton t' l)
  | [] => h
  | a :: l => tstep_ton (t := .app t a) (t' := .app t' a) (by rw [MultiCounter.tstep_app, h]) l

/-- A run of the prefix is a run of the prefix applied to further arguments. -/
theorem trun_ton (l : List Tm) : ∀ {m : Nat} {t v : Tm}, trun m t = some v → trun m (ton t l) = some (ton v l)
  | 0, t, v, h => by
    simp only [trun, Option.some.injEq] at h ⊢
    rw [h]
  | m + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        simp only [trun, thdS_ton, hs, tstep_ton h1 l, if_true, Option.bind_some]
        exact trun_ton l h

theorem trun_add (n : Nat) : ∀ (m : Nat) (t : Tm), trun (m + n) t = (trun m t).bind (trun n)
  | 0, t => by simp only [Nat.zero_add, trun, Option.bind_some]
  | m + 1, t => by
    rw [show m + 1 + n = (m + n) + 1 from Nat.succ_add m n]
    cases hs : thdS t with
    | false => simp [trun, hs]
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1]
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some]
        exact trun_add n m t₁

/-- The number of spine arguments. -/
def nargs : Tm → Nat
  | .app f _ => nargs f + 1
  | _ => 0

/-! ## Law 1: frozen arguments -/

/-- Every occurrence of `x d` in the term lies inside a copy of `N`. -/
inductive Good (d : Nat) (N : Tm) : Tm → Prop
  | free {t : Tm} : occ d t = false → Good d N t
  | node : Good d N N
  | app {f a : Tm} : Good d N f → Good d N a → Good d N (.app f a)

theorem good_app_inv {d : Nat} {N t : Tm} (h : Good d N t) :
    ∀ f a, t = Tm.app f a → t = N ∨ (Good d N f ∧ Good d N a) := by
  cases h with
  | free h0 =>
    intro f a e; subst e
    simp only [occ, Bool.or_eq_false_iff] at h0
    exact Or.inr ⟨.free h0.1, .free h0.2⟩
  | node => intro f a _; exact Or.inl rfl
  | app hf ha =>
    intro f a e
    injection e with e1 e2
    subst e1; subst e2
    exact Or.inr ⟨hf, ha⟩

theorem good_var {d : Nat} {N : Tm} (h : Good d N (.x d)) : N = .x d := by
  generalize ht : Tm.x d = t at h
  cases h with
  | free h0 => subst ht; simp [occ] at h0
  | node => rfl
  | app _ _ => cases ht

theorem good_ton {d : Nat} {N : Tm} : ∀ (l : List Tm) (t : Tm), Good d N t → (∀ a ∈ l, Good d N a) →
    Good d N (ton t l)
  | [], _, h, _ => h
  | a :: l, t, h, hl =>
    good_ton l (.app t a) (.app h (hl a (.head _))) (fun b hb => hl b (.tail _ hb))

/-- One head step keeps `Good`, when `N` does not have head `S`. -/
theorem good_tstep {d : Nat} {N : Tm} (hN : thdS N = false) :
    ∀ {t t' : Tm}, thdS t = true → tstep t = some t' → Good d N t → Good d N t'
  | .app f a, t', hs, h, hg => by
    have hs' : thdS f = true := hs
    rcases good_app_inv hg f a rfl with e | ⟨gf, ga⟩
    · rw [← e, hs] at hN; cases hN
    · rw [MultiCounter.tstep_app] at h
      cases hf : tstep f with
      | some f' =>
        rw [hf] at h; simp only [Option.some.injEq] at h; subst h
        exact .app (good_tstep hN hs' hf gf) ga
      | none =>
        rw [hf] at h
        match f, h, gf with
        | .app (.app .S y) z, h, gf =>
          simp only [Option.some.injEq] at h; subst h
          rcases good_app_inv gf _ _ rfl with e | ⟨g1, gz⟩
          · rw [← e] at hN; exact Bool.noConfusion (show true = false from hN)
          · rcases good_app_inv g1 _ _ rfl with e | ⟨_, gy⟩
            · rw [← e] at hN; exact Bool.noConfusion (show true = false from hN)
            · exact .app (.app gy ga) (.app gz ga)
        | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
        | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
        | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
        | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, _, h, _ | .K, _, _, h, _ | .I, _, _, h, _ | .x _, _, _, h, _ => by simp [tstep] at h

/-- **An open head run keeps `Good`.** -/
theorem good_trun {d : Nat} {N : Tm} (hN : thdS N = false) :
    ∀ {m : Nat} {t v : Tm}, trun m t = some v → Good d N t → Good d N v
  | 0, t, v, h, hg => by simp only [trun, Option.some.injEq] at h; subst h; exact hg
  | m + 1, t, v, h, hg => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact good_trun hN h (good_tstep hN hs h1 hg)

/-- Arguments beyond those of `N` can be dropped. -/
theorem good_strip {d : Nat} {N : Tm} : ∀ (l : List Tm) (t : Tm), nargs N ≤ nargs t → Good d N (ton t l) →
    Good d N t
  | [], _, _, h => h
  | a :: l, t, hn, h => by
    have h' : Good d N (.app t a) := good_strip l (.app t a) (Nat.le_succ_of_le hn) h
    rcases good_app_inv h' t a rfl with e | ⟨g, _⟩
    · exfalso
      have e' : nargs t + 1 = nargs N := congrArg nargs e
      omega
    · exact g

theorem good_head2 {d : Nat} {A1 A2 A1' A2' : Tm}
    (g : Good d (.app (.app (.x d) A1) A2) (.app (.app (.x d) A1') A2')) : A1' = A1 ∧ A2' = A2 := by
  rcases good_app_inv g _ _ rfl with e | ⟨g1, _⟩
  · injection e with e1 e2
    injection e1 with _ e3
    exact ⟨e3, e2⟩
  · exfalso
    rcases good_app_inv g1 _ _ rfl with e | ⟨g0, _⟩
    · injection e with e1 _
      cases e1
    · have e := good_var g0
      cases e

/-- **Frozen arguments.**  An open head run from `S S (x d) A1 A2 more…`, where `x d` occurs in none of `A1`,
`A2`, `more`, that ends with `x d` at the head has kept the first two arguments: the end is
`x d A1 A2 more'…`. -/
theorem frozen_args {d : Nat} {A1 A2 A1' A2' : Tm} {more more' : List Tm} {L : Nat}
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hm : ∀ a ∈ more, occ d a = false)
    (hr : trun L (ton (.app (.app (.app (.app .S .S) (.x d)) A1) A2) more) =
      some (ton (.app (.app (.x d) A1') A2') more')) : A1' = A1 ∧ A2' = A2 := by
  have hE : thdS (ton (.app (.app (.x d) A1') A2') more') = false := by rw [thdS_ton]; rfl
  have hs0 : thdS (ton (.app (.app (.app (.app .S .S) (.x d)) A1) A2) more) = true := by
    rw [thdS_ton]; rfl
  have hs1 : thdS (ton (.app (.app (.app .S A1) (.app (.x d) A1)) A2) more) = true := by
    rw [thdS_ton]; rfl
  have s1 : tstep (ton (.app (.app (.app (.app .S .S) (.x d)) A1) A2) more) =
      some (ton (.app (.app (.app .S A1) (.app (.x d) A1)) A2) more) := tstep_ton rfl more
  have s2 : tstep (ton (.app (.app (.app .S A1) (.app (.x d) A1)) A2) more) =
      some (ton (.app (.app A1 A2) (.app (.app (.x d) A1) A2)) more) := tstep_ton rfl more
  match L, hr with
  | 0, hr =>
    simp only [trun, Option.some.injEq] at hr
    rw [hr, hE] at hs0; cases hs0
  | 1, hr =>
    simp only [trun, hs0, s1, if_true, Option.bind_some, Option.some.injEq] at hr
    rw [hr, hE] at hs1; cases hs1
  | n + 2, hr =>
    simp only [trun, hs0, hs1, s1, s2, if_true, Option.bind_some] at hr
    have g2 : Good d (.app (.app (.x d) A1) A2) (ton (.app (.app A1 A2) (.app (.app (.x d) A1) A2)) more) :=
      good_ton more _ (.app (.app (.free h1) (.free h2)) .node) (fun a ha => .free (hm a ha))
    have gE := good_trun (d := d) (N := .app (.app (.x d) A1) A2) rfl hr g2
    exact good_head2 (good_strip more' _ (Nat.le_refl 2) gE)

/-! ## Sizes: iterated non-degenerate contexts are injective -/

/-- The number of leaves. -/
def sz : Tm → Nat
  | .app f a => sz f + sz a
  | _ => 1

theorem sz_pos : ∀ t : Tm, 1 ≤ sz t
  | .S | .K | .I | .x _ => Nat.le_refl 1
  | .app f _ => Nat.le_trans (sz_pos f) (Nat.le_add_right _ _)

theorem sz_fill_ge (u : Tm) : ∀ c : Tm, hasVar c = true → sz u ≤ sz (fill c u)
  | .x _, _ => Nat.le_refl _
  | .app f a, h => by
    show sz u ≤ sz (fill f u) + sz (fill a u)
    cases hf : hasVar f with
    | true => have := sz_fill_ge u f hf; omega
    | false =>
      have ha : hasVar a = true := by simp only [hasVar, hf, Bool.false_or] at h; exact h
      have := sz_fill_ge u a ha; omega
  | .S, h | .K, h | .I, h => by simp [hasVar] at h

theorem sz_fill_gt (u : Tm) (c : Tm) (h : NonDeg c) : sz u < sz (fill c u) := by
  obtain ⟨hv, f, a, rfl⟩ := h
  show sz u < sz (fill f u) + sz (fill a u)
  have p1 := sz_pos (fill f u)
  have p2 := sz_pos (fill a u)
  cases hf : hasVar f with
  | true => have := sz_fill_ge u f hf; omega
  | false =>
    have ha : hasVar a = true := by simp only [hasVar, hf, Bool.false_or] at hv; exact hv
    have := sz_fill_ge u a ha; omega

theorem itrT_sz_lt {c : Tm} (h : NonDeg c) (t : Tm) (p : Nat) :
    ∀ e, sz (itrT c t p) < sz (itrT c t (p + e + 1))
  | 0 => sz_fill_gt _ c h
  | e + 1 => Nat.lt_trans (itrT_sz_lt h t p e) (sz_fill_gt _ c h)

/-- **Iterating a non-degenerate context is injective** (open terms). -/
theorem itrT_inj {c : Tm} (h : NonDeg c) (t : Tm) (p q : Nat) (e : itrT c t p = itrT c t q) : p = q := by
  by_cases hpq : p < q
  · have := itrT_sz_lt h t p (q - p - 1)
    rw [show p + (q - p - 1) + 1 = q by omega, e] at this
    exact absurd this (Nat.lt_irrefl _)
  · by_cases hqp : q < p
    · have := itrT_sz_lt h t q (p - q - 1)
      rw [show q + (p - q - 1) + 1 = p by omega, e] at this
      exact absurd this (Nat.lt_irrefl _)
    · omega

/-! ## The block substitutions -/

/-- The read substitution of a phase's block (`blockStart p = subst (sr c p) p.top`). -/
def sr (c : KCert) (p : Phase) : Nat → Tm := subK c.k (fun j => itrT (c.cx j) (.x j) (p.rdAt j)) (.x c.k)
/-- The write substitution of a phase's block (`blockEnd p = ton (subst (sw c p) p.top) p.push`). -/
def sw (c : KCert) (p : Phase) : Nat → Tm := subK c.k (fun j => itrT (c.cx j) (.x j) (p.wrAt j)) p.zn

/-- Substitutions that agree on a term agree on every variable of it. -/
theorem subst_eq_occ {σ τ : Nat → Tm} {j : Nat} : ∀ t : Tm, subst σ t = subst τ t → occ j t = true → σ j = τ j
  | .x l, e, h => by
    simp only [occ, decide_eq_true_eq] at h
    subst h; exact e
  | .app f a, e, h => by
    have e' : Tm.app (subst σ f) (subst σ a) = Tm.app (subst τ f) (subst τ a) := e
    injection e' with e1 e2
    rcases occ_app.1 h with h1 | h1
    · exact subst_eq_occ f e1 h1
    · exact subst_eq_occ a e2 h1
  | .S, _, h | .K, _, h | .I, _, h => by simp [occ] at h

/-- A block substitution keeps a slot variable out of a term that does not mention it (and either does not
mention `Z` or gets a `Z` free of that variable). -/
theorem occ_subK_free (k : Nat) (cx : Nat → Tm) (r : Nat → Nat) (zt : Tm) (d : Nat) (hd : d < k) (a : Tm)
    (ha : occ d a = false) (hz : occ d zt = false ∨ occ k a = false) :
    occ d (subst (subK k (fun j => itrT (cx j) (.x j) (r j)) zt) a) = false := by
  cases h : occ d (subst (subK k (fun j => itrT (cx j) (.x j) (r j)) zt) a) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨l, h1, h2⟩ := occ_subst d _ a h
    simp only [subK] at h2
    by_cases hl : l < k
    · rw [if_pos hl] at h2
      have h3 := occ_itrT_inv d _ _ _ h2
      simp only [occ, decide_eq_true_eq] at h3
      subst h3
      rw [ha] at h1; cases h1
    · rw [if_neg hl] at h2
      by_cases hk : l = k
      · rw [if_pos hk] at h2
        subst hk
        rcases hz with hz | hz
        · rw [hz] at h2; cases h2
        · rw [hz] at h1; cases h1
      · rw [if_neg hk] at h2
        simp only [occ, decide_eq_true_eq] at h2
        omega

theorem occ_xk (k d : Nat) (hd : d < k) : occ d (Tm.x k) = false := by
  simp only [occ, decide_eq_false_iff_not]; omega

theorem occ_ton_inv (j : Nat) : ∀ (l : List Tm) (t : Tm), occ j (ton t l) = true →
    occ j t = true ∨ ∃ a ∈ l, occ j a = true
  | [], _, h => Or.inl h
  | a :: l, t, h => by
    rcases occ_ton_inv j l (.app t a) h with h1 | ⟨b, hb, h2⟩
    · rcases occ_app.1 h1 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨a, .head _, h3⟩
    · exact Or.inr ⟨b, .tail _ hb, h2⟩

/-- **Frozen arguments, for a block.**  If a phase's template is the driver variable applied to `a1`, `a2` and
further arguments, the driver's context is `SS[·]`, and the driver variable occurs in none of the arguments, then
a passing block test forces the read and the write substitution to agree on `a1` and on `a2`. -/
theorem frozen_block (c : KCert) (p : Phase) {a1 a2 : Tm} {rest : List Tm}
    (htop : p.top = ton (.app (.app (.x p.drv) a1) a2) rest)
    (hd : p.drv < c.k) (hcx : c.cx p.drv = Ex15.D) (hr1 : p.rdAt p.drv = 1) (hw0 : p.wrAt p.drv = 0)
    (ho1 : occ p.drv a1 = false) (ho2 : occ p.drv a2 = false) (hor : ∀ a ∈ rest, occ p.drv a = false)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    subst (sw c p) a1 = subst (sr c p) a1 ∧ subst (sw c p) a2 = subst (sr c p) a2 := by
  have d1 : sr c p p.drv = .app (.app .S .S) (.x p.drv) := by
    simp only [sr, subK, if_pos hd, hr1, hcx]; rfl
  have d2 : sw c p p.drv = .x p.drv := by
    simp only [sw, subK, if_pos hd, hw0]; rfl
  have e1 : c.blockStart p = ton (.app (.app (.app (.app .S .S) (.x p.drv)) (subst (sr c p) a1))
      (subst (sr c p) a2)) (rest.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (.app (.app (sr c p p.drv) (subst (sr c p) a1)) (subst (sr c p) a2)) _ = _
    rw [d1]
  have e2 : c.blockEnd p = ton (.app (.app (.x p.drv) (subst (sw c p) a1)) (subst (sw c p) a2))
      (rest.map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]
    show ton (.app (.app (sw c p p.drv) (subst (sw c p) a1)) (subst (sw c p) a2)) _ = _
    rw [d2]
  rw [e1, e2] at hb
  have fr : ∀ a, occ p.drv a = false → occ p.drv (subst (sr c p) a) = false := fun a ha =>
    occ_subK_free c.k _ _ _ p.drv hd a ha (Or.inl (occ_xk c.k p.drv hd))
  refine frozen_args (fr a1 ho1) (fr a2 ho2) ?_ hb
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
  exact fr a' (hor a' ha')

/-! ## Outcome (i): the class `HeadSS` -/

/-- The class `HeadSS`: at every phase the template is the driver variable applied to at least two arguments
`a1`, `a2` (and further arguments `rest`), the driver's context is `SS[·]`, the driver variable does not occur in
`a1`, `a2`, and no slot variable occurs in `rest`. -/
def HeadSS (c : KCert) : Prop :=
  ∀ i, ∃ a1 a2 rest, (c.ph i).top = ton (.app (.app (.x (c.ph i).drv) a1) a2) rest ∧
    c.cx (c.ph i).drv = Ex15.D ∧ occ (c.ph i).drv a1 = false ∧ occ (c.ph i).drv a2 = false ∧
    ∀ a ∈ rest, ∀ j, j < c.k → occ j a = false

/-- **No block of a checked `HeadSS` certificate changes a slot it mentions**: every non-driver slot that the
template of phase `i` mentions, with a non-degenerate context, is written back exactly as read. -/
theorem headSS_wr_eq_rd (c : KCert) {t : Term} (hc : check c t = true) (hH : HeadSS c) (i j : Nat) (hj : j < c.k)
    (hjd : j ≠ (c.ph i).drv) (ho : occ j (c.ph i).top = true) (hn : NonDeg (c.cx j)) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  obtain ⟨a1, a2, rest, htop, hcx, ho1, ho2, hor⟩ := hH i
  obtain ⟨hd, hb, hr1, hw0, _⟩ := c.phaseOk_all hc i
  obtain ⟨f1, f2⟩ := frozen_block c (c.ph i) htop hd hcx hr1 hw0 ho1 ho2 (fun a ha => hor a ha _ hd) hb
  have key : sw c (c.ph i) j = sr c (c.ph i) j := by
    rw [htop] at ho
    rcases occ_ton_inv j rest _ ho with h1 | ⟨a, ha, h2⟩
    · rcases occ_app.1 h1 with h3 | h3
      · rcases occ_app.1 h3 with h4 | h4
        · simp only [occ, decide_eq_true_eq] at h4
          exact absurd h4.symm hjd
        · exact subst_eq_occ a1 f1 h4
      · exact subst_eq_occ a2 f2 h3
    · rw [hor a ha j hj] at h2; cases h2
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-- **Outcome (i), class `HeadSS`**: no `HeadSS` certificate, on any term, is genuinely coupled. -/
theorem headSS_not_genuine (c : KCert) (t : Term) (hH : HeadSS c) : ¬ GenuineCoupled c t := by
  intro ⟨hc, i, j, hj, hg⟩
  obtain ⟨hjd, hw, ho, hn, _, _⟩ := (genuineCoupledAt_iff c hc i j hj).1 hg
  have e := headSS_wr_eq_rd c hc hH (i + 1) j hj hjd ho hn
  rw [e, Nat.sub_self] at hw
  exact absurd hw (Nat.not_succ_le_zero 0)

theorem ph_one (c : KCert) (h : c.len = 1) (i : Nat) : c.ph i = c.ph 0 := by
  simp only [KCert.ph, h, Nat.mod_one]

/-- Sample 15's certificate is in the class … -/
theorem headSS_c15 : HeadSS Ex15.c15 := by
  intro i
  rw [ph_one _ rfl i]
  exact ⟨.x 1, cl Ex15.W, [], rfl, rfl, rfl, occ_cl 0 Ex15.W, fun a ha => by cases ha⟩

/-- … it is a checked certificate on `t15` … -/
theorem c15_checked : check Ex15.c15 Ex15.t15 = true := Ex15.check15

/-- … and its driver is live. -/
theorem live_c15 : Live Ex15.c15 0 (Ex15.c15.ph 0).drv := ⟨by decide, rfl, rfl⟩

/-- Sample 15 has a checked certificate with a live driver, and no certificate of its class is genuinely
coupled: in particular no choice of the constant `W`, of the bases, of the block and frame data, or of further
phases of the same shape gives genuine coupling. -/
theorem c15_class : check Ex15.c15 Ex15.t15 = true ∧ HeadSS Ex15.c15 ∧ Live Ex15.c15 0 (Ex15.c15.ph 0).drv ∧
    ∀ (c : KCert) (t : Term), HeadSS c → ¬ GenuineCoupled c t :=
  ⟨c15_checked, headSS_c15, live_c15, headSS_not_genuine⟩

theorem headSS_c39 : HeadSS Ex39.c39 := by
  intro i
  rw [ph_one _ rfl i]
  exact ⟨.x 1, cl Ex39.T0, [], rfl, rfl, rfl, occ_cl 0 Ex39.T0, fun a ha => by cases ha⟩

theorem live_c39 : Live Ex39.c39 0 (Ex39.c39.ph 0).drv := ⟨by decide, rfl, rfl⟩

/-- Sample 39's certificate is checked at the end node of its path. -/
theorem c39_checked :
    SpineLift.checkPath (fun v => check Ex39.c39 v) [(1, 1), (5, 1), (1, 0), (4, 1)] Ex39.t39 = true :=
  Ex39.check39

/-! ## Law 2: the count law and the spectator tail -/

/-- `1` for `true`, `0` for `false`. -/
def b1 : Bool → Nat
  | true => 1
  | false => 0

/-- The number of spine arguments that contain a variable. -/
def nvs : Tm → Nat
  | .app f a => nvs f + b1 (hasVar a)
  | _ => 0

theorem b1_le (b : Bool) : b1 b ≤ 1 := by cases b <;> decide

theorem nvs_le_nargs : ∀ t : Tm, nvs t ≤ nargs t
  | .app f a => by
    show nvs f + b1 (hasVar a) ≤ nargs f + 1
    have := nvs_le_nargs f; have := b1_le (hasVar a); omega
  | .S | .K | .I | .x _ => Nat.le_refl 0

/-- A term with head `S` that contains a variable has a variable-carrying spine argument. -/
theorem nvs_pos : ∀ {t : Tm}, thdS t = true → hasVar t = true → 1 ≤ nvs t
  | .app f a, hs, hv => by
    show 1 ≤ nvs f + b1 (hasVar a)
    cases ha : hasVar a with
    | true => exact Nat.le_add_left 1 _
    | false =>
      have hf : hasVar f = true := by simp only [hasVar, ha, Bool.or_false] at hv; exact hv
      exact Nat.le_trans (nvs_pos (t := f) hs hf) (Nat.le_add_right _ _)
  | .S, _, hv => by simp [hasVar] at hv
  | .K, hs, _ | .I, hs, _ | .x _, hs, _ => by simp [thdS] at hs

/-- **Count law, one step**: a head step lowers the number of variable-carrying spine arguments by at most one,
and not at all when the result still has head `S`. -/
theorem nvs_tstep : ∀ {t t' : Tm}, tstep t = some t' →
    nvs t ≤ nvs t' + 1 ∧ (thdS t' = true → nvs t ≤ nvs t')
  | .app f a, t', h => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      have ih := nvs_tstep hf
      refine ⟨?_, fun hs => ?_⟩
      · show nvs f + b1 (hasVar a) ≤ nvs f' + b1 (hasVar a) + 1
        have := ih.1; omega
      · show nvs f + b1 (hasVar a) ≤ nvs f' + b1 (hasVar a)
        have := ih.2 hs; omega
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        have e1 : nvs (.app (.app (.app .S y) z) a) = b1 (hasVar y) + b1 (hasVar z) + b1 (hasVar a) := by
          show 0 + b1 (hasVar y) + b1 (hasVar z) + b1 (hasVar a) = _
          omega
        have e2 : nvs (.app (.app y a) (.app z a)) = nvs y + b1 (hasVar a) + b1 (hasVar z || hasVar a) := rfl
        rw [e1, e2]
        have hy := b1_le (hasVar y)
        have hz : b1 (hasVar z) ≤ b1 (hasVar z || hasVar a) := by
          cases hasVar z <;> cases hasVar a <;> decide
        refine ⟨by omega, fun hs => ?_⟩
        have hs' : thdS y = true := hs
        have hy' : b1 (hasVar y) ≤ nvs y := by
          cases hv : hasVar y with
          | false => exact Nat.zero_le _
          | true => exact nvs_pos hs' hv
        omega
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by simp [tstep] at h

/-- **Count law, runs**: along an open head run the count drops by at most one in all, and not at all if the
end still has head `S`. -/
theorem nvs_trun : ∀ {n : Nat} {t v : Tm}, trun n t = some v →
    nvs t ≤ nvs v + 1 ∧ (thdS v = true → nvs t ≤ nvs v)
  | 0, t, v, h => by
    simp only [trun, Option.some.injEq] at h; subst h
    exact ⟨Nat.le_succ _, fun _ => Nat.le_refl _⟩
  | n + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        have st := nvs_tstep h1
        cases hs1 : thdS t₁ with
        | false =>
          cases n with
          | zero => simp only [trun, Option.some.injEq] at h; subst h; exact st
          | succ k => simp [trun, hs1] at h
        | true =>
          have ih := nvs_trun h
          have := st.2 hs1
          exact ⟨by have := ih.1; omega, fun hv => by have := ih.2 hv; omega⟩

/-- A term with head `S` and at least three arguments has a head step. -/
theorem tstep_of_nargs : ∀ {u : Tm}, thdS u = true → 3 ≤ nargs u → ∃ u', tstep u = some u'
  | .app f a, hs, hn => by
    rw [MultiCounter.tstep_app]
    cases hf : tstep f with
    | some f' => exact ⟨_, rfl⟩
    | none =>
      have hs' : thdS f = true := hs
      match f, hs', hf, hn with
      | .app (.app .S y) z, _, _, _ => exact ⟨_, rfl⟩
      | .app (.app (.app g q) y) z, hs', hf, hn =>
        exfalso
        obtain ⟨u', hu⟩ := tstep_of_nargs (u := .app (.app (.app g q) y) z) hs'
          (by show 3 ≤ nargs g + 1 + 1 + 1; omega)
        rw [hu] at hf; cases hf
      | .S, _, _, hn | .K, _, _, hn | .I, _, _, hn | .x _, _, _, hn =>
        exact absurd hn (by show ¬ 3 ≤ 0 + 1; omega)
      | .app .S _, _, _, hn | .app .K _, _, _, hn | .app .I _, _, _, hn | .app (.x _) _, _, _, hn =>
        exact absurd hn (by show ¬ 3 ≤ 0 + 1 + 1; omega)
      | .app (.app .K _) _, hs', _, _ | .app (.app .I _) _, hs', _, _ | .app (.app (.x _) _) _, hs', _, _ =>
        exact Bool.noConfusion (show false = true from hs')
  | .S, _, hn | .K, _, hn | .I, _, hn | .x _, _, hn => absurd hn (by show ¬ 3 ≤ 0; omega)

/-- **The tail is never read**: if the prefix `u` has at least three variable-carrying spine arguments, an open
head run from `u l…` runs inside `u`. -/
theorem trun_inside (l : List Tm) : ∀ {n : Nat} {u E : Tm}, 3 ≤ nvs u → trun n (ton u l) = some E →
    ∃ m u', trun m u = some u' ∧ E = ton u' l
  | 0, u, E, _, h => by
    simp only [trun, Option.some.injEq] at h
    exact ⟨0, u, rfl, h.symm⟩
  | n + 1, u, E, hc, h => by
    cases hs : thdS u with
    | false => simp [trun, thdS_ton, hs] at h
    | true =>
      obtain ⟨u1, h1⟩ := tstep_of_nargs hs (Nat.le_trans hc (nvs_le_nargs u))
      simp only [trun, thdS_ton, hs, tstep_ton h1 l, if_true, Option.bind_some] at h
      cases hs1 : thdS u1 with
      | false =>
        cases n with
        | zero =>
          simp only [trun, Option.some.injEq] at h
          exact ⟨1, u1, by simp only [trun, hs, h1, if_true, Option.bind_some], h.symm⟩
        | succ k => simp [trun, thdS_ton, hs1] at h
      | true =>
        obtain ⟨m, u', hm, he⟩ := trun_inside l (Nat.le_trans hc ((nvs_tstep h1).2 hs1)) h
        exact ⟨m + 1, u', by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hm, he⟩

/-- **Spectator tail.**  If the prefix `U` reaches, in `m ≤ L` steps, a term with at least three
variable-carrying spine arguments, then an `L`-step open head run from `U l…` ends at `u' l…` with `u'` reached
from `U`, and `u'` still has at least two variable-carrying spine arguments. -/
theorem spectator {U E um : Tm} {l : List Tm} {L m : Nat} (hm : trun m U = some um) (hml : m ≤ L)
    (hc : 3 ≤ nvs um) (hr : trun L (ton U l) = some E) :
    ∃ m' u', trun m' U = some u' ∧ E = ton u' l ∧ 2 ≤ nvs u' := by
  obtain ⟨n, rfl⟩ : ∃ n, L = m + n := ⟨L - m, by omega⟩
  rw [trun_add, trun_ton l hm, Option.bind_some] at hr
  obtain ⟨m2, u', h2, he⟩ := trun_inside l hc hr
  refine ⟨m + m2, u', ?_, he, ?_⟩
  · rw [trun_add, hm, Option.bind_some]; exact h2
  · have := (nvs_trun h2).1; omega

/-- Variable-carrying entries of a list. -/
def cnt : List Tm → Nat
  | [] => 0
  | a :: l => b1 (hasVar a) + cnt l

theorem cnt_snoc (a : Tm) : ∀ l : List Tm, cnt (l ++ [a]) = cnt l + b1 (hasVar a)
  | [] => by show b1 (hasVar a) + 0 = 0 + b1 (hasVar a); omega
  | b :: l => by
    show b1 (hasVar b) + cnt (l ++ [a]) = b1 (hasVar b) + cnt l + b1 (hasVar a)
    rw [cnt_snoc a l]; omega

theorem nvs_targs : ∀ t : Tm, nvs t = cnt (targs t)
  | .app f a => by
    show nvs f + b1 (hasVar a) = cnt (targs f ++ [a])
    rw [cnt_snoc, nvs_targs f]
  | .S | .K | .I | .x _ => rfl

theorem targs_free (j : Nat) : ∀ t : Tm, occ j t = false → ∀ a ∈ targs t, occ j a = false
  | .app f b, h, a, ha => by
    simp only [occ, Bool.or_eq_false_iff] at h
    have ha' : a ∈ targs f ++ [b] := ha
    rcases List.mem_append.1 ha' with h1 | h1
    · exact targs_free j f h.1 a h1
    · cases h1 with
      | head => exact h.2
      | tail _ h2 => cases h2
  | .S, _, _, ha | .K, _, _, ha | .I, _, _, ha | .x _, _, _, ha => by cases ha

/-- Two splittings of one list at the first marked entry agree. -/
theorem split_marker {α : Type} (P : α → Bool) : ∀ (l1 l2 : List α) (a b : α) (r1 r2 : List α),
    (∀ x ∈ l1, P x = false) → (∀ x ∈ l2, P x = false) → P a = true → P b = true →
    l1 ++ a :: r1 = l2 ++ b :: r2 → l1 = l2 ∧ a = b
  | [], [], a, b, r1, r2, _, _, _, _, e => by
    have e' : a :: r1 = b :: r2 := e
    injection e' with e1 _
    exact ⟨rfl, e1⟩
  | [], c :: l2, a, b, r1, r2, _, h2, ha, _, e => by
    have e' : a :: r1 = c :: (l2 ++ b :: r2) := e
    injection e' with e1 _
    rw [e1, h2 c (.head _)] at ha; cases ha
  | c :: l1, [], a, b, r1, r2, h1, _, _, hb, e => by
    have e' : c :: (l1 ++ a :: r1) = b :: r2 := e
    injection e' with e1 _
    rw [← e1, h1 c (.head _)] at hb; cases hb
  | c :: l1, c' :: l2, a, b, r1, r2, h1, h2, ha, hb, e => by
    have e' : c :: (l1 ++ a :: r1) = c' :: (l2 ++ b :: r2) := e
    injection e' with e1 e2
    obtain ⟨e3, e4⟩ := split_marker P l1 l2 a b r1 r2 (fun x hx => h1 x (.tail _ hx))
      (fun x hx => h2 x (.tail _ hx)) ha hb e2
    exact ⟨by rw [e1, e3], e4⟩

/-- **A slot behind three variable-carrying arguments is inert.**  Let the template of a phase be `u0 h post…`,
and let slot `j` (non-degenerate context) occur in `h` but not in `u0` (which also does not mention `Z`).  If the
prefix of the block start reaches, within the block's length, a term with at least three variable-carrying spine
arguments, then a passing block test forces `wr j = rd j`; moreover the template prefix at the block end has at
least two variable-carrying spine arguments. -/
theorem deep_slot_inert (c : KCert) (p : Phase) {u0 h : Tm} {post : List Tm} {m : Nat} {um : Tm}
    (htop : p.top = ton u0 (h :: post)) (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j))
    (hou : occ j u0 = false) (hok : occ c.k u0 = false) (hoh : occ j h = true)
    (hm : trun m (subst (sr c p) u0) = some um) (hml : m ≤ p.blockLen) (hc : 3 ≤ nvs um)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.wrAt j = p.rdAt j ∧ 2 ≤ nvs (subst (sw c p) u0) := by
  have e1 : c.blockStart p = ton (subst (sr c p) u0) (subst (sr c p) h :: post.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]; rfl
  have e2 : c.blockEnd p =
      ton (subst (sw c p) u0) (subst (sw c p) h :: (post.map (subst (sw c p)) ++ p.push)) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]; rfl
  rw [e1] at hb
  obtain ⟨m', u', h1, hE, hc2⟩ := spectator hm hml hc hb
  rw [e2] at hE
  have ht := congrArg targs hE
  rw [targs_ton, targs_ton] at ht
  have fU : occ j (subst (sr c p) u0) = false :=
    occ_subK_free c.k _ _ _ j hj u0 hou (Or.inr hok)
  have fu' : occ j u' = false := by
    cases hq : occ j u' with
    | false => rfl
    | true => have := occ_trun j h1 hq; rw [fU] at this; cases this
  have fU' : occ j (subst (sw c p) u0) = false :=
    occ_subK_free c.k _ _ _ j hj u0 hou (Or.inr hok)
  have oH : occ j (subst (sr c p) h) = true :=
    occ_subst_of j _ h j hoh (by
      simp only [sr, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _)
  have oH' : occ j (subst (sw c p) h) = true :=
    occ_subst_of j _ h j hoh (by
      simp only [sw, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _)
  obtain ⟨e3, e4⟩ := split_marker (occ j) _ _ _ _ _ _ (targs_free j _ fU') (targs_free j _ fu') oH' oH ht
  have key := subst_eq_occ h e4 hoh
  simp only [sw, sr, subK, if_pos hj] at key
  refine ⟨itrT_inj hn _ _ _ key, ?_⟩
  rw [nvs_targs, e3, ← nvs_targs]; exact hc2

/-- **`CBlock`'s driver context admits no slot directly behind the written one.**  With the driver (slot 0) of
context `S (S [·]) S` and the template `g Y H post…` (slots 0, 1, 2 as bare variables, `Y` unopened at the block
start), the block test fails for every block length `≥ 1`, every write depth, and every `zn`, `push`: after the
first step the prefix `S g' Y (S Y)` has three variable-carrying arguments, so `H` is a spectator and the prefix
would have to end as `g' Y⁺` with a single argument. -/
theorem cblock_third_slot (c : KCert) (p : Phase) {post : List Tm}
    (htop : p.top = ton (.app (.x 0) (.x 1)) (.x 2 :: post)) (hk : 2 < c.k)
    (hcx : c.cx 0 = .app (.app .S (.app .S (.x 0))) .S) (hn : NonDeg (c.cx 2))
    (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0) (hr1 : p.rdAt 1 = 0) (hbl : 1 ≤ p.blockLen) :
    trun p.blockLen (c.blockStart p) ≠ some (c.blockEnd p) := by
  intro hb
  have hk0 : 0 < c.k := by omega
  have hk1 : 1 < c.k := by omega
  have s0 : subst (sr c p) (.app (.x 0) (.x 1)) =
      .app (.app (.app .S (.app .S (.x 0))) .S) (.x 1) := by
    show Tm.app (sr c p 0) (sr c p 1) = _
    have a0 : sr c p 0 = .app (.app .S (.app .S (.x 0))) .S := by
      simp only [sr, subK, if_pos hk0, hr0, hcx]; rfl
    have a1 : sr c p 1 = .x 1 := by
      simp only [sr, subK, if_pos hk1, hr1]; rfl
    rw [a0, a1]
  have hm : trun 1 (subst (sr c p) (.app (.x 0) (.x 1))) =
      some (.app (.app (.app .S (.x 0)) (.x 1)) (.app .S (.x 1))) := by rw [s0]; rfl
  have hok : occ c.k (.app (.x 0) (.x 1)) = false := by
    show (decide (0 = c.k) || decide (1 = c.k)) = false
    rw [decide_eq_false (Nat.ne_of_lt hk0), decide_eq_false (Nat.ne_of_lt hk1)]; rfl
  obtain ⟨_, h2⟩ := deep_slot_inert c p htop 2 hk hn rfl hok (by simp [occ]) hm hbl (by decide) hb
  have h3 : nvs (subst (sw c p) (.app (.x 0) (.x 1))) ≤ 1 := by
    have a0 : sw c p 0 = .x 0 := by simp only [sw, subK, if_pos hk0, hw0]; rfl
    show nvs (Tm.app (sw c p 0) (sw c p 1)) ≤ 1
    rw [a0]
    show 0 + b1 (hasVar (sw c p 1)) ≤ 1
    have := b1_le (hasVar (sw c p 1)); omega
  omega


/-! ## The breed of `c15` with a third slot behind the constant (template `g Y W H …`)

Here the prefix `S S g' Y W` of the block start has only two variable-carrying arguments, so `spectator` does not
apply at once.  After four steps the prefix is `W N P` (`N = g' Y W`, `P = Y' W N`): a closed term applied to two
variable-headed items.  From there either the closed part inserts a third variable-carrying argument (and the tail
is a spectator), or it only merges the two items (`S a i1 i2 → a i2 (i1 i2)`), keeping them variable-headed, until
`S i1 i2 H … → i1 H (i2 H) …`, where the run stops with `H` unchanged. -/

/-- The head is a variable. -/
def tvh : Tm → Bool
  | .x _ => true
  | .app f _ => tvh f
  | _ => false

theorem thdS_of_tvh : ∀ {t : Tm}, tvh t = true → thdS t = false
  | .x _, _ => rfl
  | .app f _, h => thdS_of_tvh (t := f) h
  | .S, h | .K, h | .I, h => by cases h

theorem hasVar_of_tvh : ∀ {t : Tm}, tvh t = true → hasVar t = true
  | .x _, _ => rfl
  | .app f a, h => by
    show (hasVar f || hasVar a) = true
    rw [hasVar_of_tvh (t := f) h]; rfl
  | .S, h | .K, h | .I, h => by cases h

theorem occ_of_closed (j : Nat) : ∀ {t : Tm}, hasVar t = false → occ j t = false
  | .app f a, h => by
    have h' : (hasVar f || hasVar a) = false := h
    have hf : hasVar f = false := by revert h'; cases hasVar f <;> cases hasVar a <;> decide
    have ha : hasVar a = false := by revert h'; cases hasVar f <;> cases hasVar a <;> decide
    show (occ j f || occ j a) = false
    rw [occ_of_closed j hf, occ_of_closed j ha]; rfl
  | .S, _ | .K, _ | .I, _ => rfl
  | .x _, h => by cases h

theorem hasVar_cl : ∀ t : Term, hasVar (cl t) = false
  | .S | .K | .I => rfl
  | .app f a => by
    show (hasVar (cl f) || hasVar (cl a)) = false
    rw [hasVar_cl f, hasVar_cl a]; rfl

/-- A head step of a closed term gives a closed term. -/
theorem closed_tstep : ∀ {t t' : Tm}, tstep t = some t' → hasVar t = false → hasVar t' = false
  | .app f a, t', h, hc => by
    have hc' : (hasVar f || hasVar a) = false := hc
    have cf : hasVar f = false := by revert hc'; cases hasVar f <;> cases hasVar a <;> decide
    have ca : hasVar a = false := by revert hc'; cases hasVar f <;> cases hasVar a <;> decide
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      show (hasVar f' || hasVar a) = false
      rw [closed_tstep hf cf, ca]; rfl
    | none =>
      rw [hf] at h
      match f, h, cf with
      | .app (.app .S y) z, h, cf =>
        simp only [Option.some.injEq] at h; subst h
        have cf' : (hasVar y || hasVar z) = false := cf
        show ((hasVar y || hasVar a) || (hasVar z || hasVar a)) = false
        rw [ca]
        revert cf'; cases hasVar y <;> cases hasVar z <;> decide
      | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
      | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
      | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
      | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-- A term with head `S` and no head step is `S`, `S a` or `S a b`. -/
theorem shape_of_stuck : ∀ {C : Tm}, thdS C = true → tstep C = none →
    C = .S ∨ (∃ a, C = .app .S a) ∨ ∃ a b, C = .app (.app .S a) b
  | .S, _, _ => Or.inl rfl
  | .app .S a, _, _ => Or.inr (Or.inl ⟨a, rfl⟩)
  | .app (.app .S a) b, _, _ => Or.inr (Or.inr ⟨a, b, rfl⟩)
  | .app (.app (.app f q) y) z, hs, ht => by
    exfalso
    obtain ⟨u', hu⟩ := tstep_of_nargs (u := .app (.app (.app f q) y) z) hs
      (by show 3 ≤ nargs f + 1 + 1 + 1; omega)
    rw [hu] at ht; cases ht
  | .K, hs, _ | .I, hs, _ | .x _, hs, _ => by cases hs
  | .app .K _, hs, _ | .app .I _, hs, _ | .app (.x _) _, hs, _ => by cases hs
  | .app (.app .K _) _, hs, _ | .app (.app .I _) _, hs, _ | .app (.app (.x _) _) _, hs, _ => by cases hs

/-- **Two variable-headed items behind a closed term.**  An open head run from `C i1 i2 H l…`, with `C` closed
and `i1`, `i2` variable-headed and free of `x j`, ends at `pre H l'…` with `pre` free of `x j`: the entry `H` is
never changed. -/
theorem two_items (j : Nat) (H : Tm) (l : List Tm) : ∀ (n : Nat) (C i1 i2 E : Tm), hasVar C = false →
    tvh i1 = true → tvh i2 = true → occ j i1 = false → occ j i2 = false →
    trun n (ton (.app (.app C i1) i2) (H :: l)) = some E →
    ∃ pre l', E = ton pre (H :: l') ∧ occ j pre = false
  | 0, C, i1, i2, E, hC, _, _, o1, o2, h => by
    simp only [trun, Option.some.injEq] at h
    refine ⟨_, l, h.symm, ?_⟩
    show (occ j C || occ j i1 || occ j i2) = false
    rw [occ_of_closed j hC, o1, o2]; rfl
  | n + 1, C, i1, i2, E, hC, v1, v2, o1, o2, h => by
    cases hs : thdS C with
    | false =>
      have hs2 : thdS (ton (.app (.app C i1) i2) (H :: l)) = false := by rw [thdS_ton]; exact hs
      simp [trun, hs2] at h
    | true =>
      have hs2 : thdS (ton (.app (.app C i1) i2) (H :: l)) = true := by rw [thdS_ton]; exact hs
      cases hC1 : tstep C with
      | some C' =>
        have st : tstep (ton (.app (.app C i1) i2) (H :: l)) = some (ton (.app (.app C' i1) i2) (H :: l)) :=
          tstep_ton (tstep_ton hC1 [i1, i2]) (H :: l)
        simp only [trun, hs2, st, if_true, Option.bind_some] at h
        exact two_items j H l n C' i1 i2 E (closed_tstep hC1 hC) v1 v2 o1 o2 h
      | none =>
        rcases shape_of_stuck hs hC1 with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
        · have st : tstep (ton (.app (.app .S i1) i2) (H :: l)) =
              some (ton (.app (.app i1 H) (.app i2 H)) l) :=
            tstep_ton (t := .app (.app (.app .S i1) i2) H) rfl l
          simp only [trun, hs2, st, if_true, Option.bind_some] at h
          cases n with
          | zero =>
            simp only [trun, Option.some.injEq] at h
            exact ⟨i1, .app i2 H :: l, h.symm, o1⟩
          | succ k =>
            have hv : thdS (ton (.app (.app i1 H) (.app i2 H)) l) = false := by
              rw [thdS_ton]; exact thdS_of_tvh v1
            simp [trun, hv] at h
        · have st : tstep (ton (.app (.app (.app .S a) i1) i2) (H :: l)) =
              some (ton (.app (.app a i2) (.app i1 i2)) (H :: l)) := tstep_ton rfl (H :: l)
          simp only [trun, hs2, st, if_true, Option.bind_some] at h
          refine two_items j H l n a i2 (.app i1 i2) E hC v2 v1 o2 ?_ h
          show (occ j i1 || occ j i2) = false
          rw [o1, o2]; rfl
        · have hC' : (hasVar a || hasVar b) = false := hC
          have ca : hasVar a = false := by revert hC'; cases hasVar a <;> cases hasVar b <;> decide
          have cb : hasVar b = false := by revert hC'; cases hasVar a <;> cases hasVar b <;> decide
          have st : tstep (ton (.app (.app (.app (.app .S a) b) i1) i2) (H :: l)) =
              some (ton (.app (.app (.app a i1) (.app b i1)) i2) (H :: l)) :=
            tstep_ton (tstep_ton (t := .app (.app (.app .S a) b) i1) rfl [i2]) (H :: l)
          simp only [trun, hs2, st, if_true, Option.bind_some] at h
          have e : nvs (.app (.app (.app a i1) (.app b i1)) i2) =
              nvs a + b1 (hasVar i1) + b1 (hasVar b || hasVar i1) + b1 (hasVar i2) := rfl
          have hc3 : 3 ≤ nvs (.app (.app (.app a i1) (.app b i1)) i2) := by
            rw [e, hasVar_of_tvh v1, hasVar_of_tvh v2, Bool.or_true]
            show 3 ≤ nvs a + 1 + 1 + 1
            omega
          obtain ⟨m, u', hm, he⟩ := trun_inside (H :: l) hc3 h
          refine ⟨u', l, he, ?_⟩
          cases hq : occ j u' with
          | false => rfl
          | true =>
            have h0 := occ_trun j hm hq
            have h1 : occ j (.app (.app (.app a i1) (.app b i1)) i2) = false := by
              show ((occ j a || occ j i1) || (occ j b || occ j i1) || occ j i2) = false
              rw [occ_of_closed j ca, occ_of_closed j cb, o1, o2]; rfl
            rw [h1] at h0; cases h0

/-- If the block end is `pre (H at read depth) l'…` with `pre` free of the slot, the slot is written as read. -/
theorem marker_end (c : KCert) (p : Phase) {u0 h pre : Tm} {post l' : List Tm}
    (htop : p.top = ton u0 (h :: post)) (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j))
    (hou : occ j u0 = false) (hok : occ c.k u0 = false) (hoh : occ j h = true)
    (hE : c.blockEnd p = ton pre (subst (sr c p) h :: l')) (hpre : occ j pre = false) :
    p.wrAt j = p.rdAt j := by
  have e2 : c.blockEnd p =
      ton (subst (sw c p) u0) (subst (sw c p) h :: (post.map (subst (sw c p)) ++ p.push)) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton, ton_append]; rfl
  rw [e2] at hE
  have ht := congrArg targs hE
  rw [targs_ton, targs_ton] at ht
  have fU' : occ j (subst (sw c p) u0) = false :=
    occ_subK_free c.k _ _ _ j hj u0 hou (Or.inr hok)
  have oH : occ j (subst (sr c p) h) = true :=
    occ_subst_of j _ h j hoh (by
      simp only [sr, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _)
  have oH' : occ j (subst (sw c p) h) = true :=
    occ_subst_of j _ h j hoh (by
      simp only [sw, subK, if_pos hj]
      exact occ_itrT j _ _ hn.1 (by simp [occ]) _)
  obtain ⟨_, e4⟩ := split_marker (occ j) _ _ _ _ _ _ (targs_free j _ fU') (targs_free j _ hpre) oH' oH ht
  have key := subst_eq_occ h e4 hoh
  simp only [sw, sr, subK, if_pos hj] at key
  exact itrT_inj hn _ _ _ key

/-- The first four steps of the block of the breed: `S S g' (S S Y') W → W N P`. -/
theorem breed_prefix (W : Tm) : ∀ k, k < 4 → ∃ u,
    trun k (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) (.x 1))) W) = some u ∧ thdS u = true
  | 0, _ => ⟨_, rfl, rfl⟩
  | 1, _ => ⟨_, rfl, rfl⟩
  | 2, _ => ⟨_, rfl, rfl⟩
  | 3, _ => ⟨_, rfl, rfl⟩
  | k + 4, h => absurd h (by omega)

theorem breed_prefix4 (W : Tm) :
    trun 4 (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) (.x 1))) W) =
      some (.app (.app W (.app (.app (.x 0) (.app (.app .S .S) (.x 1))) W))
        (.app (.app (.x 1) W) (.app (.app (.x 0) (.app (.app .S .S) (.x 1))) W))) := rfl

/-- **The breed of `c15` with a third slot behind the constant.**  For slots 0 (driver) and 1 of context `SS[·]`,
a template `g Y W H post…` with ANY closed constant `W`, and `Y` read one layer deep: a passing block test forces
`wr 2 = rd 2`. -/
theorem breed_third_slot (c : KCert) (p : Phase) (W : Term) {post : List Tm}
    (htop : p.top = ton (.app (.app (.app (.x 0) (.x 1)) (cl W)) (.x 2)) post) (hk : 2 < c.k)
    (hc0 : c.cx 0 = Ex15.D) (hc1 : c.cx 1 = Ex15.D) (hn : NonDeg (c.cx 2))
    (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0) (hr1 : p.rdAt 1 = 1)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : p.wrAt 2 = p.rdAt 2 := by
  have hk0 : 0 < c.k := by omega
  have hk1 : 1 < c.k := by omega
  have htop' : p.top = ton (.app (.app (.x 0) (.x 1)) (cl W)) (.x 2 :: post) := htop
  have a0 : sr c p 0 = .app (.app .S .S) (.x 0) := by
    simp only [sr, subK, if_pos hk0, hr0, hc0]; rfl
  have a1 : sr c p 1 = .app (.app .S .S) (.x 1) := by
    simp only [sr, subK, if_pos hk1, hr1, hc1]; rfl
  have e1 : c.blockStart p = ton (.app (.app (.app (.app .S .S) (.x 0)) (.app (.app .S .S) (.x 1))) (cl W))
      (subst (sr c p) (.x 2) :: post.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop', MultiCounter.subst_ton]
    show ton (.app (.app (sr c p 0) (sr c p 1)) (subst (sr c p) (cl W))) _ = _
    rw [a0, a1, MultiCounter.subst_cl]; rfl
  have hok : occ c.k (.app (.app (.x 0) (.x 1)) (cl W)) = false := by
    show ((decide (0 = c.k) || decide (1 = c.k)) || occ c.k (cl W)) = false
    rw [decide_eq_false (Nat.ne_of_lt hk0), decide_eq_false (Nat.ne_of_lt hk1), occ_cl]; rfl
  have hou : occ 2 (.app (.app (.x 0) (.x 1)) (cl W)) = false := by
    show ((decide (0 = 2) || decide (1 = 2)) || occ 2 (cl W)) = false
    rw [occ_cl]; rfl
  rw [e1] at hb
  have key : ∃ pre l', c.blockEnd p = ton pre (subst (sr c p) (.x 2) :: l') ∧ occ 2 pre = false := by
    rcases Nat.lt_or_ge p.blockLen 4 with hlt | hge
    · exfalso
      obtain ⟨u, hu, hsu⟩ := breed_prefix (cl W) _ hlt
      rw [trun_ton _ hu] at hb
      injection hb with hb
      have e2 : c.blockEnd p = ton (.app (.app (sw c p 0) (sw c p 1)) (subst (sw c p) (cl W)))
          (subst (sw c p) (.x 2) :: (post.map (subst (sw c p)) ++ p.push)) := by
        show ton (subst (sw c p) p.top) p.push = _
        rw [htop', MultiCounter.subst_ton, ton_append]; rfl
      have hh := congrArg thdS hb
      rw [thdS_ton, hsu] at hh
      have b0 : sw c p 0 = .x 0 := by simp only [sw, subK, if_pos hk0, hw0]; rfl
      have hd0 : thdS (c.blockEnd p) = thdS (sw c p 0) := by rw [e2, thdS_ton]; rfl
      rw [hd0, b0] at hh
      exact Bool.noConfusion (show true = false from hh)
    · obtain ⟨n, hn4⟩ : ∃ n, p.blockLen = 4 + n := ⟨p.blockLen - 4, by omega⟩
      rw [hn4, trun_add, trun_ton _ (breed_prefix4 (cl W)), Option.bind_some] at hb
      obtain ⟨pre, l', hE, hp⟩ := two_items 2 _ _ n _ _ _ _ (hasVar_cl W) rfl rfl
        (by show ((decide (0 = 2) || (false || decide (1 = 2))) || occ 2 (cl W)) = false
            rw [occ_cl]; rfl)
        (by show ((decide (1 = 2) || occ 2 (cl W)) ||
              ((decide (0 = 2) || (false || decide (1 = 2))) || occ 2 (cl W))) = false
            rw [occ_cl]; rfl) hb
      exact ⟨pre, l', hE, hp⟩
  obtain ⟨pre, l', hE, hp⟩ := key
  exact marker_end c p htop' 2 hk hn hou hok rfl hE hp

/-! ## Outcome (i) for the three-slot breed -/

/-- The class `Breed3`: slots 0 and 1 have context `SS[·]`; at every phase the driver is slot 0, the template is
`g Y W H post…` (some closed constant `W`; slots 0, 1, 2 bare; no slot variable in `post`), and the block reads `Y`
one layer deep. -/
def Breed3 (c : KCert) : Prop :=
  2 < c.k ∧ c.cx 0 = Ex15.D ∧ c.cx 1 = Ex15.D ∧
  ∀ i, (c.ph i).drv = 0 ∧ (c.ph i).rdAt 1 = 1 ∧
    ∃ (W : Term) (post : List Tm),
      (c.ph i).top = ton (.app (.app (.app (.x 0) (.x 1)) (cl W)) (.x 2)) post ∧
      ∀ a ∈ post, ∀ j, j < c.k → occ j a = false

/-- **Outcome (i), class `Breed3`**: no `Breed3` certificate, on any term, is genuinely coupled: slot 1 is frozen
(`frozen_block`) and slot 2 is inert (`breed_third_slot`), for every constant `W`. -/
theorem breed3_not_genuine (c : KCert) (t : Term) (hB : Breed3 c) : ¬ GenuineCoupled c t := by
  intro ⟨hc, i, j, hj, hg⟩
  obtain ⟨hk, hc0, hc1, hall⟩ := hB
  obtain ⟨hjd, hw, ho, hn, _, _⟩ := (genuineCoupledAt_iff c hc i j hj).1 hg
  obtain ⟨hdrv, hr1, W, post, htop, hpost⟩ := hall (i + 1)
  obtain ⟨hd, hb, hrd, hwd, _⟩ := c.phaseOk_all hc (i + 1)
  have hrd0 := hrd
  have hwd0 := hwd
  rw [hdrv] at hjd hrd0 hwd0
  have e : (c.ph (i + 1)).wrAt j = (c.ph (i + 1)).rdAt j := by
    rw [htop] at ho
    rcases occ_ton_inv j post _ ho with h1 | ⟨a, ha, h2⟩
    · have h1' : (((decide (0 = j) || decide (1 = j)) || occ j (cl W)) || decide (2 = j)) = true := h1
      rw [occ_cl, Bool.or_false, decide_eq_false (fun h => hjd h.symm), Bool.false_or] at h1'
      by_cases h1j : 1 = j
      · subst h1j
        have htop2 : (c.ph (i + 1)).top =
            ton (.app (.app (.x (c.ph (i + 1)).drv) (.x 1)) (cl W)) (.x 2 :: post) := by
          rw [hdrv]; exact htop
        obtain ⟨f1, _⟩ := frozen_block c (c.ph (i + 1)) htop2 hd (by rw [hdrv]; exact hc0) hrd hwd
          (by rw [hdrv]; rfl) (occ_cl _ W)
          (fun a ha => by
            cases ha with
            | head => rw [hdrv]; rfl
            | tail _ h' => exact hpost a h' _ hd) hb
        have key : sw c (c.ph (i + 1)) 1 = sr c (c.ph (i + 1)) 1 := f1
        simp only [sw, sr, subK, if_pos hj] at key
        exact itrT_inj hn _ _ _ key
      · rw [decide_eq_false h1j, Bool.false_or] at h1'
        have h2j : 2 = j := of_decide_eq_true h1'
        subst h2j
        exact breed_third_slot c _ W htop hk hc0 hc1 hn hrd0 hwd0 hr1 hb
    · rw [hpost a ha j hj] at h2; cases h2
  rw [e, Nat.sub_self] at hw
  exact absurd hw (Nat.not_succ_le_zero 0)

/-- A checked member of `Breed3`: `c15`'s shape with the constant `W = S` and a third slot behind it.  The block
is `S S g' (S S Y') S H → g' (S S Y') S H (Y' S (g' (S S Y') S) H)` (5 steps, `H` unchanged); the frame is the
step `B Y S H → (SS Y) (SS Y) S H`. -/
def c3 : KCert where
  ctxs := [Ex15.D, Ex15.D, Ex15.D]
  bases := [Ex15.B, Ex15.B, Ex15.B]
  phases := [{ top := .app (.app (.app (.x 0) (.x 1)) .S) (.x 2), drv := 0, blockLen := 5, rd := [1, 1, 0],
               wr := [0, 1, 0], zn := .S,
               push := [.app (.app (.app (.x 1) .S) (.app (.app (.x 0) (.app (.app .S .S) (.x 1))) .S)) (.x 2)],
               frameLen := 1, cr := [0, 0, 0], src := [1, 1, 2], ex := [1, 1, 0], fz := .S, fpush := [] }]
  trLen := 0
  n0 := [0, 0, 0]
  z0 := Term.S

/-- `B B S B`, `B = S(SS)(SS)`: the round state of `c3` with all counters `0`. -/
def t3 : Term := Ex15.B ⬝ Ex15.B ⬝ S ⬝ Ex15.B

theorem check3 : check c3 t3 = true := by decide +kernel

theorem breed3_c3 : Breed3 c3 :=
  ⟨by decide, rfl, rfl, fun i => by
    rw [ph_one _ rfl i]
    exact ⟨rfl, rfl, S, [], rfl, fun a ha => by cases ha⟩⟩

/-- In `c3` the driver and the third slot are live. -/
theorem live_c3 : Live c3 0 (c3.ph 0).drv ∧ Live c3 0 2 := ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, rfl, rfl⟩⟩

/-- `Breed3` has a checked member with a live driver and a live third slot, and no member is genuinely coupled. -/
theorem c3_class : check c3 t3 = true ∧ Breed3 c3 ∧ Live c3 0 (c3.ph 0).drv ∧ Live c3 0 2 ∧
    ∀ (c : KCert) (t : Term), Breed3 c → ¬ GenuineCoupled c t :=
  ⟨check3, breed3_c3, live_c3.1, live_c3.2, breed3_not_genuine⟩

end OrbitImage.OrbitCouple
