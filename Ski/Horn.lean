import Ski.Gluing
import Ski.GluingK
open Term

/-!
# Horn: the twin-order dilemma at the certificate level (Goal H, steps 2 and 3)

HORN 2 (`h` after `j`), EXCLUDED in the jump configuration: `horn2_excluded`.  Let the next template have the
driver as its head variable and the coupled slot `j` (hole-keeping context) as a bare item, and let the next
driver be refilled with no extra layer (`ex drv' = 0`: the frame ends with a JUMP to `x (src drv')`).  If the
frame test holds, then NO split of the frame start's items puts every item holding `x (src drv')` behind every
item holding `x (src j)`.  Proof: `horn2_same_source` first derives `src j = src drv'` from such a split
(`Gluing.glue`: the item that jumps to the head glues onto itself every item ahead of it, and a slot term holds
one variable); but then the split says no item holds that variable, while the frame end's head is that variable
and head steps create no variable (`occ_trun`).  So the order "coupled slot's source ahead of the driver's
source" is impossible here: the last item holding `x (src j)` stands at or behind the first item holding
`x (src drv')`, and both variables occur among the frame start's items.
`horn2_same_source` is kept as the lemma; its hypotheses are jointly inconsistent (Wizard), so it certifies no
configuration by itself.  `horn2_excluded` needs no coupling hypothesis (any slot `j` with a `hasVar` context, `j = drv`
allowed): "the coupled slot" names the role, not a hypothesis.  CONTROL (`GluingK`): `glue` and `occ_trun` survive the
rules of `K` and `I`, and so does the exclusion (`horn2_excluded_K`, the same statement with `krun`): it carries no
`S`-specific content and does not decide the residual by the program's criterion.  Not covered: `ex drv' ≥ 1` (the frame end's head is the context's head, not a jump),
templates whose slot `j` is not a bare item.  `MultiCounter.Ex39.c39` satisfies the eight remaining hypotheses
(`ex drv' = 0`, driver at the head, `x 1` an item) with `src j = src drv'`; no instance here has `src j ≠ src drv'`.

STEP 3 AS THE GOAL MEANT IT (`cblock_third_slot` generalized to both orders): `cblock_block`, `cblock_two_bare`.
With the driver of context `u ↦ S (S u) S` (slot 0, read at one layer, written at none) at the head of any
template `x0 t0 t1 post…`, the block run takes exactly two steps and ends `x0 ⋆ S T0 ⋆ (T0 (S T0)) ⋆ …`: the
block test forces `blockLen = 2`, writes `S T0` into the first position and the RESIDUE `T0 (S T0)` into the
second (`cblock_block`).  So with two bare slots `x a`, `x b` in the first two positions, in either order and
even `a = b`, given `hasVar (cx b) ∨ wr b = 0`, the block test fails for every block length, write depth, `zn`
and `push` (`cblock_two_bare`; `cblock_third_slot` is the case `a = 1`, `b = 2`, with weaker hypotheses here).
What the second position CAN be: among bare variables only the rotating `Z = x k` (then `zn = T0 (S T0)`, as in
`CBlock.cb`); a COMPOUND second position may pass (Wizard's check: `top = x0 x1 (x2 x1)`, `zn = x1`,
`push = [x2 x1]` passes the block test, so the residue may be encoded in a compound template item).  Hence no
two bare slots stand among the driver's first two arguments; a twin of the driver (needed for genuine coupling,
`OrbitLaw.genuine_twin`) cannot be a bare second argument after a bare first one, [H] nor the bare first argument
(its term `itrT (S (S [·]) S) (x h) wr` is `x h` or headed by `S (S _)`, never `S ⋆ T0`); a twin NESTED in a
compound first or second position, or standing behind, is not covered.  [H] The open question is then the FRAME
of such a template refilling the driver from behind with `ex drv' ≥ 1`: the frame start `S (S B) S ⋆ …`
(`cr 0 = 1`) has the chain `S` at index 1, so `Dilemma.window` does not apply and the base `B` may supply
atom-headed steps.  Not covered: driver contexts other than `S (S [·]) S`; compound positions; the `hvb` case
`hasVar (cx b) = false ∧ wr b ≥ 1` (removable by hand, not in Lean).

HORN 3 (`h` before `j`): NO WEIGHT BEHIND A CLEAN WINDOW, a conditional law with no checked instance.
`horn3_excluded`: for some split of the block start `h i0 | i1 i2 | i3 rest…` with `Start (h i0) i1 i2 i3`, the
slot term `J` of `j` in `i3 :: rest`, `x j` a bare item of the template occurring in no other item nor in the
window, `hasVar (cx j)`, `j < k`, and the block test: the written term of slot `j` at the block end is `J`
itself (`InputBlind.input_unused` on the BLOCK run: `i3 :: rest` stands untouched).  `horn3_wr_eq_rd`: with a
`NonDeg` context, `wr j = rd j`, no coupling weight.  WHERE IT STANDS: in every checked certificate here (`c15`,
`c39`, `ofMulti c21` both phases, `CBlock.cb`) the block start has four items and every slot term is at index
≤ 2, so the law applies to none of them; the [H] bridge in `notes/P3-B-image.md` ("the jump leaves the slot at
index ≥ 3 of the next block start") is not proved and the instances go the other way.  So the residual of
horn 3 is exactly: the coupled slot WITHIN the first three items of the block start (the `CBlock.cb` shape,
coupling at the block), whose frame is horn 2 with `ex drv' ≥ 1` (open), or a split before the slot failing
`Start` (a chain among `h i0`, `i1`, `i2`, or an atom `i3` occurring in the window).  `horn3_atoms`/`atom_is_S`
price the slot's forward motion and are superseded where `Start` holds.  CONTROL: `flow_fails_K` — one instance:
a `K` step moves every item behind it forward by two with no atom step, so one-way flow (no `krun` form of
`horn3_atoms` is stated) and the last-argument law behind `horn3_excluded` (`RoutingLaw.routing_fails_K`) are
`S`-specific, unlike the gluing law (`GluingK.glue_K`).
-/

namespace Dilemma
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage.VarLaw (occ occ_ton occ_subst_of occ_itrT occ_trun occ_itrT_inv occ_app)
open FifthArg (chain lf Start)
open OrbitImage (hasVar NonDeg)
open OrbitImage.OrbitCouple (sr sw)
open RoundCert (subst fill)
local infixl:100 " ⋆ " => Tm.app

theorem thd_subst_var (σ : Nat → Tm) : ∀ (t : Tm) (v : Nat), thd t = .x v → thd (RoundCert.subst σ t) = thd (σ v)
  | .x w, v, h => by cases h; rfl
  | .app f a, v, h => thd_subst_var σ f v h
  | .S, v, h | .K, v, h | .I, v, h => by cases h

theorem mem_targs_subst (σ : Nat → Tm) : ∀ (t : Tm) (y : Tm), y ∈ targs t → RoundCert.subst σ y ∈ targs (RoundCert.subst σ t)
  | .app f a, y, hy => by
    have hy' : y ∈ targs f ++ [a] := hy
    show RoundCert.subst σ y ∈ targs (RoundCert.subst σ f) ++ [RoundCert.subst σ a]
    rcases List.mem_append.1 hy' with h1 | h1
    · exact List.mem_append.2 (Or.inl (mem_targs_subst σ f y h1))
    · rw [List.mem_singleton.1 h1]; simp
  | .S, _, hy | .K, _, hy | .I, _, hy | .x _, _, hy => by cases hy

theorem mem_targs_ton {y h : Tm} : ∀ (l : List Tm), y ∈ targs h → y ∈ targs (ton h l)
  | [], hy => hy
  | a :: l, hy => mem_targs_ton l (by show y ∈ targs h ++ [a]; exact List.mem_append.2 (Or.inl hy))

/-- **Horn 2 at the certificate level: same source.**  Let the next template have the driver as its head
variable and the coupled slot `j` (hole-keeping context) as a bare item, let the next driver be refilled with no extra layer
(`ex drv' = 0`, so the frame ends with a JUMP to `x (src drv')`), and let the frame start put every item holding
`x (src drv')` behind every item holding `x (src j)`.  If the frame test holds, then `src j = src drv'`: the
coupled slot and the next driver are refilled from the SAME source.  (Vacuous: the hypotheses are jointly
inconsistent, see `horn2_excluded`; kept as the lemma that proof uses.) -/
theorem horn2_same_source (c : KCert) (p q : Phase) (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : thdS (c.frameStart p) = true) (hd : q.drv < c.k) (hhead : thd q.top = .x q.drv) (hex : p.exAt q.drv = 0)
    (j : Nat) (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs q.top) {L M : List Tm} (hLM : targs (c.frameStart p) = L ++ M)
    (hL : ∀ s ∈ L, occ (p.srcAt q.drv) s = false) (hM : ∀ s ∈ M, occ (p.srcAt j) s = false) :
    p.srcAt j = p.srcAt q.drv := by
  -- the frame end has head x (src drv')
  have hhd : thd (c.frameEnd p q) = .x (p.srcAt q.drv) := by
    show thd (ton (RoundCert.subst _ q.top) p.fpush) = _
    rw [StallLaw.thd_ton, thd_subst_var _ q.top q.drv hhead]
    simp only [subK, if_pos hd, hex]; rfl
  -- the start is S applied to L ++ M
  have e0 : c.frameStart p = ton .S (L ++ M) := by
    have := TwinLaw.eq_ton (c.frameStart p)
    rw [FirstArrival.thd_S hs, hLM] at this; exact this
  rw [e0] at hf
  -- slot j's term is an item of the frame end and holds x (src j)
  have hitem : MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j) ∈ targs (c.frameEnd p q) := by
    have := mem_targs_subst (subK c.k (fun j => MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) p.fz) q.top _ hjt
    simp only [RoundCert.subst, subK, if_pos hj] at this
    exact mem_targs_ton _ this
  have hoj : occ (p.srcAt j) (MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) = true :=
    occ_itrT _ _ _ hv (by simp [occ]) _
  have := Gluing.glue hL hM hf hhd _ hitem hoj
  have := occ_itrT_inv _ _ _ _ this
  simp only [occ, decide_eq_true_eq] at this
  exact this

theorem occ_tonS (i : Nat) : ∀ (l : List Tm) (t : Tm), occ i t = false → occ i (ton t l) = true → ∃ s ∈ l, occ i s = true
  | [], t, h0, h => by simp [ton] at h; rw [h0] at h; exact absurd h (by simp)
  | a :: l, t, h0, h => by
    cases ha : occ i a with
    | true => exact ⟨a, List.mem_cons_self .., ha⟩
    | false =>
      have h1 : occ i (.app t a) = false := by simp [occ, h0, ha]
      obtain ⟨s, hs, hs'⟩ := occ_tonS i l (.app t a) h1 h
      exact ⟨s, List.mem_cons_of_mem _ hs, hs'⟩

theorem occ_of_thd_var : ∀ (t : Tm) (v : Nat), thd t = .x v → occ v t = true
  | .x w, v, ht => by cases ht; simp [occ]
  | .app f a, v, ht => OrbitImage.VarLaw.occ_app.2 (Or.inl (occ_of_thd_var f v ht))
  | .S, _, ht | .K, _, ht | .I, _, ht => by cases ht

/-- **Horn 2 is excluded** (jump configuration): the hypotheses of `horn2_same_source` are jointly inconsistent,
so no split of the frame start puts the driver's source behind the coupled slot's source. -/
theorem horn2_excluded (c : KCert) (p q : Phase) (hf : trun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : thdS (c.frameStart p) = true) (hd : q.drv < c.k) (hhead : thd q.top = .x q.drv) (hex : p.exAt q.drv = 0)
    (j : Nat) (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs q.top) {L M : List Tm}
    (hLM : targs (c.frameStart p) = L ++ M) (hL : ∀ s ∈ L, occ (p.srcAt q.drv) s = false)
    (hM : ∀ s ∈ M, occ (p.srcAt j) s = false) : False := by
  have heq := horn2_same_source c p q hf hs hd hhead hex j hj hv hjt hLM hL hM
  have hhd : thd (c.frameEnd p q) = .x (p.srcAt q.drv) := by
    show thd (ton (RoundCert.subst _ q.top) p.fpush) = _
    rw [StallLaw.thd_ton, thd_subst_var _ q.top q.drv hhead]
    simp only [subK, if_pos hd, hex]; rfl
  have h1 := occ_trun _ hf (occ_of_thd_var _ _ hhd)
  have e0 : c.frameStart p = ton .S (L ++ M) := by
    have := TwinLaw.eq_ton (c.frameStart p)
    rw [FirstArrival.thd_S hs, hLM] at this; exact this
  rw [e0] at h1
  obtain ⟨s, hs1, hs2⟩ := occ_tonS _ _ .S rfl h1
  rcases List.mem_append.1 hs1 with h2 | h2
  · rw [hL s h2] at hs2; exact absurd hs2 (by simp)
  · rw [heq] at hM; rw [hM s h2] at hs2; exact absurd hs2 (by simp)

/-! ## Horn 2 under the rules of K and I -/

/-- `horn2_same_source` with the rules of `K` and `I` (`krun`); the same inconsistency of hypotheses. -/
theorem horn2_same_source_K (c : KCert) (p q : Phase) (hf : OrbitImage.KControl.krun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : thdS (c.frameStart p) = true) (hd : q.drv < c.k) (hhead : thd q.top = .x q.drv) (hex : p.exAt q.drv = 0)
    (j : Nat) (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs q.top) {L M : List Tm} (hLM : targs (c.frameStart p) = L ++ M)
    (hL : ∀ s ∈ L, occ (p.srcAt q.drv) s = false) (hM : ∀ s ∈ M, occ (p.srcAt j) s = false) :
    p.srcAt j = p.srcAt q.drv := by
  -- the frame end has head x (src drv')
  have hhd : thd (c.frameEnd p q) = .x (p.srcAt q.drv) := by
    show thd (ton (RoundCert.subst _ q.top) p.fpush) = _
    rw [StallLaw.thd_ton, thd_subst_var _ q.top q.drv hhead]
    simp only [subK, if_pos hd, hex]; rfl
  -- the start is S applied to L ++ M
  have e0 : c.frameStart p = ton .S (L ++ M) := by
    have := TwinLaw.eq_ton (c.frameStart p)
    rw [FirstArrival.thd_S hs, hLM] at this; exact this
  rw [e0] at hf
  -- slot j's term is an item of the frame end and holds x (src j)
  have hitem : MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j) ∈ targs (c.frameEnd p q) := by
    have := mem_targs_subst (subK c.k (fun j => MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) p.fz) q.top _ hjt
    simp only [RoundCert.subst, subK, if_pos hj] at this
    exact mem_targs_ton _ this
  have hoj : occ (p.srcAt j) (MultiCert.itrT (c.cx j) (.x (p.srcAt j)) (p.exAt j)) = true :=
    occ_itrT _ _ _ hv (by simp [occ]) _
  have := GluingK.glue_K hL hM hf hhd _ hitem hoj
  have := occ_itrT_inv _ _ _ _ this
  simp only [occ, decide_eq_true_eq] at this
  exact this

/-- **The exclusion survives `K` and `I`**: `horn2_excluded` with `krun` in place of `trun` (via `GluingK.glue_K` and
`OrbitImage.KControl.occ_krun`). -/
theorem horn2_excluded_K (c : KCert) (p q : Phase) (hf : OrbitImage.KControl.krun p.frameLen (c.frameStart p) = some (c.frameEnd p q))
    (hs : thdS (c.frameStart p) = true) (hd : q.drv < c.k) (hhead : thd q.top = .x q.drv) (hex : p.exAt q.drv = 0)
    (j : Nat) (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs q.top) {L M : List Tm}
    (hLM : targs (c.frameStart p) = L ++ M) (hL : ∀ s ∈ L, occ (p.srcAt q.drv) s = false)
    (hM : ∀ s ∈ M, occ (p.srcAt j) s = false) : False := by
  have heq := horn2_same_source_K c p q hf hs hd hhead hex j hj hv hjt hLM hL hM
  have hhd : thd (c.frameEnd p q) = .x (p.srcAt q.drv) := by
    show thd (ton (RoundCert.subst _ q.top) p.fpush) = _
    rw [StallLaw.thd_ton, thd_subst_var _ q.top q.drv hhead]
    simp only [subK, if_pos hd, hex]; rfl
  have h1 := OrbitImage.KControl.occ_krun _ hf (occ_of_thd_var _ _ hhd)
  have e0 : c.frameStart p = ton .S (L ++ M) := by
    have := TwinLaw.eq_ton (c.frameStart p)
    rw [FirstArrival.thd_S hs, hLM] at this; exact this
  rw [e0] at h1
  obtain ⟨s, hs1, hs2⟩ := occ_tonS _ _ .S rfl h1
  rcases List.mem_append.1 hs1 with h2 | h2
  · rw [hL s h2] at hs2; exact absurd hs2 (by simp)
  · rw [heq] at hM; rw [hM s h2] at hs2; exact absurd hs2 (by simp)

/-! ## Horn 3 -/

/-- An atom-headed step whose result is still `S`-headed consumed the atom `S`. -/
theorem atom_is_S {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (ha : targs a = []) (hs₁ : thdS t₁ = true) : a = .S := by
  have hd := (TwinLaw.step_items hs ht h).1
  rw [FirstArrival.thd_S hs₁] at hd
  rcases (targs_nil_iff a).1 ha with e | e | e | ⟨i, e⟩
  · exact e
  · subst e; cases hd
  · subst e; cases hd
  · subst e; cases hd

/-- **Horn 3, the price of writing a deep slot.**  An item tracked from index `k` to index `2` (the third
argument's position, where a layer is born on it) passes through at least `k - 2` atom-headed steps. -/
theorem horn3_atoms {t u : Tm} {k s : Nat} (h : TrkA t k u 2 s) : k ≤ 2 + s := by
  have := trkA_forward h; omega


/-! ## Horn 3: no weight behind a clean window -/

theorem occ_ton_cases (j : Nat) : ∀ (l : List Tm) (t : Tm), occ j (ton t l) = true → occ j t = true ∨ ∃ y ∈ l, occ j y = true
  | [], t, h => Or.inl h
  | a :: l, t, h => by
    rcases occ_ton_cases j l (t ⋆ a) h with h1 | ⟨y, hy, h1⟩
    · rcases occ_app.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨a, by simp, h2⟩
    · exact Or.inr ⟨y, by simp [hy], h1⟩

theorem occ_of_mem_targs {j : Nat} {y t : Tm} (hy : y ∈ targs t) (h : occ j y = true) : occ j t = true :=
  SpecBound.occ_targs j t y hy h

/-- **Horn 3: no weight behind a clean window** (conditional; no checked certificate has a slot term at index ≥ 3).  Let the block start of a phase be
`h i0 i1 i2 i3 rest…` with `Start (h i0) i1 i2 i3` (none of `h i0`, `i1`, `i2` a chain; `i3`, if an atom, in none
of them), let the slot term `J` stand behind the window (`J ∈ i3 :: rest`) and `x j` occur in no other item nor
in the window, and let the block test hold.  If `x j` is an item of the template, then the written term of slot `j` at the block end IS `J`: the slot
was never touched. -/
theorem horn3_excluded (c : KCert) (p : Phase) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {h i0 i1 i2 i3 J : Tm} {rest : List Tm} (hfs : c.blockStart p = ton (h ⋆ i0 ⋆ i1 ⋆ i2 ⋆ i3) rest)
    (hst : Start (h ⋆ i0) i1 i2 i3) (hJ : J ∈ i3 :: rest) (hwin : occ j (h ⋆ i0 ⋆ i1 ⋆ i2) = false)
    (hrest : ∀ y ∈ i3 :: rest, y ≠ J → occ j y = false)
    (hj : j < c.k) (hv : OrbitImage.hasVar (c.cx j) = true) (hjt : Tm.x j ∈ targs p.top) :
    wrTerm c p j = J := by
  rw [hfs] at hb
  obtain ⟨u₀, h0, e⟩ := InputBlind.input_unused hst rest hb
  -- the written term is an item of the block end and holds x j
  have hitem : wrTerm c p j ∈ targs (c.blockEnd p) := by
    have := mem_targs_subst (subK c.k (fun j => MultiCert.itrT (c.cx j) (.x j) (p.wrAt j)) p.zn) p.top _ hjt
    simp only [RoundCert.subst, subK, if_pos hj] at this
    exact mem_targs_ton _ this
  have hocc : occ j (wrTerm c p j) = true :=
    OrbitImage.VarLaw.occ_itrT _ _ _ hv (by simp [occ]) _
  -- but every item of the block end other than J is x j-free
  rw [e, StallLaw.targs_ton] at hitem
  rcases List.mem_append.1 hitem with h1 | h1
  · -- an item of u₀, the run of the window: x j-free by occ_trun
    have := occ_of_mem_targs h1 hocc
    have := occ_trun j h0 this
    rw [hwin] at this; cases this
  · by_cases hJ' : wrTerm c p j = J
    · exact hJ'
    · rw [hrest _ h1 hJ'] at hocc; cases hocc

/-- Filling a hole-keeping application context strictly enlarges the term. -/
theorem sz_fill_gt (c u : Tm) (hv : OrbitImage.hasVar c = true) (hc : ∃ f a, c = Tm.app f a) :
    SelfCall.sz u < SelfCall.sz (RoundCert.fill c u) := by
  obtain ⟨f, a, rfl⟩ := hc
  have key : ∀ (t : Tm), OrbitImage.hasVar t = true → SelfCall.sz u ≤ SelfCall.sz (RoundCert.subst (fun _ => u) t) := by
    intro t ht
    induction t with
    | x i => simp [RoundCert.subst]
    | app f a ihf iha =>
      simp only [OrbitImage.hasVar, Bool.or_eq_true] at ht
      show SelfCall.sz u ≤ SelfCall.sz (RoundCert.subst (fun _ => u) f) + SelfCall.sz (RoundCert.subst (fun _ => u) a) + 1
      rcases ht with h | h
      · have := ihf h; omega
      · have := iha h; omega
    | S => simp [OrbitImage.hasVar] at ht
    | K => simp [OrbitImage.hasVar] at ht
    | I => simp [OrbitImage.hasVar] at ht
  simp only [OrbitImage.hasVar, Bool.or_eq_true] at hv
  show SelfCall.sz u < SelfCall.sz (RoundCert.subst (fun _ => u) f) + SelfCall.sz (RoundCert.subst (fun _ => u) a) + 1
  rcases hv with h | h
  · have := key f h; omega
  · have := key a h; omega

theorem sz_itrT_lt (c x : Tm) (hv : OrbitImage.hasVar c = true) (hc : ∃ f a, c = Tm.app f a) :
    ∀ n, SelfCall.sz (MultiCert.itrT c x n) < SelfCall.sz (MultiCert.itrT c x (n + 1)) :=
  fun n => sz_fill_gt c _ hv hc

theorem sz_itrT_mono (c x : Tm) (hv : OrbitImage.hasVar c = true) (hc : ∃ f a, c = Tm.app f a) :
    ∀ {m n : Nat}, m < n → SelfCall.sz (MultiCert.itrT c x m) < SelfCall.sz (MultiCert.itrT c x n) := by
  intro m n hmn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h | h
    · exact Nat.lt_trans (ih h) (sz_itrT_lt c x hv hc _)
    · subst h; exact sz_itrT_lt c x hv hc m

/-- Layers are determined by the term (hole-keeping application context). -/
theorem itrT_inj (c x : Tm) (hv : OrbitImage.hasVar c = true) (hc : ∃ f a, c = Tm.app f a) {m n : Nat}
    (e : MultiCert.itrT c x m = MultiCert.itrT c x n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := sz_itrT_mono c x hv hc h; rw [e] at this; exact absurd this (Nat.lt_irrefl _)
  · exact h
  · have := sz_itrT_mono c x hv hc h; rw [e] at this; exact absurd this (Nat.lt_irrefl _)

/-- **Horn 3, no coupling weight.**  Under the hypotheses of `horn3_excluded` with `J` the block start's own
slot term (`rd` layers) and a `NonDeg` context, the block writes back exactly what it read: `wr j = rd j`. -/
theorem horn3_wr_eq_rd (c : KCert) (p : Phase) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {h i0 i1 i2 i3 : Tm} {rest : List Tm} (hfs : c.blockStart p = ton (h ⋆ i0 ⋆ i1 ⋆ i2 ⋆ i3) rest)
    (hst : Start (h ⋆ i0) i1 i2 i3) (hJ : MultiCert.itrT (c.cx j) (.x j) (p.rdAt j) ∈ i3 :: rest)
    (hwin : occ j (h ⋆ i0 ⋆ i1 ⋆ i2) = false)
    (hrest : ∀ y ∈ i3 :: rest, y ≠ MultiCert.itrT (c.cx j) (.x j) (p.rdAt j) → occ j y = false)
    (hj : j < c.k) (hnd : OrbitImage.NonDeg (c.cx j)) (hjt : Tm.x j ∈ targs p.top) : p.wrAt j = p.rdAt j :=
  itrT_inj _ _ hnd.1 hnd.2 (horn3_excluded c p hb hfs hst hJ hwin hrest hj hnd.1 hjt)

/-! ## Control: one-way flow under K -/

/-- **One-way flow fails under `K`**: a `K` step deletes the item ahead, moving everything behind it forward by two
with no atom-headed `S` step.  `K S x1 x2 x3 J → S x2 x3 J`: `J` goes from index 4 to index 2. -/
theorem flow_fails_K : OrbitImage.KControl.krun 1 (.K ⋆ .S ⋆ .x 1 ⋆ .x 2 ⋆ .x 3 ⋆ .x 9) =
    some (.S ⋆ .x 2 ⋆ .x 3 ⋆ .x 9) := rfl


/-! ## Step 3: the `CBlock` driver, both orders -/

/-- **The shape of every block of a `CBlock`-driver.**  With the driver (slot 0, read at one layer, written at
none) of context `u ↦ S (S u) S` at the head of the template `x0 t0 t1 post…`, the block run takes exactly two
steps and ends with `x0 ⋆ S T0 ⋆ (T0 (S T0)) ⋆ T1 ⋆ post'…`, where `T0`, `T1` are `t0`, `t1` with the slots read in.
So the block test holds only if `blockLen = 2`, slot writing makes `t0` into `S T0` and `t1` into the RESIDUE
`T0 (S T0)`. -/
theorem cblock_block (c : KCert) (p : Phase) {t0 t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ t0) (t1 :: post)) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = 2 ∧ subst (sw c p) t0 = .S ⋆ subst (sr c p) t0 ∧
      subst (sw c p) t1 = subst (sr c p) t0 ⋆ (.S ⋆ subst (sr c p) t0) := by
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
  -- the two steps
  generalize hT0 : subst (sr c p) t0 = T0 at es ⊢
  generalize hL0 : (t1 :: post).map (subst (sr c p)) = L at es
  have st1 : tstep (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = some (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) :=
    FirstArrival.tstep_ton L rfl
  have st2 : tstep (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = some (ton (.x 0 ⋆ (.S ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ T0))) L) :=
    FirstArrival.tstep_ton L rfl
  have hs1 : thdS (ton (.S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ T0) L) = true := by rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs2 : thdS (ton (.S ⋆ .x 0 ⋆ T0 ⋆ (.S ⋆ T0)) L) = true := by rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs3 : thdS (ton (.x 0 ⋆ (.S ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ T0))) L) = false := by rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hend : thdS (c.blockEnd p) = false := by rw [ee, OrbitImage.OrbitCouple.thdS_ton]; rfl
  rw [es] at hb
  -- blockLen = 2
  have hL : p.blockLen = 2 := by
    generalize hn : p.blockLen = n at hb
    rcases n with _ | _ | _ | n
    · simp only [trun, Option.some.injEq] at hb; rw [← hb] at hend; rw [hs1] at hend; cases hend
    · simp only [trun, hs1, st1, if_true, Option.bind_some, Option.some.injEq] at hb
      rw [← hb] at hend; rw [hs2] at hend; cases hend
    · rfl
    · simp [trun, hs1, st1, hs2, st2, hs3] at hb
  refine ⟨hL, ?_⟩
  rw [hL] at hb
  simp only [trun, hs1, st1, hs2, st2, if_true, Option.bind_some, Option.some.injEq] at hb
  rw [ee] at hb
  have ht := congrArg targs hb
  rw [StallLaw.targs_ton, StallLaw.targs_ton] at ht
  simp only [List.map_cons, targs] at ht
  -- [S T0, T0 (S T0)] ++ L = [sw t0, sw t1] ++ … 
  have ht' : [Tm.S ⋆ T0, T0 ⋆ (.S ⋆ T0)] ++ L =
      [subst (sw c p) t0, subst (sw c p) t1] ++ (post.map (subst (sw c p)) ++ p.push) := by
    simpa [List.append_assoc] using ht
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
  exact ⟨ht'.1.symm, ht'.2.1.symm⟩

/-- **Step 3 (both orders at once): a `CBlock`-driver admits no second bare slot in its window.**  With the
template `x0 (x a) (x b) post…` (two bare slots in the first two positions, in either order and even `a = b`),
the block test fails for every block length, write depth, `zn` and `push`: the block writes `S T_a` into the
first position and the residue `T_a (S T_a)` into the second, which no slot term can be (it holds `x a` only, and
`S T_a = T_a (S T_a)` is impossible).  `OrbitCouple.cblock_third_slot` is the case `a = 1`, `b = 2`. -/
theorem cblock_two_bare (c : KCert) (p : Phase) {a b : Nat} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ .x a) (.x b :: post)) (ha : a < c.k) (hb : b < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hvb : hasVar (c.cx b) = true ∨ p.wrAt b = 0) :
    trun p.blockLen (c.blockStart p) ≠ some (c.blockEnd p) := by
  intro hrun
  have hk : 0 < c.k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  obtain ⟨_, e0, e1⟩ := cblock_block c p htop hk hcx hr0 hw0 hrun
  have swa : subst (sw c p) (.x a) = MultiCert.itrT (c.cx a) (.x a) (p.wrAt a) := by
    show sw c p a = _; simp only [sw, subK, if_pos ha]
  have swb : subst (sw c p) (.x b) = MultiCert.itrT (c.cx b) (.x b) (p.wrAt b) := by
    show sw c p b = _; simp only [sw, subK, if_pos hb]
  have sra : subst (sr c p) (.x a) = MultiCert.itrT (c.cx a) (.x a) (p.rdAt a) := by
    show sr c p a = _; simp only [sr, subK, if_pos ha]
  rw [swb, sra] at e1
  rw [swa, sra] at e0
  -- x b occurs in slot b's written term, hence in T_a, hence b = a
  have hob : occ b (MultiCert.itrT (c.cx b) (.x b) (p.wrAt b)) = true := by
    rcases hvb with hv | hw
    · exact occ_itrT _ _ _ hv (by simp [occ]) _
    · rw [hw]; simp [MultiCert.itrT, occ]
  rw [e1] at hob
  have hob' : occ b (MultiCert.itrT (c.cx a) (.x a) (p.rdAt a)) = true := by
    rcases occ_app.1 hob with h | h
    · exact h
    · rcases occ_app.1 h with h' | h'
      · cases h'
      · exact h'
  have hba : b = a := by
    have := occ_itrT_inv _ _ _ _ hob'
    simp only [occ, decide_eq_true_eq] at this; exact this.symm
  subst hba
  -- now S ⋆ T = T ⋆ (S ⋆ T)
  rw [e0] at e1
  have h1 := congrArg (fun t : Tm => match t with | .app f _ => f | t => t) e1
  have h2 := congrArg (fun t : Tm => match t with | .app _ x => x | t => t) e1
  simp only at h1 h2
  -- h1 : S = T, h2 : T = S ⋆ T
  rw [← h1] at h2
  cases h2

end Dilemma
