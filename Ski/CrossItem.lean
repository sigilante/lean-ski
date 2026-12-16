import Ski.DriverPiece
open Term

/-!
# CrossItem: the `KCert` write format holds one variable (Goal I, route A3)

SETTING.  `KCert`, `Phase`, `check`, `PhaseOk`, `blockStart`, `blockEnd` are those of `Ski/MultiCounter.lean`;
`sr`, `sw` (the read and write substitutions, `blockStart p = subst (sr c p) p.top` and
`blockEnd p = ton (subst (sw c p) p.top) p.push`) those of `Ski/OrbitCouple.lean`; `occ`, `hasVar`, `NonDeg`,
`GenuineCoupledAt` those of `Ski/OrbitImage.lean`; `Live`, `twin` those of `Ski/OrbitLaw.lean`.  The open head
run is `StallLaw.trun` (S rule only).  A BARE SLOT is a template item `x l` with `l < k`; `x k` is the rotating
entry `Z`, written as `zn`.

WHAT IS PROVED.
1. THE WRITE FORMAT (`occ_sw_inv`, `occ_sw_self`, `occ_sw_iff`, `blockEnd_items_single_var`).  The written
   form of a variable `x l` other than `Z` is `sw l = itrT (cx l) (x l) (wr l)` (`l < k`) or `x l` (`l > k`): every
   variable in it is `x l` itself (no side condition), and `x l` does occur in it when the context keeps its hole
   or `wr l = 0`.  So a bare slot's written form holds exactly one slot variable: `occ j (sw l) ↔ j = l`.  The block
   end's items are the written forms of the template items followed by `push` (`targs_blockEnd`; with the driver at
   the head and `wr drv = 0`, `targs_blockEnd_head`), and the item at the position of a bare template item `x l` IS
   `sw l` (`blockEnd_at_bare`).  Hence `computed_at_bare`: if the block test passes, the open run of `blockLen`
   steps from the block start puts `sw l` at that position; `checked_block_single_var`: that item holds at most one
   slot variable.  (The write format alone never holds a cross item: `singleVar_sw`.)
2. THE CROSS-ITEM OBSTRUCTION, term level (`no_cross_at_slot`, `no_cross_over_wrap`): an item holding two distinct
   variables `x i`, `x j` is the written form of no variable other than `Z` (`y ≠ sw l` for every `l ≠ k`; no
   bound on `i`, `j` and no context condition); the same for an item built over such a wrap by `ArgSub`.  Companion
   obstructions: `no_shift_at_slot` (the read form of an item free of `x l` is not `sw l`: a bare slot cannot
   receive another item's read form), `no_foreign_at_slot` (an item holding `x d`, `d ≠ l`, is not `sw l`: a bare
   slot cannot receive a copy of the driver variable).  `block_fails_at`: if the open run of `blockLen` steps puts
   at a bare slot's position an item that is not `sw l`, the block test fails.
3. THE COMPOSITION, with the shape as a HYPOTHESIS.  `SingleVar k y`: `y` holds at most one slot variable of
   index `< k`; `SingleVarBlock c i`: every written template item of phase `i` other than `Z`'s, and every push
   item, is single-variable (decidable).  `singleVarBlock_of_bare`: a template of variables only is automatically a
   `SingleVarBlock` (the write format is single-variable); `singleVarBlock_items`: under a `SingleVarBlock` with the
   driver at the head, every item of the block end is `zn` or single-variable.  `WriteFormat c l y`:
   `y = itrT (cx l) (x l) w` for some `w`; `not_writeFormat_of_cross`, `not_writeFormat_of_shift`,
   `not_writeFormat_of_foreign`: the three obstructions put an item outside the write format.
   `TwinObstructed c i`: the SHAPE OUTPUT this module needs at phase `i` and does not prove: every live slot
   `l ≠ drv` with the driver's context sits as a bare template item at some position `m`, and the open run of
   `blockLen` steps from the block start puts at position `m` an item outside slot `l`'s write format.  Under
   `check` it holds only vacuously (`computed_at_bare` forces `y = sw l`, which is of the write format); that is
   the strategy: derive the item from the run, then conflict with `check`.  A non-vacuous witness is `cb` with
   the driver's context on slot 1 (not in this module).
   `not_live_driver_of_twinObstructed`: in a checked certificate with the driver at the head of phase `i`'s
   template, `TwinObstructed c i` forbids a live driver at phase `i` (by `OrbitLaw.twin`: a live driver has a live
   twin `l ≠ drv` with its context; the twin's position holds `sw l`, which is of the write format).
   `no_genuine_of_twinObstructed`: checked, drivers at the head, `TwinObstructed` at every phase ⇒ no phase is
   `GenuineCoupledAt` (a genuinely coupled phase has a live next driver).
4. INSTANCES.  `SingleVarBlock` holds for `OrbitImage.CBlock.cb` and `Dilemma.cb2` (`decide`).  The `C5` driver
   context `S (S S) (S [·])`: `c5_run` (four open steps from `S (S S) (S x0) T0 T1 L…` end at
   `x0 T1 (T0 T1) (T0 (S x0 T0) T1) L…`, for any `T0`, `T1`, `L`); `c5_block` (the block equations under the block
   test: `blockLen = 4`, `sw t0 = sr t1` (a SHIFT), `sw t1 = sr t0 ⋆ sr t1` (a CROSS ITEM), the rest shifted by one
   with the residue `sr t0 (S x0 (sr t0)) (sr t1)` in front); `c5_bare_fails`: NO checked `KCert` has a phase with
   template `x0 (x a) (x b) post…`, `drv = 0`, the driver context acting as `u ↦ S (S S) (S u)`, `a < k`, and
   `hasVar (cx a) ∨ wr a = 0` — for `a ≠ b` the shift puts `sr (x b)`, free of `x a`, at `x a`'s position; for
   `a = b` the two equations give `sr (x a) = sr (x a) ⋆ sr (x a)`, impossible by size.  The designed certificate
   `c5` (contexts `[S (S S) (S [·]), S [·], S [·]]`, template `x0 x1 x2 x3`, `rd = [1,0,0]`, `wr = [0,0,0]`,
   `zn = x1 (S x0 x1) x2`, `push = [x3]`) shows the shape by `decide` (`c5_run4`), fails its block test by `decide`
   (`c5_block_false`), fails `check` on every term (`c5_check_false`), and its cross item `x1 x2` is the written
   form of no variable but `Z` (`c5_cross_not_sw`).

WHAT IS NOT PROVED (hand arguments marked [H]).
* `TwinObstructed` is a hypothesis.  To discharge it for a driver context `C` one needs the block-shape lemma
  (`BlockShape`: the open run from `C[x d] items…` as a function of `C` and the read forms, by
  `trun_subst`) and the reading order (`FrontHeight`: a template item is read only when the front
  height is `≤ 2`, `read_iff_low`; a cross item needs both of its items read, `cross_two_reads`, and persists
  unless unfolded, `pair_run`; the multi-step birth of a cross item from two reads is NOT proved).  [H] With
  those: if the block reads two bare items `x i`, `x j` it writes `sr (x i) ⋆ sr (x j)` (or an item over it) at
  some template position; if that position is a bare slot, `no_cross_at_slot` fails the test; if the position is
  `Z`, `zn` absorbs it and the obstruction moves to the shifted positions (`no_shift_at_slot`), as in `c5_block`.
* `SingleVarBlock` alone does NOT exclude a coupled block: `CBlock.cb` is a `SingleVarBlock` whose block is
  coupled (`wr 1 = 1 > rd 1 = 0`) and passes its block test.  `cb` is NOT a checked or `CoupledAt`
  counterexample (for `cb` itself the twin does not exist); it shows only that no block-local argument from
  `SingleVarBlock` excludes a coupled block.  The context-shape mismatch at the twin's position
  (`Ski/CBlockLaw.lean`: `S ⋆ T0` is not `S (S _) S`) is the argument for the cblock FAMILY
  (`CBlockLaw2.cblock_no_cycle_general`); `TwinObstructed` records it through `¬ WriteFormat`, which the variable
  count does not see.  The Poet's "checked_block_single_var" is, for bare
  templates, the statement `checked_block_single_var` here: a consequence of the write format, not an extra law.
* "At most one written slot per phase" is not proved: it needs the shape lemma.
* `c5_bare_fails` covers the bare-bare front only; a compound first or second item under `C5` needs an analogue
  of `Dilemma.cblock_first_arg`.  Drivers other than slot `0` at the head: a renaming, not done.  Nothing about
  universality; nothing about any census class.
-/

namespace CrossItem
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_itrT occ_itrT_inv occ_subst occ_subst_of occ_ton)
open OrbitImage.OrbitCouple (sr sw)
open OrbitImage.Genuine (GenuineCoupledAt)
open OrbitImage.OrbitLaw (Live twin)
open RoundCert (subst fill)
local infixl:100 " ⋆ " => Tm.app

/-! ## 1. The write format holds one variable -/

/-- The written form of a bare slot. -/
theorem sw_lt (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) :
    sw c p l = MultiCert.itrT (c.cx l) (.x l) (p.wrAt l) := by
  simp only [sw, subK, if_pos hl]

/-- The written form of `Z`. -/
theorem sw_k (c : KCert) (p : Phase) : sw c p c.k = p.zn := by
  simp [sw, subK]

/-- The read form of a bare slot. -/
theorem sr_lt (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) :
    sr c p l = MultiCert.itrT (c.cx l) (.x l) (p.rdAt l) := by
  simp only [sr, subK, if_pos hl]

/-- **Every variable of the written form of `x l`, `l ≠ k`, is `x l`** (no condition on the context). -/
theorem occ_sw_inv (c : KCert) (p : Phase) {l j : Nat} (hl : l ≠ c.k) (h : occ j (sw c p l) = true) : j = l := by
  rcases Dilemma.sw_cases c p l with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, e⟩
  · rw [e] at h
    have h' := occ_itrT_inv j _ _ _ h
    simp only [occ, decide_eq_true_eq] at h'
    exact h'.symm
  · exact absurd e hl
  · rw [e] at h
    simp only [occ, decide_eq_true_eq] at h
    exact h.symm

/-- Every slot variable of the read form of `x l` is `x l`. -/
theorem occ_sr_inv (c : KCert) (p : Phase) {l j : Nat} (hj : j < c.k) (h : occ j (sr c p l) = true) : j = l := by
  have h' := Dilemma.occ_of_sr c p hj (.x l) h
  simp only [occ, decide_eq_true_eq] at h'
  exact h'.symm

/-- `x l` occurs in its written form when its context keeps its hole or `wr l = 0`. -/
theorem occ_sw_self (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k)
    (hv : hasVar (c.cx l) = true ∨ p.wrAt l = 0) : occ l (sw c p l) = true := by
  rw [sw_lt c p hl]
  rcases hv with hv | hw
  · exact occ_itrT l _ _ hv (by simp [occ]) _
  · rw [hw]; show occ l (.x l) = true; simp [occ]

/-- **The write format of a bare slot holds exactly its own variable.** -/
theorem occ_sw_iff (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k)
    (hv : hasVar (c.cx l) = true ∨ p.wrAt l = 0) (j : Nat) : occ j (sw c p l) = true ↔ j = l :=
  ⟨occ_sw_inv c p (Nat.ne_of_lt hl), fun h => by subst h; exact occ_sw_self c p hl hv⟩

/-- The items of a substituted term are the substituted items (plus whatever the substituted head contributes). -/
theorem mem_targs_subst (σ : Nat → Tm) : ∀ (t y : Tm), y ∈ targs t → subst σ y ∈ targs (subst σ t)
  | .app f a, y, h => by
    simp only [targs, List.mem_append, List.mem_singleton] at h
    show subst σ y ∈ targs (subst σ f) ++ [subst σ a]
    rcases h with h | rfl
    · exact List.mem_append_left _ (mem_targs_subst σ f y h)
    · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by simp [targs] at h

theorem targs_subst (σ : Nat → Tm) : ∀ t : Tm,
    targs (subst σ t) = targs (subst σ (thd t)) ++ (targs t).map (subst σ)
  | .app f a => by
    show targs (subst σ f) ++ [subst σ a] = targs (subst σ (thd f)) ++ (targs f ++ [a]).map (subst σ)
    rw [targs_subst σ f, List.map_append, List.append_assoc]
    rfl
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x i => by
    show targs (σ i) = targs (σ i) ++ []
    exact (List.append_nil _).symm

/-- **The items of the block end**: what the written head contributes, then the written template items, then
`push`. -/
theorem targs_blockEnd (c : KCert) (p : Phase) :
    targs (c.blockEnd p) =
      targs (subst (sw c p) (thd p.top)) ++ (targs p.top).map (subst (sw c p)) ++ p.push := by
  show targs (ton (subst (sw c p) p.top) p.push) = _
  rw [StallLaw.targs_ton, targs_subst]

/-- With the driver variable at the head (and `wr drv = 0`), the block end's items are the written template items
followed by `push`. -/
theorem targs_blockEnd_head (c : KCert) (p : Phase) (hd : p.drv < c.k) (hw : p.wrAt p.drv = 0)
    (hhd : thd p.top = .x p.drv) :
    targs (c.blockEnd p) = (targs p.top).map (subst (sw c p)) ++ p.push := by
  rw [targs_blockEnd, hhd]
  have e : subst (sw c p) (.x p.drv) = .x p.drv := by
    show sw c p p.drv = _
    rw [sw_lt c p hd, hw]; rfl
  rw [e]
  show [] ++ _ = _
  rfl

/-- A bare slot's written form is an item of the block end, and holds exactly its own variable. -/
theorem blockEnd_items_single_var (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k)
    (hv : hasVar (c.cx l) = true ∨ p.wrAt l = 0) (hmem : Tm.x l ∈ targs p.top) :
    subst (sw c p) (.x l) ∈ targs (c.blockEnd p) ∧ ∀ j, occ j (subst (sw c p) (.x l)) = true ↔ j = l := by
  refine ⟨?_, occ_sw_iff c p hl hv⟩
  show subst (sw c p) (.x l) ∈ targs (ton (subst (sw c p) p.top) p.push)
  rw [StallLaw.targs_ton]
  exact List.mem_append_left _ (mem_targs_subst _ _ _ hmem)

theorem getElem?_map_append {α β : Type} (f : α → β) :
    ∀ (l : List α) (r : List β) (m : Nat) (a : α), l[m]? = some a → (l.map f ++ r)[m]? = some (f a)
  | [], _, _, _, h => by simp at h
  | a :: l, r, 0, b, h => by
    rw [List.getElem?_cons_zero] at h
    have e := Option.some.inj h
    subst e
    rfl
  | a :: l, r, m + 1, b, h => by
    rw [List.getElem?_cons_succ] at h
    show (f a :: (l.map f ++ r))[m + 1]? = some (f b)
    rw [List.getElem?_cons_succ]
    exact getElem?_map_append f l r m b h

/-- **The block end's item at a bare slot's position is the slot's written form.** -/
theorem blockEnd_at_bare (c : KCert) (p : Phase) (hd : p.drv < c.k) (hw : p.wrAt p.drv = 0)
    (hhd : thd p.top = .x p.drv) {m l : Nat} (hm : (targs p.top)[m]? = some (.x l)) :
    (targs (c.blockEnd p))[m]? = some (sw c p l) := by
  rw [targs_blockEnd_head c p hd hw hhd]
  exact getElem?_map_append (subst (sw c p)) _ p.push m (.x l) hm

/-- **The computed end at a bare slot's position**: if the block test passes, the open run of `blockLen` steps
from the block start puts `sw l` at the position of the template item `x l`. -/
theorem computed_at_bare (c : KCert) (p : Phase) (hd : p.drv < c.k) (hw : p.wrAt p.drv = 0)
    (hhd : thd p.top = .x p.drv) {E : Tm} (hE : trun p.blockLen (c.blockStart p) = some E)
    (htest : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {m l : Nat} (hm : (targs p.top)[m]? = some (.x l)) {y : Tm} (hy : (targs E)[m]? = some y) :
    y = sw c p l := by
  rw [hE] at htest
  have e : E = c.blockEnd p := Option.some.inj htest
  subst e
  rw [blockEnd_at_bare c p hd hw hhd hm] at hy
  exact (Option.some.inj hy).symm

/-! ## 2. The cross-item obstruction -/

/-- A wrap of two items holding `x i` and `x j` holds both. -/
theorem occ_wrap {i j : Nat} {b d : Tm} (hb : occ i b = true) (hd : occ j d = true) :
    occ i (b ⋆ d) = true ∧ occ j (b ⋆ d) = true :=
  ⟨occ_app.2 (Or.inl hb), occ_app.2 (Or.inr hd)⟩

/-- **No cross item at a bare slot**: an item holding two distinct variables is the written form of no variable
other than `Z`. -/
theorem no_cross_at_slot (c : KCert) (p : Phase) {i j : Nat} (hij : i ≠ j) {y : Tm}
    (hi : occ i y = true) (hj : occ j y = true) {l : Nat} (hl : l ≠ c.k) : y ≠ sw c p l := by
  intro e
  subst e
  exact hij ((occ_sw_inv c p hl hi).trans (occ_sw_inv c p hl hj).symm)

/-- **No item over a cross wrap at a bare slot**: the wrap `b ⋆ d` of two items holding `x i`, `x j` (`i ≠ j`),
and every item built over it (`ArgSub`), is the written form of no variable other than `Z`. -/
theorem no_cross_over_wrap (c : KCert) (p : Phase) {i j : Nat} (hij : i ≠ j) {b d y : Tm}
    (hb : occ i b = true) (hd : occ j d = true) (hy : y = b ⋆ d ∨ SelfCall.ArgSub (b ⋆ d) y)
    {l : Nat} (hl : l ≠ c.k) : y ≠ sw c p l := by
  have hi : occ i y = true := by
    rcases hy with rfl | hy
    · exact occ_app.2 (Or.inl hb)
    · exact Dilemma.occ_of_argSub hy (occ_app.2 (Or.inl hb))
  have hj : occ j y = true := by
    rcases hy with rfl | hy
    · exact occ_app.2 (Or.inr hd)
    · exact Dilemma.occ_of_argSub hy (occ_app.2 (Or.inr hd))
  exact no_cross_at_slot c p hij hi hj hl

/-- **No shift onto a bare slot**: the read form of an item free of `x l` is not the written form of `x l`. -/
theorem no_shift_at_slot (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k)
    (hv : hasVar (c.cx l) = true ∨ p.wrAt l = 0) {u : Tm} (hu : occ l u = false) :
    subst (sr c p) u ≠ sw c p l := by
  intro e
  have h := occ_sw_self c p hl hv
  rw [← e] at h
  have h' := Dilemma.occ_of_sr c p hl u h
  rw [hu] at h'
  cases h'

/-- **No foreign variable at a bare slot**: an item holding `x d`, `d ≠ l`, is not the written form of `x l`
(in particular no copy of the driver variable sits at another slot's position). -/
theorem no_foreign_at_slot (c : KCert) (p : Phase) {d l : Nat} (hdl : d ≠ l) (hl : l ≠ c.k) {y : Tm}
    (hy : occ d y = true) : y ≠ sw c p l := by
  intro e
  subst e
  exact hdl (occ_sw_inv c p hl hy)

/-- **The block test fails** when the open run of `blockLen` steps puts, at the position of a bare template item
`x l`, an item other than `sw l` (a cross item, a shifted read form, a driver copy, …). -/
theorem block_fails_at (c : KCert) (p : Phase) (hd : p.drv < c.k) (hw : p.wrAt p.drv = 0)
    (hhd : thd p.top = .x p.drv) {m l : Nat} (hm : (targs p.top)[m]? = some (.x l)) {E y : Tm}
    (hE : trun p.blockLen (c.blockStart p) = some E) (hy : (targs E)[m]? = some y) (hne : y ≠ sw c p l) :
    trun p.blockLen (c.blockStart p) ≠ some (c.blockEnd p) :=
  fun htest => hne (computed_at_bare c p hd hw hhd hE htest hm hy)

/-! ## 3. Single-variable blocks and the composition -/

/-- `y` holds at most one slot variable of index `< k`. -/
def SingleVar (k : Nat) (y : Tm) : Prop :=
  ∀ i, i < k → ∀ j, j < k → occ i y = true → occ j y = true → i = j

instance (k : Nat) (y : Tm) : Decidable (SingleVar k y) := by
  unfold SingleVar; exact inferInstance

/-- **The write format is single-variable**: the written form of any variable but `Z`. -/
theorem singleVar_sw (c : KCert) (p : Phase) {l : Nat} (hl : l ≠ c.k) : SingleVar c.k (sw c p l) :=
  fun _ _ _ _ hi hj => (occ_sw_inv c p hl hi).trans (occ_sw_inv c p hl hj).symm

/-- **Checked blocks are single-variable at bare positions**: if the block test passes, the open run of
`blockLen` steps puts a single-variable item at the position of every template item `x l`, `l ≠ k`. -/
theorem checked_block_single_var (c : KCert) (p : Phase) (hd : p.drv < c.k) (hw : p.wrAt p.drv = 0)
    (hhd : thd p.top = .x p.drv) {E : Tm} (hE : trun p.blockLen (c.blockStart p) = some E)
    (htest : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {m l : Nat} (hm : (targs p.top)[m]? = some (.x l)) (hl : l ≠ c.k) {y : Tm} (hy : (targs E)[m]? = some y) :
    SingleVar c.k y := by
  rw [computed_at_bare c p hd hw hhd hE htest hm hy]
  exact singleVar_sw c p hl

/-- **Single-variable block**: every written template item of phase `i` other than `Z`'s, and every push item,
holds at most one slot variable. -/
def SingleVarBlock (c : KCert) (i : Nat) : Prop :=
  (∀ u ∈ targs (c.ph i).top, u ≠ .x c.k → SingleVar c.k (subst (sw c (c.ph i)) u)) ∧
  ∀ y ∈ (c.ph i).push, SingleVar c.k y

instance (c : KCert) (i : Nat) : Decidable (SingleVarBlock c i) := by
  unfold SingleVarBlock; exact inferInstance

/-- A template whose items are all variables is a `SingleVarBlock` as soon as its push items are. -/
theorem singleVarBlock_of_bare (c : KCert) (i : Nat) (hb : ∀ u ∈ targs (c.ph i).top, ∃ l, u = .x l)
    (hp : ∀ y ∈ (c.ph i).push, SingleVar c.k y) : SingleVarBlock c i := by
  refine ⟨fun u hu hne => ?_, hp⟩
  obtain ⟨l, rfl⟩ := hb u hu
  exact singleVar_sw c (c.ph i) (fun h => hne (by rw [h]))

/-- Under a `SingleVarBlock` with the driver at the head, every item of the block end is `zn` or single-variable. -/
theorem singleVarBlock_items (c : KCert) (i : Nat) (h : SingleVarBlock c i) (hd : (c.ph i).drv < c.k)
    (hw : (c.ph i).wrAt (c.ph i).drv = 0) (hhd : thd (c.ph i).top = .x (c.ph i).drv) :
    ∀ y ∈ targs (c.blockEnd (c.ph i)), y = (c.ph i).zn ∨ SingleVar c.k y := by
  intro y hy
  rw [targs_blockEnd_head c _ hd hw hhd, List.mem_append, List.mem_map] at hy
  rcases hy with ⟨u, hu, rfl⟩ | hy
  · by_cases hz : u = .x c.k
    · subst hz
      exact Or.inl (sw_k c _)
    · exact Or.inr (h.1 u hu hz)
  · exact Or.inr (h.2 y hy)

/-- A term of slot `l`'s WRITE FORMAT: `itrT (cx l) (x l) w` for some `w`. -/
def WriteFormat (c : KCert) (l : Nat) (y : Tm) : Prop := ∃ w, y = MultiCert.itrT (c.cx l) (.x l) w

theorem sw_writeFormat (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) : WriteFormat c l (sw c p l) :=
  ⟨_, sw_lt c p hl⟩

theorem writeFormat_occ {c : KCert} {l : Nat} {y : Tm} (h : WriteFormat c l y) {j : Nat} (hj : occ j y = true) :
    j = l := by
  obtain ⟨w, rfl⟩ := h
  have h' := occ_itrT_inv j _ _ _ hj
  simp only [occ, decide_eq_true_eq] at h'
  exact h'.symm

/-- A cross item is outside every write format. -/
theorem not_writeFormat_of_cross {c : KCert} {l i j : Nat} (hij : i ≠ j) {y : Tm} (hi : occ i y = true)
    (hj : occ j y = true) : ¬ WriteFormat c l y :=
  fun h => hij ((writeFormat_occ h hi).trans (writeFormat_occ h hj).symm)

/-- An item holding a foreign variable is outside slot `l`'s write format. -/
theorem not_writeFormat_of_foreign {c : KCert} {l d : Nat} (hdl : d ≠ l) {y : Tm} (hd : occ d y = true) :
    ¬ WriteFormat c l y :=
  fun h => hdl (writeFormat_occ h hd)

/-- The read form of an item free of `x l` is outside slot `l`'s write format (hole-keeping context). -/
theorem not_writeFormat_of_shift (c : KCert) (p : Phase) {l : Nat} (hl : l < c.k) (hv : hasVar (c.cx l) = true)
    {u : Tm} (hu : occ l u = false) : ¬ WriteFormat c l (subst (sr c p) u) := by
  intro ⟨w, e⟩
  have h : occ l (MultiCert.itrT (c.cx l) (.x l) w) = true := occ_itrT l _ _ hv (by simp [occ]) w
  rw [← e] at h
  have h' := Dilemma.occ_of_sr c p hl u h
  rw [hu] at h'
  cases h'

/-- **The shape output** this module needs at phase `i` (HYPOTHESIS; to be delivered by the block-shape and
reading-order lemmas for a given driver context): every live slot `l ≠ drv` with the driver's context sits as a
bare template item at some position `m`, and the open run of `blockLen` steps from the block start puts at
position `m` an item outside slot `l`'s write format.  Under `check` this holds only vacuously: `computed_at_bare`
forces `y = sw l`, which is of the write format (`sw_writeFormat`).  That is the intended use: the item is derived
from the run and then conflicts with `check`.  A non-vacuous witness (without `check`) is `cb` with the driver's
context on slot 1; it is not formalized here. -/
def TwinObstructed (c : KCert) (i : Nat) : Prop :=
  ∀ l, l < c.k → l ≠ (c.ph i).drv → occ l (c.ph i).top = true → hasVar (c.cx l) = true →
    c.cx l = c.cx (c.ph i).drv →
    ∃ (m : Nat) (E y : Tm), (targs (c.ph i).top)[m]? = some (Tm.x l) ∧
      trun (c.ph i).blockLen (c.blockStart (c.ph i)) = some E ∧ (targs E)[m]? = some y ∧ ¬ WriteFormat c l y

/-- **No live driver under the shape output**: in a checked certificate whose phase `i` has the driver variable at
the head of its template, `TwinObstructed c i` forbids a live driver at phase `i`.  Proof: a live driver has a
live twin `l ≠ drv` with its context (`OrbitLaw.twin`); the twin's position holds, by the passing block test, its
written form `sw l`, which is of the write format. -/
theorem not_live_driver_of_twinObstructed (c : KCert) {t : Term} (hc : check c t = true) (i : Nat)
    (hT : TwinObstructed c i) (hhd : thd (c.ph i).top = .x (c.ph i).drv) : ¬ Live c i (c.ph i).drv := by
  intro hl
  obtain ⟨l, ⟨hlk, hlo, hlv⟩, hne, hcx, -⟩ := twin c hc i _ hl
  unfold TwinObstructed at hT
  obtain ⟨m, E, y, hm, hE, hy, hwf⟩ := hT l hlk hne hlo hlv hcx
  have hok := c.phaseOk_all hc i
  have e := computed_at_bare c (c.ph i) hok.1 hok.2.2.2.1 hhd hE hok.2.1 hm hy
  exact hwf ⟨_, e.trans (sw_lt c _ hlk)⟩

/-- **No genuine coupling under the shape output**: a checked certificate whose templates all have their driver
variable at the head and whose every phase is `TwinObstructed` has no `GenuineCoupledAt` phase (a genuinely
coupled phase `i` has a live driver at phase `i + 1`). -/
theorem no_genuine_of_twinObstructed (c : KCert) {t : Term} (hc : check c t = true)
    (hT : ∀ i, TwinObstructed c i) (hhd : ∀ i, thd (c.ph i).top = .x (c.ph i).drv) (i j : Nat) :
    ¬ GenuineCoupledAt c i j := by
  intro ⟨_, _, _, hod, hnd⟩
  exact not_live_driver_of_twinObstructed c hc (i + 1) (hT _) (hhd _)
    ⟨(c.phaseOk_all hc (i + 1)).1, hod, hnd.1⟩

/-! ## 4. Instances -/

theorem cb_singleVar : SingleVarBlock OrbitImage.CBlock.cb 0 := by decide
theorem cb2_singleVar : SingleVarBlock Dilemma.cb2 0 := by decide

/-! ### The `C5` driver context `S (S S) (S [·])`: a shift and a cross item -/

/-- **Four open steps under `C5`**: from `S (S S) (S x0) T0 T1 L…` to `x0 T1 (T0 T1) (T0 (S x0 T0) T1) L…`. -/
theorem c5_run (T0 T1 : Tm) (L : List Tm) :
    trun 4 (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ T0 ⋆ T1) L) =
      some (ton (.x 0 ⋆ T1 ⋆ (T0 ⋆ T1) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) := by
  have st1 : tstep (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ T0 ⋆ T1) L) =
      some (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) := FirstArrival.tstep_ton L rfl
  have st2 : tstep (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) =
      some (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) := FirstArrival.tstep_ton L rfl
  have st3 : tstep (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) =
      some (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) := FirstArrival.tstep_ton L rfl
  have st4 : tstep (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) =
      some (ton (.x 0 ⋆ T1 ⋆ (T0 ⋆ T1) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) := FirstArrival.tstep_ton L rfl
  have hs1 : thdS (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ T0 ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs2 : thdS (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs3 : thdS (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs4 : thdS (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  simp only [trun, hs1, st1, hs2, st2, hs3, st3, hs4, st4, if_true, Option.bind_some]

/-- **The `C5` block equations.**  Under the block test, a phase with template `x0 t0 t1 post…`, `drv = 0`,
`rd 0 = 1`, `wr 0 = 0`, and a driver context acting as `u ↦ S (S S) (S u)` has `blockLen = 4`, writes the READ
form of `t1` into `t0`'s position (a shift), the cross item `sr t0 ⋆ sr t1` into `t1`'s position, and the residue
`sr t0 (S x0 (sr t0)) (sr t1)` followed by the read forms of `post…` into the rest. -/
theorem c5_block (c : KCert) (p : Phase) {t0 t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ t0 ⋆ t1) post) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ u)) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = 4 ∧ subst (sw c p) t0 = subst (sr c p) t1 ∧
      subst (sw c p) t1 = subst (sr c p) t0 ⋆ subst (sr c p) t1 ∧
      post.map (subst (sw c p)) ++ p.push =
        (subst (sr c p) t0 ⋆ (.S ⋆ .x 0 ⋆ subst (sr c p) t0) ⋆ subst (sr c p) t1) :: post.map (subst (sr c p)) := by
  have a0 : sr c p 0 = .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) := by
    simp only [sr, subK, if_pos hk, hr0]; exact hcx _
  have b0 : sw c p 0 = .x 0 := by simp only [sw, subK, if_pos hk, hw0]; rfl
  have es : c.blockStart p =
      ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ subst (sr c p) t0 ⋆ subst (sr c p) t1) (post.map (subst (sr c p))) := by
    show subst (sr c p) p.top = _
    rw [htop, MultiCounter.subst_ton]
    show ton (sr c p 0 ⋆ subst (sr c p) t0 ⋆ subst (sr c p) t1) _ = _
    rw [a0]
  have ee : c.blockEnd p =
      ton (.x 0 ⋆ subst (sw c p) t0 ⋆ subst (sw c p) t1) (post.map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop, MultiCounter.subst_ton]
    show ton (ton (sw c p 0 ⋆ subst (sw c p) t0 ⋆ subst (sw c p) t1) _) p.push = _
    rw [b0, ← TwinLaw.ton_append]
  have hend : thdS (c.blockEnd p) = false := by rw [ee, OrbitImage.OrbitCouple.thdS_ton]; rfl
  generalize hT0 : subst (sr c p) t0 = T0 at es ⊢
  generalize hT1 : subst (sr c p) t1 = T1 at es ⊢
  generalize hL0 : post.map (subst (sr c p)) = L at es ⊢
  have st1 : tstep (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ T0 ⋆ T1) L) =
      some (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) := FirstArrival.tstep_ton L rfl
  have st2 : tstep (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) =
      some (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) := FirstArrival.tstep_ton L rfl
  have st3 : tstep (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) =
      some (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) := FirstArrival.tstep_ton L rfl
  have st4 : tstep (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) =
      some (ton (.x 0 ⋆ T1 ⋆ (T0 ⋆ T1) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) := FirstArrival.tstep_ton L rfl
  have hs1 : thdS (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0) ⋆ T0 ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs2 : thdS (ton (.S ⋆ .S ⋆ T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs3 : thdS (ton (.S ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0)) ⋆ T1) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs4 : thdS (ton (.S ⋆ .x 0 ⋆ T0 ⋆ T1 ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) = true := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  have hs5 : thdS (ton (.x 0 ⋆ T1 ⋆ (T0 ⋆ T1) ⋆ (T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1)) L) = false := by
    rw [OrbitImage.OrbitCouple.thdS_ton]; rfl
  rw [es] at hb
  have hL : p.blockLen = 4 := by
    generalize hn : p.blockLen = n at hb
    rcases n with _ | _ | _ | _ | _ | n
    · simp only [trun, Option.some.injEq] at hb; rw [← hb] at hend; rw [hs1] at hend; cases hend
    · simp only [trun, hs1, st1, if_true, Option.bind_some, Option.some.injEq] at hb
      rw [← hb] at hend; rw [hs2] at hend; cases hend
    · simp only [trun, hs1, st1, hs2, st2, if_true, Option.bind_some, Option.some.injEq] at hb
      rw [← hb] at hend; rw [hs3] at hend; cases hend
    · simp only [trun, hs1, st1, hs2, st2, hs3, st3, if_true, Option.bind_some, Option.some.injEq] at hb
      rw [← hb] at hend; rw [hs4] at hend; cases hend
    · rfl
    · simp [trun, hs1, st1, hs2, st2, hs3, st3, hs4, st4, hs5] at hb
  refine ⟨hL, ?_⟩
  rw [hL] at hb
  simp only [trun, hs1, st1, hs2, st2, hs3, st3, hs4, st4, if_true, Option.bind_some, Option.some.injEq] at hb
  rw [ee] at hb
  have ht := congrArg targs hb
  rw [StallLaw.targs_ton, StallLaw.targs_ton] at ht
  simp only [targs] at ht
  have ht' : [T1, T0 ⋆ T1, T0 ⋆ (.S ⋆ .x 0 ⋆ T0) ⋆ T1] ++ L =
      [subst (sw c p) t0, subst (sw c p) t1] ++ (post.map (subst (sw c p)) ++ p.push) := by
    simpa [List.append_assoc] using ht
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht'
  exact ⟨ht'.1.symm, ht'.2.1.symm, ht'.2.2.symm⟩

/-- **The `C5` driver with two bare items in front drives no checked certificate.**  A `KCert` with a phase `i`
whose template is `x0 (x a) (x b) post…` (`a < k`; `hasVar (cx a)` or `wr a = 0`), `drv = 0`, and the driver
context acting as `u ↦ S (S S) (S u)`, fails `check` on every term.  For `a ≠ b` the block shifts the read form
of `x b`, free of `x a`, into `x a`'s position (`no_shift_at_slot`); for `a = b` the shift and the cross item give
`sr (x a) = sr (x a) ⋆ sr (x a)`, impossible by size. -/
theorem c5_bare_fails (c : KCert) (i : Nat) {a b : Nat} {post : List Tm}
    (htop : (c.ph i).top = ton (.x 0 ⋆ .x a ⋆ .x b) post) (hd : (c.ph i).drv = 0)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ u)) (ha : a < c.k)
    (hv : hasVar (c.cx a) = true ∨ (c.ph i).wrAt a = 0) (t : Term) : check c t = false := by
  cases hc : check c t with
  | false => rfl
  | true =>
    exfalso
    have hk : 0 < c.k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hok := c.phaseOk_all hc i
    have hb : trun (c.ph i).blockLen (c.blockStart (c.ph i)) = some (c.blockEnd (c.ph i)) := hok.2.1
    have hr0 : (c.ph i).rdAt 0 = 1 := by have := hok.2.2.1; rwa [hd] at this
    have hw0 : (c.ph i).wrAt 0 = 0 := by have := hok.2.2.2.1; rwa [hd] at this
    obtain ⟨-, e0, e1, -⟩ := c5_block c (c.ph i) htop hk hcx hr0 hw0 hb
    by_cases hab : a = b
    · subst hab
      -- e0 : sw a = sr a, e1 : sw a = sr a ⋆ sr a, so sr a ⋆ sr a = sr a
      have e2 : subst (sr c (c.ph i)) (.x a) ⋆ subst (sr c (c.ph i)) (.x a) = subst (sr c (c.ph i)) (.x a) :=
        e1.symm.trans e0
      have hsz := SelfCall.ArgSub.sz_lt (SelfCall.ArgSub.arg (subst (sr c (c.ph i)) (.x a)) (subst (sr c (c.ph i)) (.x a)))
      rw [e2] at hsz
      exact Nat.lt_irrefl _ hsz
    · have hu : occ a (.x b) = false := by
        simp only [occ, decide_eq_false_iff_not]; exact fun h => hab h.symm
      exact no_shift_at_slot c (c.ph i) ha hv hu e0.symm

/-! ### A designed `C5` certificate -/

/-- Template `x0 x1 x2 x3` under `C5`, `blockLen = 4`, `rd = [1,0,0]`, `wr = [0,0,0]`, `zn = x1 (S x0 x1) x2`,
`push = [x3]` (frame fields unused). -/
def phC5 : Phase :=
  { top := .x 0 ⋆ .x 1 ⋆ .x 2 ⋆ .x 3, drv := 0, blockLen := 4, rd := [1, 0, 0], wr := [0, 0, 0],
    zn := .x 1 ⋆ (.S ⋆ .x 0 ⋆ .x 1) ⋆ .x 2, push := [.x 3], frameLen := 1, cr := [0, 0, 0], src := [0, 1, 2],
    ex := [0, 0, 0], fz := .S, fpush := [] }

/-- Three slots: the driver with context `S (S S) (S [·])`, two slots with context `S [·]`. -/
def c5 : KCert :=
  { ctxs := [.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0), .S ⋆ .x 0, .S ⋆ .x 0], bases := [Term.S, Term.S, Term.S],
    phases := [phC5], trLen := 0, n0 := [0, 0, 0], z0 := Term.S }

/-- The computed block end of `c5`: `x0 | x2 ; x1 x2 ; x1 (S x0 x1) x2 ; x3` (a shift, a cross item, a driver copy). -/
theorem c5_run4 : trun 4 (c5.blockStart phC5) =
    some (ton (.x 0) [.x 2, .x 1 ⋆ .x 2, .x 1 ⋆ (.S ⋆ .x 0 ⋆ .x 1) ⋆ .x 2, .x 3]) := by decide +kernel

/-- **`c5` fails its block test** (positions 0 and 1 hold `x2` and `x1 x2`, not `x1` and `x2`). -/
theorem c5_block_false : trun phC5.blockLen (c5.blockStart phC5) ≠ some (c5.blockEnd phC5) := by decide +kernel

theorem c5_top : (c5.ph 0).top = ton (.x 0 ⋆ .x 1 ⋆ .x 2) [.x 3] := rfl
theorem c5_cx : ∀ u, fill (c5.cx 0) u = .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ u) := fun _ => rfl

/-- `c5` fails `check` on every term, by the general law. -/
theorem c5_check_false (t : Term) : check c5 t = false :=
  c5_bare_fails c5 0 c5_top rfl c5_cx (by decide) (Or.inl rfl) t

/-- The cross item `x1 x2` is the written form of no variable but `Z`, whatever `rd`, `wr`, `zn`. -/
theorem c5_cross_not_sw (p : Phase) : ∀ l, l ≠ c5.k → (.x 1 ⋆ .x 2 : Tm) ≠ sw c5 p l :=
  fun _ hl => no_cross_at_slot c5 p (by decide : (1 : Nat) ≠ 2) (by decide) (by decide) hl

/-- The template of `c5` is bare, so its write format is single-variable (`SingleVarBlock` says nothing about the
computed end, which holds the cross item: the content is in the block test). -/
theorem c5_singleVar : SingleVarBlock c5 0 := by decide

end CrossItem
