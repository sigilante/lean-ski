import Ski.DriverPiece
open Term

/-!
# BlockShape: the block shape of a driver context, computed once on fresh variables (Goal I, module a)

Notes: `notes/P3-ORBIT-ALGEBRA.md`, section "Goal I" (the Poet's route A2: the block shape from the driver
context alone).  The model is the `S (S [·]) S` driver, whose block is two steps of a fixed shape
(`Dilemma.cblock_block`, `Ski/Horn.lean`; the shift `Dilemma.cblock_shift`, `Ski/CBlockLaw.lean`).  Here the
same shape is obtained for ANY driver context by running the context once, on fresh variables, and
substituting.  No search: the five contexts below are designed instances, checked by `rfl`.

THE GENERIC RUN.  `gen C r = ton (fill C (x 0)) [x 1, …, x r]`: the driver context `C` (every variable of `C` is
the hole, as in `fill`) around the DRIVER VARIABLE `x 0`, applied to `r` FRESH ITEMS `y_i = x i`, `1 ≤ i ≤ r`.
`blockShape C r n = trun n (gen C r)` is its open head run (`StallLaw.trun`: `S`-steps at the head only; the run
stops at the first term whose head is not `S`).  `itemSub d l` is the reading `x 0 := d`, `x (i + 1) := l[i]`;
`readSub c p d items` is the reading of a phase whose template is `ton (x d) items`: the driver variable is
`x d`, the items are read through `sr c p` (the block-start substitution of `OrbitCouple`).

PROVED (all `KCert`s `c`, phases `p`, driver slots `d < c.k` with `rd d = 1`, templates `ton (x d) items`):
* `gen_subst`: `subst (itemSub d l) (gen C |l|) = ton (fill C d) l`; `run_of_shape`: a generic run of `n`
  steps to `v` is, applied to any `d`, `l`, the run of `ton (fill C d) l` to `subst (itemSub d l) v`.  The engine
  is `MultiCounter.trun_subst` (the open head run commutes with every substitution; no side condition, since a
  substitution preserves an `S` head), not a new lemma.
* `blockStart_eq`: the block start of the phase is `subst (readSub c p d items) (gen (c.cx d) |items|)`.
* `block_of_shape` (**the shape law**): if the shape at `n = blockLen` is `some v` and the block test holds, the
  block end is `subst (readSub c p d items) v`.
* `blockLen_eq` (**the block length is the generic stopping time**): if `wr d = 0` and the generic run arrives at
  the driver variable, `trun n (gen (c.cx d) r) = some (ton (x 0) u)`, then every phase with this driver context
  that passes its block test has `blockLen = n` and block end `ton (x d) (u.map (subst (readSub c p d items)))`.
  (The generic end has head `x 0`, so both runs stop there: `StallLaw.stop_unique`.)
* `arrival_invalid` (**arrival at a fresh item kills the block test**): if the generic run arrives at a fresh
  item, `trun m (gen (c.cx d) r) = some (ton (x (i + 1)) u)`, and the read form of item `i` has a variable head
  `x j` with `j ≠ d`, the block test fails.  `bare_item_invalid`: in particular for a bare slot item `x j`,
  `j < c.k`, `j ≠ d`, with `rd j = 0`.  NOT COVERED: an item whose read form has head `S` (a pumped slot with an
  `S`-headed context, a compound item): the real run then continues INTO the item, and nothing is said about it.
  (`notes/P3-ORBIT-ALGEBRA.md`: `S S (S [·]) S` with the compound first item `S S` is a valid driver.)
* `shape_extend`: a shape with `r₀` items extends to `r₀ + k` items by appending `x (r₀ + 1), …` (`trun_ton`).
* `cblock_block_via_shape`: the conclusion of `Dilemma.cblock_block` (`blockLen = 2`, the two written forms)
  re-derived from `shape_cB`, `shape_extend` and `blockLen_eq`: the model case is an instance of the law.

INSTANCES (`rfl`; `cB` is the model, `c1 … c5` the contexts of the notes; `x 0` is the hole):
* `cB = S (S [·]) S`, `r = 2`: 2 steps, end `x 0 | S y₁ ; y₁ (S y₁) ; y₂`; step 3: `none` (stopped at `x 0`).
* `c2 = S (S [·]) S S`, `r = 2`: 2 steps, end `x 0 | S S ; S (S S) ; y₁ ; y₂`: no fresh variable written.
* `c3 = S (S (S [·]) S) S`, `r = 3`: 3 steps, end `x 0 | S y₁ ; y₁ (S y₁) ; S y₁ ; y₂ ; y₃`: `y₁` twice.
* `c5 = S (S S) (S [·])`, `r = 3`: 4 steps, end `x 0 | y₂ ; y₁ y₂ ; y₁ (S x 0 y₁) y₂ ; y₃`: two CROSS items
  (`y₁ y₂`, and `y₁ (S x 0 y₁) y₂`, which also holds a copy of the driver).
* `c1 = S S (S [·]) S`, `r = 2`: 3 steps, end `y₁ | y₂ ; S x 0 S y₁ y₂`: head `y₁`, the first item.
  `c1_bare_invalid`: no phase with this driver context, `wr d = 0`, and a bare unpumped first item passes.

STATISTICS on the end items (`targs v`; the last template item is the rotating entry in the `KCert` format,
the positions past `r` are the pushed list):
`yCount r t` = the number of fresh variables among `x 1 … x r` occurring in `t`; `writes ends r` = the number of
`i ≤ r` whose own position `i - 1` holds `y_i` in a CHANGED form (layers added to slot `i`); `crossItems ends r`
= the number of end items holding two or more fresh variables.  `stats C r n = some (writes, crossItems)`:
`cB`: (1, 0); `c2`: (0, 0); `c3`: (1, 0); `c5`: (1, 2).  `c1` has no `x 0` head and no stats.

THE DEGREE CONJECTURE, as a `def`.  `GenericSingleVar` is the term-level stand-in for the briefed conjecture: for
every `NonDeg` driver context whose generic run arrives at `x 0`, every end item holds at most one fresh variable
(`SingleVar`).  **It is FALSE as stated**: `not_genericSingleVar`, witnessed by `c5` (`c5_nonDeg`, `shape_c5`; the
item `y₁ y₂`).  Its failure does not touch Goal I's update-level statement: `c5` with bare items fails the block
test (`CrossItem.c5_bare_fails`).  A cross item `y_a y_b` is the
Poet's predicted failure shape: in the `KCert` write format the written form of a bare slot `x j` is
`itrT cx (x j) wr`, which holds the one variable `x j`, so the cross item at a template position can be realized
only by compound items or repeated slots.  The conjecture that stands is `DegreeConjBare`: for a phase with bare,
pairwise distinct slot items that passes its block test, no template position of the shape holds two fresh
variables.  NOT PROVED here nor elsewhere on this branch: OPEN (the write-format lemmas of `CrossItem` are the
natural tools; `CrossItem.no_cross_at_slot` gives the slot-position half).

NOT CLAIMED.  Nothing about frames, rounds or the counter vector; nothing about compound template items or
pumped items at the arrival (see `arrival_invalid`); `DegreeConjBare` is a statement, not a theorem; the
statistics are definitions evaluated on five instances, not laws.  "Written", "cross" are readings of the
definitions `writes`, `crossItems`.  Nothing about universality.
-/

namespace BlockShape
open StallLaw (Tm cl trun tstep thdS ton thd targs xs thd_ton targs_ton stop_unique)
open MultiCounter (KCert Phase subK subst_ton subst_fill trun_subst)
open MultiCert (itrT)
open RoundCert (subst fill)
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ)
open OrbitImage.OrbitCouple (sr sw thdS_ton trun_ton ton_append)
local infixl:100 " ⋆ " => Tm.app

/-! ## The generic run -/

/-- The fresh template items `y₁ … y_r = x 1, …, x r`. -/
def ys (r : Nat) : List Tm := xs 1 r

/-- The generic block start: the driver context `C` around the driver variable `x 0`, on `r` fresh items. -/
def gen (C : Tm) (r : Nat) : Tm := ton (fill C (.x 0)) (ys r)

/-- The block shape of `C` with `r` items after `n` head steps. -/
def blockShape (C : Tm) (r n : Nat) : Option Tm := trun n (gen C r)

/-- The reading `x 0 := d`, `x (i + 1) := l[i]` (fresh variables past `l` are kept). -/
def itemSub (d : Tm) (l : List Tm) : Nat → Tm
  | 0 => d
  | i + 1 => l.getD i (.x (i + 1))

theorem getD_map (f : Tm → Tm) : ∀ (l : List Tm) (i : Nat), i < l.length → ∀ d d' : Tm,
    (l.map f).getD i d = f (l.getD i d')
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: l, i + 1, h, d, d' => getD_map f l i (Nat.lt_of_succ_lt_succ h) d d'

theorem map_xs_getD : ∀ (l : List Tm) (n : Nat) (σ : Nat → Tm),
    (∀ i, i < l.length → σ (n + i) = l.getD i (.x (n + i))) → (xs n l.length).map (subst σ) = l
  | [], _, _, _ => rfl
  | a :: l, n, σ, h => by
    have h0 : subst σ (.x n) = a := h 0 (Nat.succ_pos _)
    have h1 : ∀ i, i < l.length → σ (n + 1 + i) = l.getD i (.x (n + 1 + i)) := fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]; exact h (i + 1) (Nat.succ_lt_succ hi)
    show subst σ (.x n) :: (xs (n + 1) l.length).map (subst σ) = a :: l
    rw [h0, map_xs_getD l (n + 1) σ h1]

theorem ys_subst (d : Tm) (l : List Tm) : (ys l.length).map (subst (itemSub d l)) = l :=
  map_xs_getD l 1 (itemSub d l) (fun i _ => by rw [Nat.add_comm 1 i]; rfl)

/-- **The generic start reads to any start**: `x 0 := d`, items `:= l`. -/
theorem gen_subst (C d : Tm) (l : List Tm) : subst (itemSub d l) (gen C l.length) = ton (fill C d) l := by
  rw [gen, subst_ton, subst_fill, ys_subst]; rfl

/-- **The generic run reads to any run** (the engine is `MultiCounter.trun_subst`). -/
theorem run_of_shape (C d : Tm) (l : List Tm) {n : Nat} {v : Tm} (hv : blockShape C l.length n = some v) :
    trun n (ton (fill C d) l) = some (subst (itemSub d l) v) := by
  rw [← gen_subst]; exact trun_subst _ hv

theorem thdS_thd : ∀ t : Tm, thdS t = thdS (thd t)
  | .app f _ => thdS_thd f
  | .S | .K | .I | .x _ => rfl

/-- `xs n (k + m) = xs n k ++ xs (n + k) m`. -/
theorem xs_add : ∀ (k n m : Nat), xs n (k + m) = xs n k ++ xs (n + k) m
  | 0, n, m => by simp only [Nat.zero_add, xs, List.nil_append, Nat.add_zero]
  | k + 1, n, m => by
    rw [Nat.succ_add]
    show Tm.x n :: xs (n + 1) (k + m) = Tm.x n :: (xs (n + 1) k ++ xs (n + (k + 1)) m)
    rw [xs_add k (n + 1) m, Nat.add_assoc, Nat.add_comm 1 k]

/-- **Extension**: a shape with `r₀` items is a shape with `r₀ + k` items, the new items appended. -/
theorem shape_extend (C : Tm) (r₀ k n : Nat) {v : Tm} (hv : blockShape C r₀ n = some v) :
    blockShape C (r₀ + k) n = some (ton v (xs (r₀ + 1) k)) := by
  show trun n (ton (fill C (.x 0)) (ys (r₀ + k))) = _
  rw [ys, xs_add r₀ 1 k, ← ton_append, Nat.add_comm 1 r₀]
  exact trun_ton _ hv

/-! ## The shape law for a `KCert` phase -/

/-- The reading of a phase whose template is `ton (x d) items`: driver `x d`, items read through `sr c p`. -/
def readSub (c : KCert) (p : Phase) (d : Nat) (items : List Tm) : Nat → Tm :=
  itemSub (.x d) (items.map (subst (sr c p)))

theorem readSub_item (c : KCert) (p : Phase) (d : Nat) (items : List Tm) {i : Nat} (hi : i < items.length) :
    readSub c p d items (i + 1) = subst (sr c p) (items.getD i .S) :=
  getD_map _ items i hi _ _

theorem sr_drv (c : KCert) (p : Phase) {d : Nat} (hd : d < c.k) (hr : p.rdAt d = 1) :
    sr c p d = fill (c.cx d) (.x d) := by
  simp only [sr, subK, if_pos hd, hr]; rfl

theorem sw_drv (c : KCert) (p : Phase) {d : Nat} (hd : d < c.k) (hw : p.wrAt d = 0) : sw c p d = .x d := by
  simp only [sw, subK, if_pos hd, hw]; rfl

/-- **The block start is the read generic start.** -/
theorem blockStart_eq (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) :
    c.blockStart p = subst (readSub c p d items) (gen (c.cx d) items.length) := by
  show subst (sr c p) p.top = _
  have e : items.length = (items.map (subst (sr c p))).length := by simp
  rw [readSub, e, gen_subst, htop, subst_ton]
  show ton (sr c p d) _ = _
  rw [sr_drv c p hd hr]

/-- **The shape law.**  If the shape at `blockLen` is `some v` and the block test holds, the block end is the
read shape. -/
theorem block_of_shape (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) {v : Tm}
    (hv : blockShape (c.cx d) items.length p.blockLen = some v)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    c.blockEnd p = subst (readSub c p d items) v := by
  have h := trun_subst (readSub c p d items) hv
  rw [← blockStart_eq c p htop hd hr, hb] at h
  exact Option.some.inj h

theorem thd_blockEnd (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hw : p.wrAt d = 0) : thd (c.blockEnd p) = .x d := by
  show thd (ton (subst (sw c p) p.top) p.push) = _
  rw [thd_ton, htop, subst_ton, thd_ton]
  show thd (sw c p d) = _
  rw [sw_drv c p hd hw]; rfl

theorem thdS_blockEnd (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hw : p.wrAt d = 0) : thdS (c.blockEnd p) = false := by
  rw [thdS_thd, thd_blockEnd c p htop hd hw]; rfl

/-- **The block length is the generic stopping time.**  If the generic run arrives at the driver variable after
`n` steps, every phase with this driver context that passes its block test has `blockLen = n`, and its block end
is the read generic end. -/
theorem blockLen_eq (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {n : Nat} {u : List Tm}
    (hg : trun n (gen (c.cx d) items.length) = some (ton (.x 0) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = n ∧ c.blockEnd p = ton (.x d) (u.map (subst (readSub c p d items))) := by
  have h1 := trun_subst (readSub c p d items) hg
  rw [← blockStart_eq c p htop hd hr, subst_ton] at h1
  have hs1 : thdS (ton (subst (readSub c p d items) (.x 0)) (u.map (subst (readSub c p d items)))) = false := by
    rw [thdS_ton]; rfl
  obtain ⟨e1, e2⟩ := stop_unique hb (thdS_blockEnd c p htop hd hw) h1 hs1
  exact ⟨e1, e2⟩

/-- **Arrival at a fresh item kills the block test.**  If the generic run arrives at the fresh item `y (i + 1)`
and the read form of item `i` has a variable head `x j`, `j ≠ d`, no block test holds. -/
theorem arrival_invalid (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {m i : Nat} {u : List Tm}
    (hg : trun m (gen (c.cx d) items.length) = some (ton (.x (i + 1)) u))
    {j : Nat} (hj : thd (readSub c p d items (i + 1)) = .x j) (hne : j ≠ d)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : False := by
  have h1 := trun_subst (readSub c p d items) hg
  rw [← blockStart_eq c p htop hd hr, subst_ton] at h1
  have hs1 : thdS (ton (subst (readSub c p d items) (.x (i + 1))) (u.map (subst (readSub c p d items)))) =
      false := by
    rw [thdS_ton]
    show thdS (readSub c p d items (i + 1)) = false
    rw [thdS_thd, hj]; rfl
  obtain ⟨-, e⟩ := stop_unique h1 hs1 hb (thdS_blockEnd c p htop hd hw)
  have h2 := congrArg thd e
  rw [thd_ton, thd_blockEnd c p htop hd hw] at h2
  have h3 : (Tm.x j) = .x d := by rw [← hj]; exact h2
  exact hne (Tm.x.inj h3)

/-- **A bare, unpumped slot item at the arrival**: item `i` is `x j`, `j < c.k`, `j ≠ d`, `rd j = 0`. -/
theorem bare_item_invalid (c : KCert) (p : Phase) {d : Nat} {items : List Tm} (htop : p.top = ton (.x d) items)
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0) {m i : Nat} {u : List Tm}
    (hg : trun m (gen (c.cx d) items.length) = some (ton (.x (i + 1)) u))
    {j : Nat} (hi : i < items.length) (hitem : items.getD i .S = .x j) (hj : j < c.k) (hne : j ≠ d)
    (hrj : p.rdAt j = 0) (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : False := by
  apply arrival_invalid c p htop hd hr hw hg (j := j) _ hne hb
  rw [readSub_item c p d items hi, hitem]
  show thd (sr c p j) = _
  simp only [sr, subK, if_pos hj, hrj]; rfl

/-! ## Instances (designed contexts; `x 0` is the hole) -/

/-- The model driver context `S (S [·]) S`. -/
def cB : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S
/-- `S S (S [·]) S`: a bare `S` in front of the spine. -/
def c1 : Tm := .S ⋆ .S ⋆ (.S ⋆ .x 0) ⋆ .S
/-- `S (S [·]) S S`. -/
def c2 : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ .S
/-- `S (S (S [·]) S) S`. -/
def c3 : Tm := .S ⋆ (.S ⋆ (.S ⋆ .x 0) ⋆ .S) ⋆ .S
/-- `S (S S) (S [·])`: the Poet's cross-item context. -/
def c5 : Tm := .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0)

theorem shape_cB : blockShape cB 2 2 = some (ton (.x 0) [.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .x 2]) := rfl
theorem shape_cB_stop : blockShape cB 2 3 = none := rfl
theorem shape_c2 : blockShape c2 2 2 = some (ton (.x 0) [.S ⋆ .S, .S ⋆ (.S ⋆ .S), .x 1, .x 2]) := rfl
theorem shape_c3 : blockShape c3 3 3 =
    some (ton (.x 0) [.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .S ⋆ .x 1, .x 2, .x 3]) := rfl
theorem shape_c5 : blockShape c5 3 4 =
    some (ton (.x 0) [.x 2, .x 1 ⋆ .x 2, .x 1 ⋆ (.S ⋆ .x 0 ⋆ .x 1) ⋆ .x 2, .x 3]) := rfl
theorem shape_c1 : blockShape c1 2 3 = some (ton (.x 1) [.x 2, .S ⋆ .x 0 ⋆ .S ⋆ .x 1 ⋆ .x 2]) := rfl

/-- `c1` as a driver context with a bare, unpumped first item: no block test holds. -/
theorem c1_bare_invalid (c : KCert) (p : Phase) {d j : Nat} {t1 : Tm} (htop : p.top = ton (.x d) [.x j, t1])
    (hd : d < c.k) (hr : p.rdAt d = 1) (hw : p.wrAt d = 0)
    (hcx : ∀ u, fill (c.cx d) u = .S ⋆ .S ⋆ (.S ⋆ u) ⋆ .S) (hj : j < c.k) (hne : j ≠ d) (hrj : p.rdAt j = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : False := by
  have hg : trun 3 (gen (c.cx d) 2) = some (ton (.x 1) [.x 2, .S ⋆ .x 0 ⋆ .S ⋆ .x 1 ⋆ .x 2]) := by
    show trun 3 (ton (fill (c.cx d) (.x 0)) (ys 2)) = _
    rw [hcx]; exact shape_c1
  exact bare_item_invalid c p htop hd hr hw (i := 0) hg (Nat.succ_pos _) rfl hj hne hrj hb

/-- **The model case is an instance of the law**: the conclusion of `Dilemma.cblock_block` from `shape_cB`. -/
theorem cblock_block_via_shape (c : KCert) (p : Phase) {t0 t1 : Tm} {post : List Tm}
    (htop : p.top = ton (.x 0 ⋆ t0) (t1 :: post)) (hk : 0 < c.k)
    (hcx : ∀ u, fill (c.cx 0) u = .S ⋆ (.S ⋆ u) ⋆ .S) (hr0 : p.rdAt 0 = 1) (hw0 : p.wrAt 0 = 0)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    p.blockLen = 2 ∧ subst (sw c p) t0 = .S ⋆ subst (sr c p) t0 ∧
      subst (sw c p) t1 = subst (sr c p) t0 ⋆ (.S ⋆ subst (sr c p) t0) := by
  have htop' : p.top = ton (.x 0) (t0 :: t1 :: post) := htop
  have hg : trun 2 (gen (c.cx 0) (t0 :: t1 :: post).length) =
      some (ton (.x 0) ([.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .x 2] ++ xs 3 post.length)) := by
    have h := shape_extend cB 2 post.length 2 shape_cB
    rw [ton_append] at h
    show trun 2 (ton (fill (c.cx 0) (.x 0)) (ys (post.length + 2))) = _
    rw [hcx, Nat.add_comm]; exact h
  obtain ⟨hL, he⟩ := blockLen_eq c p htop' hk hr0 hw0 hg hb
  refine ⟨hL, ?_⟩
  have ee : c.blockEnd p = ton (.x 0) ((t0 :: t1 :: post).map (subst (sw c p)) ++ p.push) := by
    show ton (subst (sw c p) p.top) p.push = _
    rw [htop', subst_ton, ← ton_append]
    show ton (ton (sw c p 0) _) _ = _
    rw [sw_drv c p hk hw0]
  rw [ee] at he
  have ht := congrArg targs he
  rw [targs_ton, targs_ton] at ht
  simp only [targs, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at ht
  exact ⟨ht.1, ht.2.1⟩

/-! ## Statistics of the end items -/

/-- The number of fresh variables among `x 1 … x r` occurring in `t`. -/
def yCount (r : Nat) (t : Tm) : Nat := ((List.range r).map (· + 1)).countP (fun i => occ i t)

/-- Position `i - 1` holds `y_i` in a changed form: layers were added to item `i`. -/
def writtenAt (ends : List Tm) (i : Nat) : Bool :=
  let t := ends.getD (i - 1) (.x i)
  occ i t && decide (t ≠ .x i)

/-- The number of items `i ≤ r` written in place. -/
def writes (ends : List Tm) (r : Nat) : Nat := ((List.range r).map (· + 1)).countP (writtenAt ends)

/-- The number of end items holding two or more fresh variables. -/
def crossItems (ends : List Tm) (r : Nat) : Nat := ends.countP (fun t => decide (2 ≤ yCount r t))

/-- `(writes, crossItems)` of the shape, when the shape has the driver variable at the head. -/
def stats (C : Tm) (r n : Nat) : Option (Nat × Nat) :=
  (blockShape C r n).bind fun v => if thd v = .x 0 then some (writes (targs v) r, crossItems (targs v) r) else none

theorem stats_cB : stats cB 2 2 = some (1, 0) := rfl
theorem stats_c2 : stats c2 2 2 = some (0, 0) := rfl
theorem stats_c3 : stats c3 3 3 = some (1, 0) := rfl
theorem stats_c5 : stats c5 3 4 = some (1, 2) := rfl
theorem stats_c1 : stats c1 2 3 = none := rfl

/-! ## The degree conjecture, as a statement -/

/-- Every end item holds at most one fresh variable. -/
def SingleVar (r : Nat) (v : Tm) : Prop := ∀ t ∈ targs v, yCount r t ≤ 1

/-- THE DEGREE CONJECTURE AS BRIEFED, at the term level (the stand-in for the briefed conjecture): for every
`NonDeg` driver context whose generic run arrives at `x 0`, every end item holds at most one fresh variable.
FALSE: `not_genericSingleVar` (`c5`).  Its failure does not touch Goal I's update-level statement: `c5` with bare
items fails the block test (`CrossItem.c5_bare_fails`). -/
def GenericSingleVar : Prop :=
  ∀ C : Tm, NonDeg C → ∀ (r n : Nat) (v : Tm), blockShape C r n = some v → thd v = .x 0 → SingleVar r v

theorem c5_nonDeg : NonDeg c5 := ⟨rfl, _, _, rfl⟩

theorem not_genericSingleVar : ¬ GenericSingleVar := fun h => by
  have hs := h c5 c5_nonDeg 3 4 _ shape_c5 rfl (.x 1 ⋆ .x 2) (by rw [targs_ton]; simp [targs])
  exact absurd hs (by decide)

/-- THE CONJECTURE THAT STANDS (OPEN, not proved on this branch): a phase with bare, pairwise distinct slot
items, hole-keeping (`NonDeg`) contexts on the non-driver slots, that passes its block test has no cross item at
a template position of its shape. -/
def DegreeConjBare : Prop :=
  ∀ (c : KCert) (p : Phase) (d : Nat) (js : List Nat), p.top = ton (.x d) (js.map Tm.x) →
    d < c.k → p.rdAt d = 1 → p.wrAt d = 0 → (∀ j ∈ js, j < c.k ∧ j ≠ d) → js.Nodup →
    (∀ j ∈ js, NonDeg (c.cx j)) →
    trun p.blockLen (c.blockStart p) = some (c.blockEnd p) →
    ∀ v : Tm, blockShape (c.cx d) js.length p.blockLen = some v →
      ∀ i, i < js.length → yCount js.length ((targs v).getD i .S) ≤ 1

end BlockShape
