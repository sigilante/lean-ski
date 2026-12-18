import Ski.BadWindow
open Term

/-!
# RestTidy: `LawAt` through `Tidy`, and the unrolled run split (Goal J residue, open sentence (b))

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal J residue, 2026-12-18).  Builds on `BadWindow` (the order invariant
`Tidy`, free set `F = A2 :: R`, the `Leak` window) and `NonDriverHead` (`LawAt`, `headSy_i_wr_eq_rd`,
`position_map`, `unrolled`).

1. REST POSITIONS THROUGH `Tidy` (proved, every `y`; `y`, `A1`, `A2`, `R` free of `x d`).  `BadWindow.Tidy` already
constrains EVERY argument after an `x d`-carrier, not only the second: `tidy_after`, `tidy_arrival_at`.  Hence
`arrival_at_or_leak`: at every arrival `x d A1' B₁ B₂ …` of the run from `S y (x d) A1 A2 R…`, each `B_{m+1}`
(argument `m + 1`, the slot of the `m`-th item of `A2 :: R`) carries `x d` or is literally an item of `A2 :: R`, or
a leak window came strictly earlier.  `lawAt_of_noLeak`: with the (sufficient, not necessary) hypothesis "every item of `A2 :: R` is
literally the `m`-th item or is free of `x v`", `NonDriverHead.LawAt d v m` holds when the run passes no leak.
`law2_and_lawAt_of_noLeak`: one no-leak fact gives `Law2` and `LawAt` at every `m` together.
`headSy_i_noLeak` (KCert, class W, `PhaseOk`): with `y` and every template item free of `x drv`, every item of
`a2 :: rest` other than (literally) the `m`-th free of `x j`, slot `j` non-degenerate and not `Z`, and NO LEAK
window on the run from the block start (free set = the read items `a2 :: rest`), `wr j = rd j`.
SHARP REDUCTION.  The leak predicate `LeakAt d (A2 :: R) (startT d y A1 A2 R)` mentions neither `m` nor `v`: open
sentence (b) for rest positions `≥ 3` (rest item `m ≥ 1`) in class W, driver-headed, is reduced (one way: no leak implies both; the converse is not claimed; rest positions keep their own hypothesis on `x v`) to the
leak-reachability question of open sentence (a).  Proving that no run reaches a leak would settle both; reaching
a leak does not by itself refute either (`BadWindow`: a leak is sufficient, not necessary, for losing `Tidy`).

2. THE UNROLLED RUN OF AN `S`-HEADED TEMPLATE, SPLIT (proved).  `unrolled_split`: if the template run reaches the
driver at the head after `a` steps (items `items`) and the generic run of `D = cx drv` on `|items|` fresh items is
defined for `n` steps (shape `g`), the unrolled template runs `a + n` steps and ends at `g` read back
(`x 0 := x drv`, `y_i :=` item `i` unrolled).  `splitEnd` computes that end; `unrolled_of_splitEnd`,
`position_map_split`, `identity_of_split`: `position_map` / `identity_conserves_unrolled` with the run hypothesis
replaced by (i) `splitEnd c p a n = some E`, (ii) `a + n = blockLen`, (iii) `E = ton (subst π top) P`.
CORRECTION TO THE BRIEF'S CASE.  "The generic run of `D` arrives on bare items", placed after the template prefix (the arrival hypothesis `hg` of `BlockShape.blockLen_eq`, whose other hypothesis, a driver-headed template, cannot hold here at all;
with `rdAt drv = 1`) NEVER happens inside a passing block with a non-variable head: `unrolled_arrival_invalid` (no bare `x drv` head at
any time `≤ blockLen` of the unrolled run) and `shape_no_arrival`.  The block of an `S`-headed template ends
mid-run of `D`, where the template recurs; so the discharge needs the shape at the CUT `n = blockLen − a`, not at
an arrival.
STILL NEEDED (precisely).  Hypothesis (iii), the end-instance equation, is checked, not derived: nothing here says
when the cut shape of `D`, read back, is an instance of the template.  Not covered: the template run reaching a
NON-driver variable at the head before the driver (a pumped or exposed slot); the generic run of `D` stopping at a
fresh item `y_i` before `n` steps (the unrolled run then enters the item; a nested split would be needed); the
template run not reaching the driver within the block (then `T = top` and `identity_conserves_top` apply directly).

INSTANCES (`decide +kernel`, three named LINEAR samples, no search): `c00_split` (`a = 3`, `n = 3`; re-derives
`c00_unrolled_run`'s end), `c01_split` (`a = 8 = blockLen`, `n = 0`; `Z := Y (S (S (S S)) g (S (S (S S)) Y))`),
`c04_split` (`a = 6`, `n = 3`, identity instance); `c01_identity`, `c04_identity` through `identity_of_split`
(these slots conserve trivially anyway, `NonDriverHead.conserveAt_ofMulti`; the instances check the split, not a
new conservation fact).  `P01`, `P04` are read off the computed end (`pushOf`), so (iii) is checked as "the
computed end begins with `subst π top`".

NOT CLAIMED.  Leak-freedom of any run; `LawAt` or `Law2` outright; the end-instance equation in general; anything
about pumped head slots, census classes beyond the three samples, or universality.
-/

namespace RestTidy
open StallLaw (Tm trun thd targs thd_ton targs_ton ton)
open OrbitImage.VarLaw (occ occ_app)
open OrbitImage.OrbitCouple (trun_add sr sw)
open TwinLaw (eq_ton)
open SecondArg (startT)
open LawTwo (trun_succ_start)
open BadWindow (Tidy tidy_of_ton tidy_one tidy_trun LeakAt)
open NonDriverHead (LawAt)
open MultiCounter (KCert Phase)
open RoundCert (subst fill)

local infixl:100 " ⋆ " => Tm.app

/-! ## 1. Every argument after the first, at an arrival of a tidy term, is signed or free -/

/-- In a tidy spine `f a₀ a₁ …` with `f` a carrier of `x d` (not the bare variable), every `aₖ` is signed or free. -/
theorem tidy_after {d : Nat} {F : List Tm} : ∀ (args : List Tm) {f : Tm}, occ d f = true → f ≠ .x d →
    Tidy d F (ton f args) → ∀ (k : Nat) (B : Tm), args[k]? = some B → occ d B = true ∨ B ∈ F
  | [], _, _, _, _, k, B, hB => by simp at hB
  | a :: R, f, hf, hne, h, k, B, hB => by
    have h' : Tidy d F (ton (f ⋆ a) R) := h
    cases k with
    | zero =>
      have e : a = B := by simpa using hB
      subst e
      exact (tidy_of_ton R h').1 hf hne
    | succ k =>
      exact tidy_after R (occ_app.2 (Or.inl hf)) (by intro e; cases e) h' k B (by simpa using hB)

/-- At a tidy arrival `x d A1' B₁ B₂ …`, every argument after `A1'` is signed or free. -/
theorem tidy_arrival_at {d : Nat} {F : List Tm} {t : Tm} (h : Tidy d F t) (hh : thd t = .x d)
    {m : Nat} {B : Tm} (hB : (targs t)[m + 1]? = some B) : occ d B = true ∨ B ∈ F := by
  have e : t = ton (.x d) (targs t) := by rw [← hh]; exact eq_ton t
  cases hA : targs t with
  | nil => rw [hA] at hB; cases hB
  | cons A1' rest =>
    rw [hA] at hB e
    rw [e] at h
    exact tidy_after rest (f := .x d ⋆ A1') (by simp [occ]) (by intro e; cases e) h m B (by simpa using hB)

/-- **The leak law at every argument position `m + 1`** (the analogue of `BadWindow.arrival_or_leak`, which is the
case `m = 0`).  With `y`, `A1`, `A2`, `R` free of `x d`: at every arrival `t` (head `x d`) of the run from
`S y (x d) A1 A2 R…`, the argument `m + 1` (the slot of the `m`-th item of `A2 :: R`) carries `x d` or IS an item
of `A2 :: R` (literally), or a leak window came strictly earlier.  The leak predicate does not depend on `m`. -/
theorem arrival_at_or_leak {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    {L : Nat} {t : Tm} (h : trun L (startT d y A1 A2 R) = some t) (hh : thd t = .x d)
    {m : Nat} {B : Tm} (hB : (targs t)[m + 1]? = some B) :
    (occ d B = true ∨ B ∈ A2 :: R) ∨ ∃ s, s < L ∧ LeakAt d (A2 :: R) (startT d y A1 A2 R) s := by
  cases L with
  | zero =>
    exfalso
    simp only [trun, Option.some.injEq] at h
    subst h
    unfold startT at hh
    rw [thd_ton] at hh
    cases hh
  | succ L =>
    rw [trun_succ_start] at h
    rcases tidy_trun (tidy_one hy h1 h2 hR) h with g | ⟨s, hs, p, q, c, R'', hst, hl⟩
    · exact Or.inl (tidy_arrival_at g hh hB)
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, p, q, c, R'', by rw [trun_succ_start]; exact hst, hl⟩

/-- **`LawAt` unless a leak.**  Hypothesis on `v` (sufficient, not necessary): every item of `A2 :: R` is literally the `m`-th item or
is free of `x v`.  Then `LawAt d v m` holds when the run passes no leak window.  (For `m = 0` this weakens the
hypothesis of `BadWindow.law2_of_noLeak`: an item of `R` equal to `A2` may carry `x v`.) -/
theorem lawAt_of_noLeak {d v m : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    (hv : ∀ r ∈ A2 :: R, r = (A2 :: R).getD m .S ∨ occ v r = false)
    (hn : ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s) : LawAt d v m y A1 A2 R := by
  intro L t B ht hh hB
  rcases arrival_at_or_leak hy h1 h2 hR ht hh hB with (hd | hm) | ⟨s, _, hl⟩
  · exact Or.inr (Or.inr hd)
  · rcases hv B hm with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact (hn s hl).elim

/-- **One leak question for (a) and (b).**  Under no leak (and the freeness in `x d`), `Law2` (with `R` free of
`x v`) and `LawAt` at EVERY rest position `m` (with every item other than the `m`-th free of `x v`) hold together:
the leak predicate is the same for all positions. -/
theorem law2_and_lawAt_of_noLeak {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    (hn : ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s) :
    (∀ v, (∀ r ∈ R, occ v r = false) → SecondArg.Law2 d v y A1 A2 R) ∧
    (∀ v m, (∀ r ∈ A2 :: R, r = (A2 :: R).getD m .S ∨ occ v r = false) → LawAt d v m y A1 A2 R) :=
  ⟨fun _ hRv => BadWindow.law2_of_noLeak hy h1 h2 hR hRv hn,
    fun _ _ hv => lawAt_of_noLeak hy h1 h2 hR hv hn⟩

/-! ## 2. The `KCert` corollary: under no leak, a slot in rest item `m` conserves -/

theorem mem_getD {l : List Tm} {m : Nat} (hm : m < l.length) : l.getD m .S ∈ l :=
  List.mem_of_getElem? (NonDriverHead.getElem?_getD l m hm)

/-- **(b) for every rest position, reduced to the leak question.**  Class W (template `x drv a1 a2 rest…`, driver
context `u ↦ S y u`, `PhaseOk`), a slot `j` of non-degenerate context in rest item `m` (template argument `m + 2`),
not `Z`.  Freeness in the driver: `y` and every template item free of `x drv`.  Freeness in the slot: every
template item of `a2 :: rest` is literally the `m`-th one or free of `x j`.  If the run from the block start passes
NO LEAK window (`BadWindow.LeakAt` with free set the read items), then `wr j = rd j`. -/
theorem headSy_i_noLeak (c : KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, fill (c.cx (c.ph i).drv) u = .S ⋆ y ⋆ u)
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : OrbitImage.NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hyd : occ (c.ph i).drv y = false) (h1d : occ (c.ph i).drv a1 = false)
    (hitd : ∀ u ∈ a2 :: rest, occ (c.ph i).drv u = false)
    (hoth : ∀ u ∈ a2 :: rest, u = (a2 :: rest).getD m .S ∨ occ j u = false)
    (hnl : ∀ s, ¬ LeakAt (c.ph i).drv (subst (sr c (c.ph i)) a2 :: rest.map (subst (sr c (c.ph i))))
      (startT (c.ph i).drv y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
        (rest.map (subst (sr c (c.ph i))))) s) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  have hd : (c.ph i).drv < c.k := hP.1
  have hlaw : LawAt (c.ph i).drv j m y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
      (rest.map (subst (sr c (c.ph i)))) := by
    refine lawAt_of_noLeak hyd (UntouchedSuffix.sr_free c _ hd h1d)
      (UntouchedSuffix.sr_free c _ hd (hitd a2 (List.mem_cons_self ..))) ?_ ?_ hnl
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      exact UntouchedSuffix.sr_free c _ hd (hitd u (List.mem_cons_of_mem _ hu))
    · intro r hr
      have hr' : r ∈ (a2 :: rest).map (subst (sr c (c.ph i))) := hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr'
      rcases hoth u hu with e | e
      · left
        rw [e]
        exact (BlockShape.getD_map _ _ _ hm .S .S).symm
      · exact Or.inr (UntouchedSuffix.sr_free c _ hj e)
  exact NonDriverHead.headSy_i_wr_eq_rd c i hP htop hcx hm hj hn ho (hitd _ (mem_getD hm)) hzm hlaw

/-! ## 3. (b1)(ii): the unrolled run SPLIT into the template prefix and the generic run of the driver context -/

open NonDriverHead (NonVarHead unroll unrolled srU subst_unrolled position_map conserve_of_sr_sw)
open BlockShape (blockShape itemSub run_of_shape)

/-- **The split.**  If the open run of the TEMPLATE reaches the driver at the head after `a` steps, with items
`items`, and the generic run of the driver context `D = cx drv` on `|items|` fresh items is defined for `n` steps
(shape `g`), then the unrolled template runs `a + n` steps and ends at `g` read with `x 0 := x drv`,
`y_i := item i` unrolled.  (`n = 0` is allowed: then the end is `D[x drv]` applied to the unrolled items.) -/
theorem unrolled_split (c : KCert) (p : Phase) {a n : Nat} {items : List Tm} {g : Tm}
    (ha : trun a p.top = some (ton (.x p.drv) items))
    (hs : blockShape (c.cx p.drv) items.length n = some g) :
    trun (a + n) (unrolled c p) =
      some (subst (itemSub (.x p.drv) (items.map (subst (unroll c p)))) g) := by
  have h1 := MultiCounter.trun_subst (unroll c p) ha
  rw [MultiCounter.subst_ton] at h1
  have e : subst (unroll c p) (.x p.drv) = fill (c.cx p.drv) (.x p.drv) := by
    show unroll c p p.drv = _
    simp [unroll]
  rw [e] at h1
  have h2 := run_of_shape (c.cx p.drv) (.x p.drv) (items.map (subst (unroll c p))) (n := n)
    (by rw [List.length_map]; exact hs)
  rw [trun_add n a, show unrolled c p = subst (unroll c p) p.top from rfl, h1, Option.bind_some, h2]

/-- **No bare driver arrival inside an `S`-headed block.**  For a template with a non-variable head, the unrolled
open run cannot reach `x drv` at the head at any time `≤ blockLen` of a passing block: the actual run would stop
there (the reading keeps `x drv`), before or at a block end that is not variable-headed.  So `BlockShape.blockLen_eq`'s
hypothesis (an arrival of the generic run) never describes the inside of an `S`-headed block. -/
theorem unrolled_arrival_invalid (c : KCert) (p : Phase) (hh : NonVarHead p.top) (hd : p.drv < c.k)
    (hr : p.rdAt p.drv = 1) {m : Nat} {u : List Tm} (hm : m ≤ p.blockLen)
    (hg : trun m (unrolled c p) = some (ton (.x p.drv) u))
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : False := by
  have h1 := MultiCounter.trun_subst (srU c p) hg
  rw [subst_unrolled c p hd hr, MultiCounter.subst_ton] at h1
  have e : subst (srU c p) (.x p.drv) = .x p.drv := by
    show srU c p p.drv = _
    simp [srU]
  rw [e] at h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  cases k with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [hk, h1] at hb
    have h3 := congrArg thd (Option.some.inj hb)
    rw [thd_ton] at h3
    have h4 : thd (c.blockEnd p) = thd p.top := by
      show thd (ton (subst (sw c p) p.top) p.push) = _
      rw [thd_ton]; exact (NonDriverHead.subst_nonvar _ _ hh).1
    exact hh p.drv (by rw [← h4, ← h3]; rfl)
  | succ k =>
    rw [hk, trun_add (k + 1) m, h1, Option.bind_some, Nat.add_comm k 1,
      trun_add k 1, UntouchedSuffix.trun_one, OrbitImage.OrbitCouple.thdS_ton] at hb
    cases hb

/-- **The arrival hypothesis of `BlockShape.blockLen_eq`, placed after the template prefix, is contradictory inside a passing block with a non-variable head (and `rdAt drv = 1`).**  If the template run
reaches the driver at time `a` and the generic run of `D` then ARRIVES (head `x 0`) after `n'` steps with
`a + n' ≤ blockLen`, no block test holds. -/
theorem shape_no_arrival (c : KCert) (p : Phase) (hh : NonVarHead p.top) (hd : p.drv < c.k)
    (hr : p.rdAt p.drv = 1) {a n' : Nat} {items u : List Tm}
    (ha : trun a p.top = some (ton (.x p.drv) items))
    (hs : blockShape (c.cx p.drv) items.length n' = some (ton (.x 0) u)) (hl : a + n' ≤ p.blockLen)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) : False := by
  have h := unrolled_split c p ha hs
  rw [MultiCounter.subst_ton] at h
  exact unrolled_arrival_invalid c p hh hd hr hl h hb

/-- The split end, computed (`none` unless the template run reaches the driver at the head at time `a`). -/
def splitEnd (c : KCert) (p : Phase) (a n : Nat) : Option Tm :=
  match trun a p.top with
  | some t => if thd t = .x p.drv then
      (blockShape (c.cx p.drv) (targs t).length n).map
        (subst (itemSub (.x p.drv) ((targs t).map (subst (unroll c p)))))
    else none
  | none => none

theorem unrolled_of_splitEnd (c : KCert) (p : Phase) {a n : Nat} {E : Tm} (h : splitEnd c p a n = some E) :
    trun (a + n) (unrolled c p) = some E := by
  unfold splitEnd at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hh
      cases hs : blockShape (c.cx p.drv) (targs t).length n with
      | none => rw [hs] at h; cases h
      | some g =>
        rw [hs, Option.map_some] at h
        have et : t = ton (.x p.drv) (targs t) := by rw [← hh]; exact eq_ton t
        rw [et] at ht
        rw [unrolled_split c p ht hs]; exact h
    · cases h
  · cases h

/-- **The position map through the split.**  `position_map` with `T = unrolled`, its run hypothesis replaced by
the split: the template run reaches the driver at time `a`, the generic run of `D` is defined for
`n = blockLen − a` more steps, and the computed end is a template instance `ton (subst π top) P`. -/
theorem position_map_split (c : KCert) (p : Phase) (hh : NonVarHead p.top) (hd : p.drv < c.k)
    (hr : p.rdAt p.drv = 1) {a n : Nat} {E : Tm} {π : Nat → Tm} {P : List Tm}
    (hE : splitEnd c p a n = some E) (hl : a + n = p.blockLen) (hinst : E = ton (subst π p.top) P)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) :
    (∀ j, occ j p.top = true → subst (srU c p) (π j) = sw c p j) ∧ P.map (subst (srU c p)) = p.push :=
  position_map c p hh (subst_unrolled c p hd hr) (by rw [← hl, unrolled_of_splitEnd c p hE, hinst]) hb

/-- **Identity positions conserve, through the split** (`identity_conserves_unrolled` with its run hypothesis
discharged by `splitEnd`). -/
theorem identity_of_split (c : KCert) (p : Phase) (hh : NonVarHead p.top) (hd : p.drv < c.k)
    (hr : p.rdAt p.drv = 1) {a n : Nat} {E : Tm} {π : Nat → Tm} {P : List Tm}
    (hE : splitEnd c p a n = some E) (hl : a + n = p.blockLen) (hinst : E = ton (subst π p.top) P)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    {j : Nat} (hj : j < c.k) (hjd : j ≠ p.drv) (hn : OrbitImage.NonDeg (c.cx j)) (ho : occ j p.top = true)
    (hπ : π j = .x j) : p.wrAt j = p.rdAt j :=
  NonDriverHead.identity_conserves_unrolled c p hh hd hr
    (by rw [← hl, unrolled_of_splitEnd c p hE, hinst]) hb hj hjd hn ho hπ

/-! ## 4. Instances (kernel): three LINEAR samples -/

open MultiCounter (ofMulti)
open NonDriverHead (c00K ph00 π00 P00)

/-- The push part of a computed end, for a template `top` (the arguments past those of `top`). -/
def pushOf (top : Tm) (E : Option Tm) : List Tm := (E.map fun e => (targs e).drop (targs top).length).getD []

/-- LINEAR sample 0 (`S (S S) g Y Z`): split `a = 3` (template run to the driver), `n = 3` (generic run of `D`);
the split end is `c00_unrolled_run`'s instance. -/
theorem c00_split : splitEnd c00K ph00 3 3 = some (ton (subst π00 ph00.top) P00) ∧ 3 + 3 = ph00.blockLen := by
  decide +kernel

def c01K : KCert := ofMulti LinearCerts.c01
def ph01 : Phase := c01K.ph 0
/-- `Z := Y (S (S (S S)) g (S (S (S S)) Y))`, `g`, `Y` kept. -/
def π01 (j : Nat) : Tm :=
  if j = 2 then .x 1 ⋆ (.S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .x 0 ⋆ (.S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .x 1)) else .x j
def P01 : List Tm := pushOf ph01.top (splitEnd c01K ph01 8 0)

/-- LINEAR sample 1 (`S (S (S S)) g (S (S (S S)) Y) Z`, block 8): the template run alone reaches the driver at the
block end (`a = 8`, `n = 0`); unrolled, the end is a template instance. -/
theorem c01_split : splitEnd c01K ph01 8 0 = some (ton (subst π01 ph01.top) P01) ∧ 8 + 0 = ph01.blockLen := by
  decide +kernel

def c04K : KCert := ofMulti LinearCerts.c04
def ph04 : Phase := c04K.ph 0
def P04 : List Tm := pushOf ph04.top (splitEnd c04K ph04 6 3)

/-- LINEAR sample 4 (`S (S S) (S (S S)) g Y`, block 9): `a = 6`, `n = 3`; the end instance is the identity. -/
theorem c04_split : splitEnd c04K ph04 6 3 = some (ton (subst Tm.x ph04.top) P04) ∧ 6 + 3 = ph04.blockLen := by
  decide +kernel

theorem c01_top_S : NonVarHead ph01.top := by
  intro i h
  have e : thd ph01.top = .S := by decide +kernel
  rw [e] at h; cases h

theorem c04_top_S : NonVarHead ph04.top := by
  intro i h
  have e : thd ph04.top = .S := by decide +kernel
  rw [e] at h; cases h

theorem c01_block : trun ph01.blockLen (c01K.blockStart ph01) = some (c01K.blockEnd ph01) := by decide +kernel
theorem c04_block : trun ph04.blockLen (c04K.blockStart ph04) = some (c04K.blockEnd ph04) := by decide +kernel

/-- `identity_of_split` on sample 1: the counter `Y` is at an identity position. -/
theorem c01_identity : ph01.wrAt 1 = ph01.rdAt 1 :=
  identity_of_split c01K ph01 c01_top_S (by decide) (by decide) c01_split.1 c01_split.2 rfl c01_block
    (j := 1) (by decide) (by decide) ⟨rfl, _, _, rfl⟩ (by decide +kernel) rfl

/-- `identity_of_split` on sample 4. -/
theorem c04_identity : ph04.wrAt 1 = ph04.rdAt 1 :=
  identity_of_split c04K ph04 c04_top_S (by decide) (by decide) c04_split.1 c04_split.2 rfl c04_block
    (j := 1) (by decide) (by decide) ⟨rfl, _, _, rfl⟩ (by decide +kernel) rfl

end RestTidy
