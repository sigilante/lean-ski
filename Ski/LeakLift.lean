import Ski.LeakDescent
open Term

/-!
# LeakLift: leak-freedom for APPLICATION free items, by abstraction (Goal J residue, pumped slots)

SETTING (as `BadWindow`, `LeakDescent`).  The open head run from `startT d y A1 A2 R = S y (x d) A1 A2 R…`, free
items `F = A2 :: R`, a LEAK is a window `S p q c` with `p` carrying `x d` and `q`, `c ∈ F` LITERALLY.
`LeakDescent.no_leak` settles the class "every free item is a variable".  Here the free items are arbitrary terms
(in `KCert`: the READ FORMS `itrT (cx j) (x j) (rdAt j)`, applications when `rdAt j ≥ 1`, i.e. pumped slots).

THE IDEA (proved).  Head reduction never looks inside an item until the item reaches the head.  Replace the free
items by fresh variables `x b, x (b+1), …` (`absT`, `absF`; `b ≥ bnd`, above every variable of `y`, `A1`, `F` and
`d`).  The abstracted run is covered by `LeakDescent.no_leak`; by `MultiCounter.trun_subst` the actual run is its
image under `sig b F` (`x (b+i) := F_i`) step for step, for as long as the abstracted run is defined.
* `leak_lift`: a leak of the actual run at a time `s < L`, where the abstracted run is defined up to `L`, is the
  image of a leak of the abstracted run — PROVIDED the free items are free of `x d` and every free item has a PRIVATE MARKER (`Marked`: a variable
  `x w`, `w ≠ d`, absent from `y`, `A1`, occurring in no other free item except literal duplicates).  The marker
  rules out literal coincidences: an abstracted item `q'` with `σ q' = F_i` must contain a fresh variable whose
  image carries the marker, i.e. whose image is `F_i`, and then `q'` is that variable (`sz_lt`, a size count).
* `noLeak_of_noStall` (free items free of `x d`, `Marked`): if the abstracted run ENDS CLEANLY at some time `L` (head neither `S` nor a fresh variable,
  `cleanAt`) then the actual run has NO LEAK AT ANY TIME: before `L` by `leak_lift` + `no_leak`, from `L` on the
  actual run has stopped with the same head.  `noUnfold d y A1 F L` is that condition as a `Bool`; it depends on
  `y`, `A1`, the NUMBER of free items and the naming base `b = bnd …` (which reads their variables) only — not otherwise on what the free items are.
* `headSy_i_noUnfold` (KCert, class W, `PhaseOk`): `RestTidy.headSy_i_noLeak` with its no-leak hypothesis replaced
  by `Marked` on the read forms and `noUnfold … L = true`: every free slot (positions `≥ 2`, pumped or not)
  satisfying the `RestTidy` hypotheses conserves, `wr j = rd j`.

INSTANCES (kernel `decide`, hand-built, no search).  CENSUS: in `Ex15.c15`, `Ex39.c39` and `OrbitCouple.c3` the
only pumped non-driver slot is slot 1 = `A1`, not a free item (free items: closed `W`, `T0`, `S`, and `c3`'s `x 2`
with `rd = 0`); and in all three the abstracted run (the same run for all three: `y = S`, `A1 = S S (x 1)`)
UNFOLDS the first free item at time 4 (`census_unfolds`), so `noUnfold` fails for every `L` there.  Independently, their closed free items `W`, `T0`, `S` have no marker, so `Marked` fails too: the theorem would not cover the census even without the unfolding.
HAND-BUILT: `inst_noLeak` / `inst_laws` (term level, driver `y = S S`, `A1 = S S (x 1)`, two pumped free items
`S S (x 2)`, `S S (x 3)`, the second in a REST position): no leak, `Law2`, `LawAt` at every rest position.
`cP` (a three-slot `KCert`, driver context `S (S S) [·]`, template `g Y H`, slot 2 pumped `rd = 1` in free
position 2, `PhaseOk 0` by `decide`): `cP_conserves` through `headSy_i_noUnfold`.  As for `RestTidy`'s instances,
`wr 2 = rd 2` is also readable off `cP`'s data: the instance checks that the hypotheses discharge, it is not a
new conservation fact.

NOT CLAIMED / OPEN.  Free items that ARE unfolded during the run (the abstracted run reaches a fresh head): then
`σ` no longer commutes past that time — this is the census case (c15, c39, c3 unfold `W`, `T0`, `S`).  Free items
without a private marker (closed items, or items sharing a slot variable with another item, `y` or `A1`): literal
coincidences are not excluded.  No `KCert` from the census is covered; no pumped REST (`R`) slot inside a
checked certificate was built (`cP`'s pumped slot is `A2`; with this driver a template has no room for `R`).
No search was run.
-/

namespace LeakLift
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app occ_trun occ_subst)
open OrbitImage.OrbitCouple (thdS_ton trun_add occ_ton_inv sr)
open RoundCert (subst)
open MultiCounter (trun_subst subst_ton)
open SecondArg (startT)
open BadWindow (Leak LeakAt)
open FirstArrival (thd_S)

local infixl:100 " ⋆ " => Tm.app

/-! ## Fresh variables, the substitution back, bounds -/

/-- `n` fresh variables `x b, x (b+1), …`. -/
def zs (b n : Nat) : List Tm := (List.range n).map fun i => .x (b + i)

/-- The abstracted free items `x b :: x (b+1) :: …` (`n + 1` of them). -/
def absF (b n : Nat) : List Tm := .x b :: zs (b + 1) n

/-- The abstracted start `S y (x d) A1 (x b) (x (b+1)) …` (`n` rest items). -/
def absT (d : Nat) (y A1 : Tm) (b n : Nat) : Tm := startT d y A1 (.x b) (zs (b + 1) n)

/-- The substitution back: `x (b + i) := F_i`, every other variable kept. -/
def sig (b : Nat) (F : List Tm) (v : Nat) : Tm := if b ≤ v then F.getD (v - b) (.x v) else .x v

/-- One more than the largest variable index (`0` for a closed term). -/
def mv : Tm → Nat
  | .x i => i + 1
  | .app f a => max (mv f) (mv a)
  | _ => 0

def mvL : List Tm → Nat
  | [] => 0
  | f :: l => max (mv f) (mvL l)

/-- The naming base: above every variable of `y`, `A1`, the free items, and `d`. -/
def bnd (d : Nat) (y A1 : Tm) (F : List Tm) : Nat := max (max (mv y) (mv A1)) (max (d + 1) (mvL F))

theorem lt_mv : ∀ {w : Nat} {t : Tm}, occ w t = true → w < mv t
  | _, .x i, h => by simp only [occ, decide_eq_true_eq] at h; subst h; simp [mv]
  | _, .app f a, h => by
    rcases occ_app.1 h with h | h
    · exact Nat.lt_of_lt_of_le (lt_mv h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_mv h) (Nat.le_max_right _ _)
  | _, .S, h | _, .K, h | _, .I, h => by simp [occ] at h

theorem mv_le_mvL : ∀ {F : List Tm} {f : Tm}, f ∈ F → mv f ≤ mvL F
  | [], _, h => by cases h
  | _ :: _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (mv_le_mvL h) (Nat.le_max_right _ _)

/-- What `bnd ≤ b` gives: every variable of `y`, `A1`, `F` is below `b`, and so is `d`. -/
theorem bnd_facts {d b : Nat} {y A1 : Tm} {F : List Tm} (hb : bnd d y A1 F ≤ b) :
    (∀ w, occ w y = true → w < b) ∧ (∀ w, occ w A1 = true → w < b) ∧ d < b ∧
    (∀ f ∈ F, ∀ w, occ w f = true → w < b) := by
  unfold bnd at hb
  have h1 := Nat.max_le.1 hb
  have h2 := Nat.max_le.1 h1.1
  have h3 := Nat.max_le.1 h1.2
  refine ⟨fun w hw => by have := lt_mv hw; omega, fun w hw => by have := lt_mv hw; omega, by omega,
    fun f hf w hw => by have := lt_mv hw; have := mv_le_mvL hf; omega⟩

theorem sig_lt {b : Nat} {F : List Tm} {v : Nat} (h : v < b) : sig b F v = .x v := by
  simp only [sig, if_neg (Nat.not_le.2 h)]

theorem subst_fix {b : Nat} {F : List Tm} : ∀ {t : Tm}, (∀ w, occ w t = true → w < b) → subst (sig b F) t = t
  | .x v, h => sig_lt (h v (by simp [occ]))
  | .app f a, h => by
    show Tm.app (subst _ f) (subst _ a) = _
    rw [subst_fix (fun w hw => h w (occ_app.2 (Or.inl hw))), subst_fix (fun w hw => h w (occ_app.2 (Or.inr hw)))]
  | .S, _ | .K, _ | .I, _ => rfl

theorem subst_zs {b : Nat} (A2 : Tm) (R : List Tm) : (zs (b + 1) R.length).map (subst (sig b (A2 :: R))) = R := by
  apply List.ext_getElem (by simp [zs])
  intro i h1 h2
  simp only [zs, List.getElem_map, List.getElem_range]
  show sig b (A2 :: R) (b + 1 + i) = R[i]
  simp only [sig, if_pos (by omega : b ≤ b + 1 + i), show b + 1 + i - b = i + 1 by omega]
  simp [h2]

/-! ## The actual run is the image of the abstracted run -/

theorem subst_absT {d b : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b) :
    subst (sig b (A2 :: R)) (absT d y A1 b R.length) = startT d y A1 A2 R := by
  have e0 : sig b (A2 :: R) b = A2 := by simp [sig]
  unfold absT startT
  rw [subst_ton, List.map_cons, subst_zs]
  show ton (Tm.app (Tm.app (Tm.app .S (subst _ y)) (sig b _ d)) (subst _ A1)) (sig b _ b :: R) = _
  rw [subst_fix hy, subst_fix h1, sig_lt hd, e0]

/-- **Run lifting** (`trun_subst`): wherever the abstracted run is defined, the actual run is its image. -/
theorem run_lift {d b s : Nat} {y A1 A2 u : Tm} {R : List Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b) (h : trun s (absT d y A1 b R.length) = some u) :
    trun s (startT d y A1 A2 R) = some (subst (sig b (A2 :: R)) u) := by
  rw [← subst_absT hy h1 hd]; exact trun_subst _ h

/-- A run defined up to `L` is `S`-headed at every earlier time. -/
theorem prefix_S {t v : Tm} {s L : Nat} (hs : s < L) (h : trun L t = some v) :
    ∃ u, trun s t = some u ∧ thdS u = true := by
  obtain ⟨k, rfl⟩ : ∃ k, L = s + (k + 1) := ⟨L - s - 1, by omega⟩
  rw [trun_add (k + 1) s t] at h
  cases hu : trun s t with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu, Option.bind_some] at h
    refine ⟨u, rfl, ?_⟩
    cases e : thdS u with
    | true => rfl
    | false => simp [trun, e] at h

theorem ton_S_inj {l l' : List Tm} (h : ton .S l = ton .S l') : l = l' := by
  have := congrArg targs h
  simpa [targs_ton, targs] using this

theorem subst_S_headed (σ : Nat → Tm) {u : Tm} (hs : thdS u = true) :
    subst σ u = ton .S ((targs u).map (subst σ)) := by
  have e := TwinLaw.eq_ton u
  rw [thd_S hs] at e
  calc subst σ u = subst σ (ton .S (targs u)) := congrArg _ e
    _ = _ := by rw [subst_ton]; rfl

theorem getD_lt {l : List Tm} {i : Nat} {d : Tm} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_ge {l : List Tm} {i : Nat} {d : Tm} (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-! ## Private markers rule out literal coincidences -/

/-- Each free item has a PRIVATE MARKER: a variable `x w`, `w ≠ d`, absent from `y` and `A1`, that occurs in no
other free item (literal duplicates of the item excepted). -/
def Marked (d : Nat) (y A1 : Tm) (F : List Tm) : Prop :=
  ∀ f ∈ F, ∃ w, occ w f = true ∧ w ≠ d ∧ occ w y = false ∧ occ w A1 = false ∧ ∀ g ∈ F, occ w g = true → g = f

/-- Term size. -/
def sz : Tm → Nat
  | .app f a => sz f + sz a + 1
  | _ => 1

theorem sz_le {σ : Nat → Tm} {v : Nat} : ∀ {t : Tm}, occ v t = true → sz (σ v) ≤ sz (subst σ t)
  | .x i, h => by simp only [occ, decide_eq_true_eq] at h; subst h; exact Nat.le_refl _
  | .app f a, h => by
    show _ ≤ sz (subst σ f) + sz (subst σ a) + 1
    rcases occ_app.1 h with h | h
    · have := sz_le (σ := σ) h; omega
    · have := sz_le (σ := σ) h; omega
  | .S, h | .K, h | .I, h => by simp [occ] at h

/-- A term properly containing `x v` has a strictly larger image than `x v`. -/
theorem sz_lt {σ : Nat → Tm} {v : Nat} : ∀ {t : Tm}, occ v t = true → t ≠ .x v → sz (σ v) < sz (subst σ t)
  | .x i, h, hne => by simp only [occ, decide_eq_true_eq] at h; subst h; exact absurd rfl hne
  | .app f a, h, _ => by
    show _ < sz (subst σ f) + sz (subst σ a) + 1
    rcases occ_app.1 h with h | h
    · have := sz_le (σ := σ) h; omega
    · have := sz_le (σ := σ) h; omega
  | .S, h, _ | .K, h, _ | .I, h, _ => by simp [occ] at h

/-- **No literal coincidence**: an abstracted term `q` (variables from `y`, `A1`, `x d`, or the fresh range)
whose image is a free item IS a fresh variable. -/
theorem coincide {d b : Nat} {y A1 : Tm} {F : List Tm} (hM : Marked d y A1 F)
    (hF : ∀ f ∈ F, ∀ w, occ w f = true → w < b) {q : Tm}
    (hq : ∀ w, occ w q = true → occ w y = true ∨ occ w A1 = true ∨ w = d ∨ (b ≤ w ∧ w < b + F.length))
    (hmem : subst (sig b F) q ∈ F) : ∃ v, q = .x v ∧ b ≤ v ∧ v < b + F.length := by
  obtain ⟨w, hw, hwd, hwy, hw1, huniq⟩ := hM _ hmem
  have hwb : w < b := hF _ hmem w hw
  obtain ⟨v, hv, hwv⟩ := occ_subst w (sig b F) q hw
  rcases Nat.lt_or_ge v b with hvb | hvb
  · rw [sig_lt hvb] at hwv
    simp only [occ, decide_eq_true_eq] at hwv
    subst hwv
    rcases hq v hv with h | h | h | h
    · rw [hwy] at h; cases h
    · rw [hw1] at h; cases h
    · exact absurd h hwd
    · exact (Nat.lt_irrefl 0 (by omega)).elim
  · simp only [sig, if_pos hvb] at hwv
    rcases Nat.lt_or_ge (v - b) F.length with hl | hl
    · rw [getD_lt hl] at hwv
      have e := huniq _ (List.getElem_mem hl) hwv
      have es : sig b F v = subst (sig b F) q := by
        simp only [sig, if_pos hvb, getD_lt hl]; exact e
      cases (inferInstance : Decidable (q = .x v)) with
      | isTrue hq' => exact ⟨v, hq', hvb, by omega⟩
      | isFalse hq' =>
        have := sz_lt (σ := sig b F) hv hq'
        rw [es] at this; exact (Nat.lt_irrefl 0 (by omega)).elim
    · rw [getD_ge hl] at hwv
      simp only [occ, decide_eq_true_eq] at hwv
      exact (Nat.lt_irrefl 0 (by omega)).elim

/-- The signature transfers back: an image carrying `x d` comes from a term carrying `x d`. -/
theorem occ_back {d b : Nat} {F : List Tm} (hFd : ∀ f ∈ F, occ d f = false) (hd : d < b) {p : Tm}
    (h : occ d (subst (sig b F) p) = true) : occ d p = true := by
  obtain ⟨v, hv, hdv⟩ := occ_subst d (sig b F) p h
  rcases Nat.lt_or_ge v b with hvb | hvb
  · rw [sig_lt hvb] at hdv
    simp only [occ, decide_eq_true_eq] at hdv
    subst hdv; exact hv
  · simp only [sig, if_pos hvb] at hdv
    rcases Nat.lt_or_ge (v - b) F.length with hl | hl
    · rw [getD_lt hl, hFd _ (List.getElem_mem hl)] at hdv; cases hdv
    · rw [getD_ge hl] at hdv
      simp only [occ, decide_eq_true_eq] at hdv
      exact (Nat.lt_irrefl 0 (by omega)).elim

/-! ## Lifting a leak; no leak before the abstracted run stops -/

/-- The variables of the abstracted start: those of `y`, `A1`, `x d`, and the fresh range. -/
theorem occ_absT {d b n w : Nat} {y A1 : Tm} (h : occ w (absT d y A1 b n) = true) :
    occ w y = true ∨ occ w A1 = true ∨ w = d ∨ (b ≤ w ∧ w < b + (n + 1)) := by
  unfold absT startT at h
  rcases occ_ton_inv w _ _ h with h | ⟨a, ha, h⟩
  · simp only [occ, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h)
  · rcases List.mem_cons.1 ha with rfl | ha
    · simp only [occ, decide_eq_true_eq] at h; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      simp only [List.mem_range] at hi
      simp only [occ, decide_eq_true_eq] at h; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem mem_absF {b n v : Nat} (h1 : b ≤ v) (h2 : v < b + (n + 1)) : Tm.x v ∈ absF b n := by
  rcases Nat.lt_or_ge v (b + 1) with h | h
  · have e : v = b := by omega
    subst e; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨v - (b + 1), List.mem_range.2 (by omega),
      by show Tm.x (b + 1 + (v - (b + 1))) = Tm.x v; congr 1; omega⟩)

/-- **The abstracted run never leaks** (`LeakDescent.no_leak`: its free items are fresh variables). -/
theorem abs_no_leak {d b n : Nat} {y A1 : Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b) : ∀ s, ¬ LeakAt d (absF b n) (absT d y A1 b n) s :=
  LeakDescent.no_leak fun f hf => by
    have hv : ∃ v, f = .x v ∧ b ≤ v := by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨b, rfl, Nat.le_refl _⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hf; exact ⟨b + 1 + i, rfl, by omega⟩
    obtain ⟨v, rfl, hv⟩ := hv
    refine ⟨v, rfl, by omega, ?_, ?_⟩
    · cases e : occ v y with
      | false => rfl
      | true => have := hy v e; exact (Nat.lt_irrefl 0 (by omega)).elim
    · cases e : occ v A1 with
      | false => rfl
      | true => have := h1 v e; exact (Nat.lt_irrefl 0 (by omega)).elim

/-- **Leak lifting.**  If the abstracted run is defined up to `L` and every free item has a private marker
(free items free of `x d`), a leak of the actual run at a time `s < L` is the image of a leak of the abstracted
run at time `s`. -/
theorem leak_lift {d b L s : Nat} {y A1 A2 v : Tm} {R : List Tm} (hb : bnd d y A1 (A2 :: R) ≤ b)
    (hM : Marked d y A1 (A2 :: R)) (hFd : ∀ f ∈ A2 :: R, occ d f = false)
    (hL : trun L (absT d y A1 b R.length) = some v) (hs : s < L)
    (hk : LeakAt d (A2 :: R) (startT d y A1 A2 R) s) : LeakAt d (absF b R.length) (absT d y A1 b R.length) s := by
  obtain ⟨hy, h1, hd, hF⟩ := bnd_facts hb
  obtain ⟨u, hu, hsu⟩ := prefix_S hs hL
  obtain ⟨p, q, c, R', hst, hp, hq, hc⟩ := hk
  rw [run_lift hy h1 hd hu, subst_S_headed _ hsu] at hst
  have e := ton_S_inj (Option.some.inj hst)
  have hvar : ∀ z ∈ targs u, ∀ w, occ w z = true →
      occ w y = true ∨ occ w A1 = true ∨ w = d ∨ (b ≤ w ∧ w < b + (A2 :: R).length) := fun z hz w hw =>
    occ_absT (occ_trun w hu (Arrival.occ_of_mem_targs w u z hz hw))
  rcases ht : targs u with _ | ⟨p', _ | ⟨q', _ | ⟨c', R''⟩⟩⟩ <;> rw [ht] at e hvar <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨vq, rfl, hq1, hq2⟩ := coincide hM hF (hvar _ (by simp)) hq
  obtain ⟨vc, rfl, hc1, hc2⟩ := coincide hM hF (hvar _ (by simp)) hc
  refine ⟨p', .x vq, .x vc, R'', ?_, occ_back hFd hd hp, mem_absF hq1 hq2, mem_absF hc1 hc2⟩
  rw [hu, TwinLaw.eq_ton u, thd_S hsu, ht]

/-- The abstracted run ENDS CLEANLY at `u`: its head is neither `S` nor a fresh variable. -/
def cleanAt (b : Nat) (u : Tm) : Bool :=
  !thdS u && (match thd u with
    | .x n => decide (n < b)
    | _ => true)

theorem thdS_subst_clean {b : Nat} {F : List Tm} : ∀ {u : Tm}, cleanAt b u = true →
    thdS (subst (sig b F) u) = false
  | .app f _, h => thdS_subst_clean (u := f) h
  | .x n, h => by
    simp only [cleanAt, thdS, thd, Bool.not_false, Bool.true_and, decide_eq_true_eq] at h
    show thdS (sig b F n) = false
    rw [sig_lt h]; rfl
  | .S, h => by simp [cleanAt, thdS] at h
  | .K, _ => rfl
  | .I, _ => rfl

/-- **No leak, ever, when the abstracted run ends cleanly** (no free item is unfolded): marked free items free
of `x d`, base `b ≥ bnd`.  Before `L` by `leak_lift` and `abs_no_leak`; from `L` on the actual run has stopped
(its head at `L` is the abstracted head, neither `S` nor substituted). -/
theorem noLeak_of_noStall {d b L : Nat} {y A1 A2 u : Tm} {R : List Tm} (hb : bnd d y A1 (A2 :: R) ≤ b)
    (hM : Marked d y A1 (A2 :: R)) (hFd : ∀ f ∈ A2 :: R, occ d f = false)
    (hL : trun L (absT d y A1 b R.length) = some u) (hc : cleanAt b u = true) :
    ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s := by
  obtain ⟨hy, h1, hd, _⟩ := bnd_facts hb
  intro s hk
  rcases Nat.lt_or_ge s L with hs | hs
  · exact abs_no_leak hy h1 hd s (leak_lift hb hM hFd hL hs hk)
  · have hact := run_lift (A2 := A2) hy h1 hd hL
    have hns : thdS (subst (sig b (A2 :: R)) u) = false := thdS_subst_clean hc
    obtain ⟨p, q, c, R', hst, _⟩ := hk
    obtain ⟨k, rfl⟩ : ∃ k, s = L + k := ⟨s - L, by omega⟩
    rw [trun_add k L, hact, Option.bind_some] at hst
    cases k with
    | zero =>
      simp only [trun, Option.some.injEq] at hst
      rw [hst, thdS_ton] at hns; cases hns
    | succ k => simp [trun, hns] at hst

/-- **The no-unfold condition** as a `Bool`: the abstracted run (fresh base `bnd d y A1 F`, `F.length - 1` rest
items) ends cleanly at time `L`.  It reads `y`, `A1`, the number of free items and the base only. -/
def noUnfold (d : Nat) (y A1 : Tm) (F : List Tm) (L : Nat) : Bool :=
  match trun L (absT d y A1 (bnd d y A1 F) (F.length - 1)) with
  | some u => cleanAt (bnd d y A1 F) u
  | none => false

/-- `noLeak_of_noStall` with the decidable condition. -/
theorem noLeak_of_noUnfold {d L : Nat} {y A1 A2 : Tm} {R : List Tm} (hM : Marked d y A1 (A2 :: R))
    (hFd : ∀ f ∈ A2 :: R, occ d f = false) (hU : noUnfold d y A1 (A2 :: R) L = true) :
    ∀ s, ¬ LeakAt d (A2 :: R) (startT d y A1 A2 R) s := by
  unfold noUnfold at hU
  cases hu : trun L (absT d y A1 (bnd d y A1 (A2 :: R)) ((A2 :: R).length - 1)) with
  | none => rw [hu] at hU; cases hU
  | some u =>
    rw [hu] at hU
    exact noLeak_of_noStall (Nat.le_refl _) hM hFd hu hU

/-! ## The KCert corollary: pumped free slots conserve when no free item is unfolded -/

/-- **Free slots conserve, pumped or not** (class W, driver-headed, `PhaseOk`): the hypotheses of
`RestTidy.headSy_i_noLeak`, with its no-leak hypothesis replaced by private markers on the read forms and the
decidable no-unfold condition on the abstracted run. -/
theorem headSy_i_noUnfold (c : MultiCounter.KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, RoundCert.fill (c.cx (c.ph i).drv) u = .S ⋆ y ⋆ u)
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : OrbitImage.NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hyd : occ (c.ph i).drv y = false) (h1d : occ (c.ph i).drv a1 = false)
    (hitd : ∀ u ∈ a2 :: rest, occ (c.ph i).drv u = false)
    (hoth : ∀ u ∈ a2 :: rest, u = (a2 :: rest).getD m .S ∨ occ j u = false)
    (hM : Marked (c.ph i).drv y (subst (sr c (c.ph i)) a1) ((a2 :: rest).map (subst (sr c (c.ph i)))))
    {L : Nat}
    (hU : noUnfold (c.ph i).drv y (subst (sr c (c.ph i)) a1) ((a2 :: rest).map (subst (sr c (c.ph i)))) L = true) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  have hd : (c.ph i).drv < c.k := hP.1
  refine RestTidy.headSy_i_noLeak c i hP htop hcx hm hj hn ho hzm hyd h1d hitd hoth ?_
  refine noLeak_of_noUnfold hM ?_ hU
  intro f hf
  have hf' : f ∈ (a2 :: rest).map (subst (sr c (c.ph i))) := hf
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf'
  exact UntouchedSuffix.sr_free c _ hd (hitd u hu)

/-! ## Instances (hand-built; no search) -/

/-- A run that stops at `N` with no clean end before `N` has no clean end at all. -/
theorem noUnfold_never {d : Nat} {y A1 : Tm} {F : List Tm} {N : Nat}
    (hN : trun N (absT d y A1 (bnd d y A1 F) (F.length - 1)) = none)
    (hlt : ∀ L, L < N → noUnfold d y A1 F L = false) : ∀ L, noUnfold d y A1 F L = false := by
  intro L
  rcases Nat.lt_or_ge L N with h | h
  · exact hlt L h
  · unfold noUnfold
    rw [CoupledDesign.trun_none_of_le hN L h]

section census
open MultiCounter
open StallLaw (cl)

/-- CENSUS (`c15`, `c39`, `c3`, phase 0, template `g Y …`, driver context `S S [·]`, so `y = S`): the read form
of `A1 = x 1` is `S S (x 1)` in each, the free items are the closed `W`, `T0`, and `S :: [x 2]` (`c3`, `rd 2 = 0`). -/
theorem census_shape :
    (Ex15.c15.ph 0).top = ton (.x 0 ⋆ .x 1 ⋆ cl Ex15.W) [] ∧ (Ex39.c39.ph 0).top = ton (.x 0 ⋆ .x 1 ⋆ cl Ex39.T0) [] ∧
    (OrbitImage.OrbitCouple.c3.ph 0).top = ton (.x 0 ⋆ .x 1 ⋆ .S) [.x 2] := ⟨rfl, rfl, rfl⟩

/-- CENSUS: in all three the abstracted run unfolds the first free item (fresh head `x b` at time 4, then
stops), so `noUnfold` fails at EVERY time `L`: the theorem covers none of these phases. -/
theorem census_unfolds :
    (∀ L, noUnfold 0 .S (subst (sr Ex15.c15 (Ex15.c15.ph 0)) (.x 1))
      ([cl Ex15.W].map (subst (sr Ex15.c15 (Ex15.c15.ph 0)))) L = false) ∧
    (∀ L, noUnfold 0 .S (subst (sr Ex39.c39 (Ex39.c39.ph 0)) (.x 1))
      ([cl Ex39.T0].map (subst (sr Ex39.c39 (Ex39.c39.ph 0)))) L = false) ∧
    (∀ L, noUnfold 0 .S (subst (sr OrbitImage.OrbitCouple.c3 (OrbitImage.OrbitCouple.c3.ph 0)) (.x 1))
      ([.S, .x 2].map (subst (sr OrbitImage.OrbitCouple.c3 (OrbitImage.OrbitCouple.c3.ph 0)))) L = false) ∧
    (trun 4 (absT 0 .S (.S ⋆ .S ⋆ .x 1) 2 0)).map thd = some (.x 2) ∧
    (trun 4 (absT 0 .S (.S ⋆ .S ⋆ .x 1) 3 1)).map thd = some (.x 3) :=
  ⟨noUnfold_never (N := 6) (by decide +kernel) (by decide +kernel),
   noUnfold_never (N := 6) (by decide +kernel) (by decide +kernel),
   noUnfold_never (N := 6) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

end census

/-! ### Term level: two pumped free items, the second in a REST position -/

/-- `S S (x i)`: one `S S [·]` layer over slot `i`. -/
def ss (i : Nat) : Tm := .S ⋆ .S ⋆ .x i

/-- Driver `y = S S`, `A1 = S S (x 1)`, free items `S S (x 2)`, `S S (x 3)`: the abstracted run arrives at
`x 0` after 3 steps without unfolding a free item. -/
theorem inst_noUnfold : noUnfold 0 (.S ⋆ .S) (ss 1) [ss 2, ss 3] 3 = true := by decide +kernel

theorem inst_marked : Marked 0 (.S ⋆ .S) (ss 1) [ss 2, ss 3] := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩
  · rw [List.mem_singleton] at hf; subst hf
    exact ⟨3, by decide, by decide, by decide, by decide, by decide⟩

theorem inst_noLeak : ∀ s, ¬ LeakAt 0 [ss 2, ss 3] (startT 0 (.S ⋆ .S) (ss 1) (ss 2) [ss 3]) s :=
  noLeak_of_noUnfold inst_marked (by decide) inst_noUnfold

/-- `Law2` and `LawAt` at every position for this run with application free items (`RestTidy`). -/
theorem inst_laws :
    (∀ v, (∀ r ∈ [ss 3], occ v r = false) → SecondArg.Law2 0 v (.S ⋆ .S) (ss 1) (ss 2) [ss 3]) ∧
    (∀ v m, (∀ r ∈ [ss 2, ss 3], r = [ss 2, ss 3].getD m .S ∨ occ v r = false) →
      NonDriverHead.LawAt 0 v m (.S ⋆ .S) (ss 1) (ss 2) [ss 3]) :=
  RestTidy.law2_and_lawAt_of_noLeak (by decide) (by decide) (by decide) (by decide) inst_noLeak

/-! ### A checked phase with a pumped free slot: `cP` -/

section cPsec
open MultiCounter
open StallLaw (cl)

/-- The driver context `S (S S) [·]` (`y = S S`). -/
def Dp : Tm := .app (cl (S ⬝ (S ⬝ S))) (.x 0)
/-- The driver base `S (S (S S)) (S (S S))`: `B0 Y H → S (S S) Y (S (S S) Y) H` in one step. -/
def B0 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))
/-- Read forms: `A1 = S (S S) (x 1)`, `X2 = S S (x 2)`. -/
def A1p : Tm := .S ⋆ (.S ⋆ .S) ⋆ .x 1
def X2p : Tm := ss 2

/-- Three slots: `g` (driver, context `Dp`), `Y` (context `Dp`, the driver's source), `H` (context `S S [·]`,
PUMPED: `rd 2 = 1`, in free position 2).  Template `g Y H`; the block `S (S S) g A1 X2 →³ g A1 X2 (A1 (g A1) X2)`
reads one driver layer and leaves `A1`, `X2` in place; the frame `B0 Y X2 →¹ S (S S) Y (S (S S) Y) X2`. -/
def cP : KCert where
  ctxs := [Dp, Dp, Ex15.D]
  bases := [B0, B0, Ex15.B]
  phases := [{ top := .x 0 ⋆ .x 1 ⋆ .x 2, drv := 0, blockLen := 3, rd := [1, 1, 1], wr := [0, 1, 1], zn := .S,
               push := [A1p ⋆ (.x 0 ⋆ A1p) ⋆ X2p], frameLen := 1, cr := [0, 0, 1], src := [1, 1, 2],
               ex := [1, 1, 1], fz := .S, fpush := [] }]
  trLen := 0
  n0 := [0, 0, 0]
  z0 := S

theorem cP_ok : cP.PhaseOk 0 := by decide +kernel

theorem cP_reads : subst (sr cP (cP.ph 0)) (.x 1) = A1p ∧ [Tm.x 2].map (subst (sr cP (cP.ph 0))) = [X2p] := by
  decide +kernel

theorem cP_marked : Marked 0 (cl (S ⬝ S)) (subst (sr cP (cP.ph 0)) (.x 1)) ([Tm.x 2].map (subst (sr cP (cP.ph 0)))) := by
  rw [cP_reads.1, cP_reads.2]
  intro f hf
  rw [List.mem_singleton] at hf; subst hf
  exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩

theorem cP_noUnfold : noUnfold 0 (cl (S ⬝ S)) (subst (sr cP (cP.ph 0)) (.x 1))
    ([Tm.x 2].map (subst (sr cP (cP.ph 0)))) 3 = true := by decide +kernel

/-- **The pumped free slot `H` of `cP` conserves, through `headSy_i_noUnfold`** (also readable off the data,
`wr 2 = rd 2 = 1`; the instance checks that the hypotheses discharge). -/
theorem cP_conserves : (cP.ph 0).wrAt 2 = (cP.ph 0).rdAt 2 :=
  headSy_i_noUnfold cP 0 cP_ok (y := cl (S ⬝ S)) (a1 := .x 1) (a2 := .x 2) (rest := []) rfl (fun _ => rfl)
    (m := 0) (by decide) (j := 2) (by decide) ⟨rfl, _, _, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun u hu => Or.inl (by rw [List.mem_singleton] at hu; rw [hu]; rfl)) cP_marked cP_noUnfold

end cPsec

end LeakLift
