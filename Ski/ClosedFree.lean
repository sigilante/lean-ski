import Ski.LeakLift
open Term

/-!
# ClosedFree: closed free items are program (Goal J residue, the census case)

SETTING (as `BadWindow`, `RestTidy`, `LeakLift`).  The open head run from `startT d y A1 A2 R = S y (x d) A1 A2 R…`,
items `I = A2 :: R`, `y`, `A1`, `I` free of `x d`.  `Law2` / `LawAt` speak of items carrying `x v`; a CLOSED
item (no variable, `hasVar = false`) carries none, so it is treated as PROGRAM, not as a free item.

FIRST, THE CENSUS IS ALREADY COVERED BY AN EARLIER LAW (checked).  In `c15`, `c39`, `c3` the only pumped non-driver
slot is slot 1 = `A1`, and it lies in the frozen prefix: `Arrival.c15_prefix_conserves` (existing),
`c39_prefix_conserves`, `c3_prefix_conserves` (new, same proof: class W, arity 2, `goodAt` after two generic
steps).  `census_conserve`: `ConserveAt` at phase 0 for all three, by laws (slot 1 by the prefix law; `c3`'s slot 2,
`rd = wr = 0`, by `headSy_i_noUnfoldC` below).  (`ConserveAt` is decidable and these three hold by `decide` on the data; what is new is that the run laws discharge them — a check of the laws, not new information about the certificates.)  So "the census case" was a gap of the general leak theory only.

PROVED (every `y`, `A1`, `I` free of `x d`).
1. `TidyC d F`: after every compound `x d`-carrier (other than bare `x d`) an argument is signed, in `F`, or CLOSED.  It survives every step but
   a `LeakC` window `S p q c` (`p` signed, `q`, `c` each in `F` or closed, NOT both closed): `tidyC_trun`.
   (Two closed items give a closed `q c`; a closed item next to a slot-carrying one is still a leak.)
2. `arrivalC_or_leak`, `lawAtC_of_noLeakC`, `law2C_of_noLeakC`: the `RestTidy`/`BadWindow` laws with `LeakC`
   for `Leak`; the hypothesis on `x v` is asked of SLOT-CARRYING items only.  `headSy_i_noLeakC` (KCert, class W).
3. `laws_of_closed`: if every item is closed there is no `LeakC` at all (by definition); the content is that `TidyC` holds along the whole run, so every arrival argument is signed or closed, so `Law2` and `LawAt` hold for EVERY
   `v`, `m`, with no run condition.
4. THE LIFT, abstracting only the slot-carrying items (`absL`, `absTC`: item `i` becomes `x (b+i)` iff it has a
   variable; closed items stay concrete and may be unfolded).  `run_liftC`; `leak_liftC` (needs `MarkedC`:
   private markers for slot-carrying items only); `noLeakC_of_noUnfoldC`; KCert corollary `headSy_i_noUnfoldC`:
   rest slots conserve when every slot-carrying read item is marked and `noUnfoldC … L = true`, i.e. the
   partially abstracted run ends cleanly at `L` (head neither `S` nor fresh: no slot-carrying item unfolded)
   AND passes no `LeakC` window before `L`.  The second half is CHECKED by `decide`, not proved:
   `LeakDescent.no_leak` covers all-variable item lists, not a mix of fresh variables and closed items.

INSTANCES (`decide +kernel`, no search).  CENSUS: `census_laws` (`c15`, `c39`: items `W`, `T0` closed, so the
slot-carrying set is EMPTY and `Law2`, `LawAt` hold for every `v`, `m` on their runs; this gives no conservation
fact, as no slot sits in a rest item); `c3`: items `S` (closed, unfolded at time 4, `LeakLift.census_unfolds`)
and `x 2` (`rd 2 = 0`, marked): `c3_noUnfoldC` (`L = 5`), `c3_slot2_conserves` (readable off the data too).
HAND-BUILT (term level, not a `KCert`): `y = S`, `A1 = S S (x 1)`, items `K0 = S (S S)` (closed, UNFOLDED) and
`S S (x 3)` (pumped, not unfolded): `hb_noUnfoldC` (`L = 7`), `hb_not_leakLift` (`LeakLift` covers it neither by
`noUnfold` nor by `Marked`), `hb_laws` (`LawAt` at `m = 1` for every `v`; `Law2` for `v ≠ 3`).

WHAT REMAINS.  Slot-carrying items that ARE unfolded during the run (the abstracted run reaches a fresh head):
not covered.  The abstracted no-`LeakC` check is per instance, not a theorem.  Slot-carrying items without a private
marker.  No pumped rest slot inside a checked `KCert` with a closed unfolded item was built (the hand-built case is
term level).  NOT CLAIMED: anything beyond the named instances; universality.  No search was run.
-/

namespace ClosedFree
open StallLaw (Tm cl trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app occ_trun occ_subst)
open OrbitImage (hasVar)
open OrbitImage.OrbitCouple (thdS_ton trun_add occ_of_closed sr)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open SecondArg (startT Law2)
open UntouchedSuffix (trun_one)
open LawTwo (trun_succ_start not_arrival_zero)
open BadWindow (Tidy tidy_one)
open NonDriverHead (LawAt)
open RoundCert (subst)
open MultiCounter (KCert Phase trun_subst subst_ton)

local infixl:100 " ⋆ " => Tm.app

/-! ## 1. The invariant `TidyC`: closed items count as program -/

/-- After an `x d`-carrier an argument is ADMISSIBLE if it is a member of `F` or CLOSED (no variable). -/
def Adm (F : List Tm) (a : Tm) : Prop := a ∈ F ∨ hasVar a = false

/-- `BadWindow.Tidy` with closed arguments admitted after a carrier. -/
def TidyC (d : Nat) (F : List Tm) : Tm → Prop
  | .app f a => (occ d f = true → f ≠ .x d → occ d a = true ∨ Adm F a) ∧ TidyC d F f ∧ TidyC d F a
  | _ => True

/-- A LEAK window over `F` with closed items: `p` carries `x d`, `q` and `c` are admissible, and they are not
both closed (two closed items give a closed `q c`, which is admissible). -/
def LeakC (d : Nat) (F : List Tm) (p q c : Tm) : Prop :=
  occ d p = true ∧ Adm F q ∧ Adm F c ∧ (hasVar q = true ∨ hasVar c = true)

instance (d : Nat) (F : List Tm) (p q c : Tm) : Decidable (LeakC d F p q c) := by
  unfold LeakC Adm; infer_instance

/-- A `LeakC` window at time `s` of the run from `t0`. -/
def LeakAtC (d : Nat) (F : List Tm) (t0 : Tm) (s : Nat) : Prop :=
  ∃ p q c R, trun s t0 = some (ton .S (p :: q :: c :: R)) ∧ LeakC d F p q c

theorem tidyC_of_tidy {d : Nat} {F : List Tm} : ∀ {t : Tm}, Tidy d F t → TidyC d F t
  | .app _ _, h => ⟨fun e n => (h.1 e n).imp_right Or.inl, tidyC_of_tidy h.2.1, tidyC_of_tidy h.2.2⟩
  | .S, _ | .K, _ | .I, _ | .x _, _ => trivial

theorem tidyC_of_ton {d : Nat} {F : List Tm} : ∀ (R : List Tm) {f : Tm}, TidyC d F (ton f R) → TidyC d F f
  | [], _, h => h
  | _ :: R, _, h => (tidyC_of_ton R h).2.1

theorem tidyC_ton_transfer {d : Nat} {F : List Tm} : ∀ (R : List Tm) {f g : Tm},
    occ d f = occ d g → f ≠ .x d → g ≠ .x d → (TidyC d F f → TidyC d F g) →
    TidyC d F (ton f R) → TidyC d F (ton g R)
  | [], _, _, _, _, _, hfg, h => hfg h
  | r :: R, f, g, he, hf, _, hfg, h => by
    refine tidyC_ton_transfer R (f := f ⋆ r) (g := g ⋆ r) (by simp only [occ, he])
      (by intro e; cases e) (by intro e; cases e) ?_ h
    rintro ⟨c, tf, tr⟩
    exact ⟨fun hog _ => c (he ▸ hog) hf, hfg tf, tr⟩

/-- **One step keeps `TidyC` unless the window is a `LeakC`.** -/
theorem tidyC_window {d : Nat} {F : List Tm} {p q c : Tm} (h : TidyC d F (.S ⋆ p ⋆ q ⋆ c))
    (hn : ¬ LeakC d F p q c) : TidyC d F (p ⋆ c ⋆ (q ⋆ c)) := by
  obtain ⟨hc, ⟨hq, ⟨_, _, tp⟩, tq⟩, tc⟩ := h
  have hpc : occ d p = true → occ d c = true ∨ Adm F c :=
    fun e => hc (by simp [occ, e]) (by intro h; cases h)
  have hqc : occ d q = true → occ d c = true ∨ Adm F c :=
    fun e => hc (by simp [occ, e]) (by intro h; cases h)
  have hpq : occ d p = true → occ d q = true ∨ Adm F q :=
    fun e => hq (by simp [occ, e]) (by intro h; cases h)
  have top : occ d (p ⋆ c) = true → p ⋆ c ≠ .x d → occ d (q ⋆ c) = true ∨ Adm F (q ⋆ c) := by
    intro e _
    rcases occ_app.1 e with ep | ec
    · rcases hpq ep with eq | mq
      · exact Or.inl (occ_app.2 (Or.inl eq))
      · rcases hpc ep with ec | mc
        · exact Or.inl (occ_app.2 (Or.inr ec))
        · cases hvq : hasVar q with
          | true => exact absurd ⟨ep, mq, mc, Or.inl hvq⟩ hn
          | false =>
            cases hvc : hasVar c with
            | true => exact absurd ⟨ep, mq, mc, Or.inr hvc⟩ hn
            | false =>
              refine Or.inr (Or.inr ?_)
              show (hasVar q || hasVar c) = false
              rw [hvq, hvc]; rfl
    · exact Or.inl (occ_app.2 (Or.inr ec))
  exact ⟨top, ⟨fun e _ => hpc e, tp, tc⟩, ⟨fun e _ => hqc e, tq, tc⟩⟩

theorem tidyC_step {d : Nat} {F : List Tm} {t t' p q c : Tm} {R : List Tm} (hs : thdS t = true)
    (ht : targs t = p :: q :: c :: R) (h : tstep t = some t') (hg : TidyC d F t) (hn : ¬ LeakC d F p q c) :
    TidyC d F t' := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  have et : t = ton (.S ⋆ p ⋆ q ⋆ c) R := by rw [eq_ton t, thd_S hs, ht]; rfl
  have et' : t' = ton (p ⋆ c ⋆ (q ⋆ c)) R := by
    rw [eq_ton t', h1, h2, ← OrbitImage.OrbitCouple.ton_append, ← eq_ton p]; rfl
  rw [et] at hg; rw [et']
  have hS : TidyC d F (.S ⋆ p ⋆ q ⋆ c) := tidyC_of_ton R hg
  have hocc : occ d (.S ⋆ p ⋆ q ⋆ c) = occ d (p ⋆ c ⋆ (q ⋆ c)) := by
    simp only [occ]; cases occ d p <;> cases occ d q <;> cases occ d c <;> rfl
  exact tidyC_ton_transfer R hocc (by intro e; cases e) (by intro e; cases e)
    (fun _ => tidyC_window hS hn) hg

/-- **Along the run `TidyC` holds, or a `LeakC` window came first.** -/
theorem tidyC_trun {d : Nat} {F : List Tm} {t0 : Tm} (h0 : TidyC d F t0) :
    ∀ {L : Nat} {t : Tm}, trun L t0 = some t → TidyC d F t ∨ ∃ s, s < L ∧ LeakAtC d F t0 s
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact Or.inl h0
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases tidyC_trun h0 hL with gu | ⟨s, hsL, hb⟩
        · obtain ⟨a, b, c, R, ht⟩ := step_three hs h
          have eu : u = ton .S (a :: b :: c :: R) := by rw [eq_ton u, thd_S hs, ht]
          cases (inferInstance : Decidable (LeakC d F a b c)) with
          | isTrue hl => exact Or.inr ⟨L, Nat.lt_succ_self L, a, b, c, R, by rw [hL, eu], hl⟩
          | isFalse hl => exact Or.inl (tidyC_step hs ht h gu hl)
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsL, hb⟩

/-! ## 2. Arrivals, `Law2`, `LawAt` with closed items as program -/

/-- In a `TidyC` spine `f a₀ a₁ …` with `f` a carrier of `x d`, every `aₖ` is signed or admissible. -/
theorem tidyC_after {d : Nat} {F : List Tm} : ∀ (args : List Tm) {f : Tm}, occ d f = true → f ≠ .x d →
    TidyC d F (ton f args) → ∀ (k : Nat) (B : Tm), args[k]? = some B → occ d B = true ∨ Adm F B
  | [], _, _, _, _, k, B, hB => by simp at hB
  | a :: R, f, hf, hne, h, k, B, hB => by
    have h' : TidyC d F (ton (f ⋆ a) R) := h
    cases k with
    | zero =>
      have e : a = B := by simpa using hB
      subst e
      exact (tidyC_of_ton R h').1 hf hne
    | succ k =>
      exact tidyC_after R (occ_app.2 (Or.inl hf)) (by intro e; cases e) h' k B (by simpa using hB)

theorem tidyC_arrival_at {d : Nat} {F : List Tm} {t : Tm} (h : TidyC d F t) (hh : thd t = .x d)
    {m : Nat} {B : Tm} (hB : (targs t)[m + 1]? = some B) : occ d B = true ∨ Adm F B := by
  have e : t = ton (.x d) (targs t) := by rw [← hh]; exact eq_ton t
  cases hA : targs t with
  | nil => rw [hA] at hB; cases hB
  | cons A1' rest =>
    rw [hA] at hB e
    rw [e] at h
    exact tidyC_after rest (f := .x d ⋆ A1') (by simp [occ]) (by intro e; cases e) h m B (by simpa using hB)

/-- **The leak law with closed items as program**: at every arrival of the run from `S y (x d) A1 A2 R…`
(`y`, `A1`, `A2`, `R` free of `x d`), argument `m + 1` is signed, an item of `A2 :: R`, or CLOSED, or a `LeakC`
window came strictly earlier. -/
theorem arrivalC_or_leak {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    {L : Nat} {t : Tm} (h : trun L (startT d y A1 A2 R) = some t) (hh : thd t = .x d)
    {m : Nat} {B : Tm} (hB : (targs t)[m + 1]? = some B) :
    (occ d B = true ∨ Adm (A2 :: R) B) ∨ ∃ s, s < L ∧ LeakAtC d (A2 :: R) (startT d y A1 A2 R) s := by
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
    rcases tidyC_trun (tidyC_of_tidy (tidy_one hy h1 h2 hR)) h with g | ⟨s, hs, p, q, c, R'', hst, hl⟩
    · exact Or.inl (tidyC_arrival_at g hh hB)
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, p, q, c, R'', by rw [trun_succ_start]; exact hst, hl⟩

/-- **`LawAt` unless a `LeakC`.**  Hypothesis on `v` only for SLOT-CARRYING items (closed items are free of
every variable): each item of `A2 :: R` with a variable is the `m`-th one or free of `x v`. -/
theorem lawAtC_of_noLeakC {d v m : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    (hv : ∀ r ∈ A2 :: R, hasVar r = true → r = (A2 :: R).getD m .S ∨ occ v r = false)
    (hn : ∀ s, ¬ LeakAtC d (A2 :: R) (startT d y A1 A2 R) s) : LawAt d v m y A1 A2 R := by
  intro L t B ht hh hB
  rcases arrivalC_or_leak hy h1 h2 hR ht hh hB with (hd | hm | hc) | ⟨s, _, hl⟩
  · exact Or.inr (Or.inr hd)
  · cases hvB : hasVar B with
    | true =>
      rcases hv B hm hvB with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    | false => exact Or.inr (Or.inl (occ_of_closed v hvB))
  · exact Or.inr (Or.inl (occ_of_closed v hc))
  · exact (hn s hl).elim

/-- **`Law2` unless a `LeakC`** (slot-carrying items of `R` free of `x v`; closed items of `R` arbitrary). -/
theorem law2C_of_noLeakC {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    (hRv : ∀ r ∈ R, hasVar r = true → occ v r = false)
    (hn : ∀ s, ¬ LeakAtC d (A2 :: R) (startT d y A1 A2 R) s) : Law2 d v y A1 A2 R := by
  intro L A1' B2 R' h
  have hl := lawAtC_of_noLeakC (v := v) (m := 0) hy h1 h2 hR ?_ hn L _ B2 h
    (by rw [thd_ton]; rfl) (by simp [targs_ton, targs])
  · exact hl
  · intro r hr hvr
    rcases List.mem_cons.1 hr with e | e
    · exact Or.inl e
    · exact Or.inr (hRv r e hvr)

/-- **(b) with closed items as program** (`RestTidy.headSy_i_noLeak` with `LeakAtC` for `LeakAt`): class W,
`PhaseOk`, slot `j` of non-degenerate context in rest item `m`; if the run from the block start passes no
`LeakC` window (free set the read items, closed read items admitted), `wr j = rd j`. -/
theorem headSy_i_noLeakC (c : KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, RoundCert.fill (c.cx (c.ph i).drv) u = .S ⋆ y ⋆ u)
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : OrbitImage.NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hyd : occ (c.ph i).drv y = false) (h1d : occ (c.ph i).drv a1 = false)
    (hitd : ∀ u ∈ a2 :: rest, occ (c.ph i).drv u = false)
    (hoth : ∀ u ∈ a2 :: rest, u = (a2 :: rest).getD m .S ∨ occ j u = false)
    (hnl : ∀ s, ¬ LeakAtC (c.ph i).drv (subst (sr c (c.ph i)) a2 :: rest.map (subst (sr c (c.ph i))))
      (startT (c.ph i).drv y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
        (rest.map (subst (sr c (c.ph i))))) s) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  have hd : (c.ph i).drv < c.k := hP.1
  have hlaw : LawAt (c.ph i).drv j m y (subst (sr c (c.ph i)) a1) (subst (sr c (c.ph i)) a2)
      (rest.map (subst (sr c (c.ph i)))) := by
    refine lawAtC_of_noLeakC hyd (UntouchedSuffix.sr_free c _ hd h1d)
      (UntouchedSuffix.sr_free c _ hd (hitd a2 (List.mem_cons_self ..))) ?_ ?_ hnl
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      exact UntouchedSuffix.sr_free c _ hd (hitd u (List.mem_cons_of_mem _ hu))
    · intro r hr _
      have hr' : r ∈ (a2 :: rest).map (subst (sr c (c.ph i))) := hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr'
      rcases hoth u hu with e | e
      · left
        rw [e]
        exact (BlockShape.getD_map _ _ _ hm .S .S).symm
      · exact Or.inr (UntouchedSuffix.sr_free c _ hj e)
  exact NonDriverHead.headSy_i_wr_eq_rd c i hP htop hcx hm hj hn ho (hitd _ (RestTidy.mem_getD hm)) hzm hlaw

/-! ## 3. The abstraction lift, abstracting ONLY the slot-carrying items -/

open LeakLift (sig bnd bnd_facts sig_lt subst_fix prefix_S ton_S_inj subst_S_headed getD_lt getD_ge sz sz_lt
  occ_back cleanAt thdS_subst_clean)

/-- Item `i` (counted from `i`) becomes the fresh `x (b + i)` if it carries a variable; a closed item is KEPT. -/
def absL (b : Nat) : Nat → List Tm → List Tm
  | _, [] => []
  | i, t :: l => (if hasVar t = true then .x (b + i) else t) :: absL b (i + 1) l

/-- The abstracted start: `S y (x d) A1` applied to the partially abstracted items. -/
def absTC (d : Nat) (y A1 : Tm) (b : Nat) (I : List Tm) : Tm := ton (.S ⋆ y ⋆ .x d ⋆ A1) (absL b 0 I)

theorem subst_closed (σ : Nat → Tm) : ∀ {t : Tm}, hasVar t = false → subst σ t = t
  | .x _, h => by simp [hasVar] at h
  | .app f a, h => by
    simp only [hasVar, Bool.or_eq_false_iff] at h
    show Tm.app (subst σ f) (subst σ a) = _
    rw [subst_closed σ h.1, subst_closed σ h.2]
  | .S, _ | .K, _ | .I, _ => rfl

/-- A term whose variables all map to variable-carrying terms, with a closed image, is closed. -/
theorem hasVar_back {σ : Nat → Tm} : ∀ {t : Tm}, (∀ w, occ w t = true → hasVar (σ w) = true) →
    hasVar (subst σ t) = false → hasVar t = false
  | .x v, hw, h => by
    have h' : hasVar (σ v) = false := h
    rw [hw v (by simp [occ])] at h'; cases h'
  | .app f a, hw, h => by
    have h' : (hasVar (subst σ f) || hasVar (subst σ a)) = false := h
    rw [Bool.or_eq_false_iff] at h'
    show (hasVar f || hasVar a) = false
    rw [hasVar_back (fun w hw' => hw w (occ_app.2 (Or.inl hw'))) h'.1,
      hasVar_back (fun w hw' => hw w (occ_app.2 (Or.inr hw'))) h'.2]; rfl
  | .S, _, _ | .K, _, _ | .I, _, _ => rfl

theorem hasVar_fwd {σ : Nat → Tm} {t : Tm} (h : hasVar (subst σ t) = true) : hasVar t = true := by
  cases e : hasVar t with
  | true => rfl
  | false => rw [subst_closed σ e, e] at h; cases h

theorem map_absL {b : Nat} {F : List Tm} : ∀ (l : List Tm) (i : Nat),
    (∀ k (hk : k < l.length), sig b F (b + i + k) = l[k]) → (absL b i l).map (subst (sig b F)) = l
  | [], _, _ => rfl
  | t :: l, i, h => by
    simp only [absL, List.map_cons]
    congr 1
    · cases ht : hasVar t with
      | true =>
        simp only [if_true]
        have := h 0 (by simp)
        show sig b F (b + i) = t
        simpa using this
      | false =>
        simp only [Bool.false_eq_true, if_false]
        exact subst_closed _ ht
    · refine map_absL l (i + 1) fun k hk => ?_
      have := h (k + 1) (by simp; omega)
      rw [show b + (i + 1) + k = b + i + (k + 1) by omega]
      simpa using this

theorem occ_absL {b w : Nat} : ∀ (l : List Tm) (i : Nat) (a : Tm), a ∈ absL b i l → occ w a = true →
    ∃ k, k < l.length ∧ w = b + i + k ∧ hasVar (l.getD k .S) = true
  | [], _, _, h, _ => by cases h
  | t :: l, i, a, h, ho => by
    rcases List.mem_cons.1 h with rfl | h
    · cases ht : hasVar t with
      | true =>
        simp only [ht, if_true, occ, decide_eq_true_eq] at ho
        exact ⟨0, by simp, by omega, by simpa using ht⟩
      | false =>
        simp only [ht, Bool.false_eq_true, if_false] at ho
        rw [occ_of_closed w ht] at ho; cases ho
    · obtain ⟨k, hk, e, hv⟩ := occ_absL l (i + 1) a h ho
      exact ⟨k + 1, by simp; omega, by omega, by simpa using hv⟩

theorem mem_absL {b : Nat} : ∀ (l : List Tm) (i k : Nat) (hk : k < l.length), hasVar l[k] = true →
    Tm.x (b + i + k) ∈ absL b i l
  | [], _, _, hk, _ => by simp at hk
  | t :: l, i, 0, _, hv => by
    have ht : hasVar t = true := hv
    simp only [absL, ht, if_true, Nat.add_zero]; exact List.mem_cons_self ..
  | t :: l, i, k + 1, hk, hv => by
    have := mem_absL (b := b) l (i + 1) k (by simp at hk; omega) hv
    rw [show b + i + (k + 1) = b + (i + 1) + k by omega]
    simp only [absL]
    exact List.mem_cons_of_mem _ this

theorem sig_at {b : Nat} {I : List Tm} {k : Nat} (hk : k < I.length) : sig b I (b + 0 + k) = I[k] := by
  simp only [sig, if_pos (by omega : b ≤ b + 0 + k), show b + 0 + k - b = k by omega]
  exact getD_lt hk

/-- The variables of the abstracted start: those of `y`, `A1`, `x d`, and the fresh variables of the
SLOT-CARRYING positions. -/
theorem occ_absTC {d b w : Nat} {y A1 : Tm} {I : List Tm} (h : occ w (absTC d y A1 b I) = true) :
    occ w y = true ∨ occ w A1 = true ∨ w = d ∨
      ∃ k, k < I.length ∧ w = b + 0 + k ∧ hasVar (I.getD k .S) = true := by
  unfold absTC at h
  rcases OrbitImage.OrbitCouple.occ_ton_inv w _ _ h with h | ⟨a, ha, h⟩
  · simp only [occ, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (occ_absL I 0 a ha h)))

theorem subst_absTC {d b : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b) :
    subst (sig b (A2 :: R)) (absTC d y A1 b (A2 :: R)) = startT d y A1 A2 R := by
  unfold absTC startT
  rw [subst_ton, map_absL _ 0 (fun k hk => sig_at hk)]
  show ton (Tm.app (Tm.app (Tm.app .S (subst _ y)) (sig b _ d)) (subst _ A1)) _ = _
  rw [subst_fix hy, subst_fix h1, sig_lt hd]

/-- **Run lifting**: wherever the abstracted run is defined, the actual run is its image. -/
theorem run_liftC {d b s : Nat} {y A1 A2 u : Tm} {R : List Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b) (h : trun s (absTC d y A1 b (A2 :: R)) = some u) :
    trun s (startT d y A1 A2 R) = some (subst (sig b (A2 :: R)) u) := by
  rw [← subst_absTC hy h1 hd]; exact trun_subst _ h

/-- Every variable of the abstracted run maps to a variable-carrying term. -/
theorem sig_hasVar {d b w : Nat} {y A1 : Tm} {I : List Tm} (hy : ∀ w, occ w y = true → w < b)
    (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b)
    (h : occ w y = true ∨ occ w A1 = true ∨ w = d ∨
      ∃ k, k < I.length ∧ w = b + 0 + k ∧ hasVar (I.getD k .S) = true) : hasVar (sig b I w) = true := by
  rcases h with h | h | h | ⟨k, hk, rfl, hv⟩
  · rw [sig_lt (hy w h)]; rfl
  · rw [sig_lt (h1 w h)]; rfl
  · subst h; rw [sig_lt hd]; rfl
  · rw [sig_at hk]; rwa [getD_lt hk] at hv

/-- Private markers for the SLOT-CARRYING items only: closed items need none. -/
def MarkedC (d : Nat) (y A1 : Tm) (I : List Tm) : Prop :=
  ∀ f ∈ I, hasVar f = true →
    ∃ w, occ w f = true ∧ w ≠ d ∧ occ w y = false ∧ occ w A1 = false ∧ ∀ g ∈ I, occ w g = true → g = f

/-- **No literal coincidence** (`LeakLift.coincide` for slot-carrying images). -/
theorem coincideC {d b : Nat} {y A1 : Tm} {F : List Tm} (hM : MarkedC d y A1 F)
    (hF : ∀ f ∈ F, ∀ w, occ w f = true → w < b) {q : Tm}
    (hq : ∀ w, occ w q = true → occ w y = true ∨ occ w A1 = true ∨ w = d ∨ (b ≤ w ∧ w < b + F.length))
    (hmem : subst (sig b F) q ∈ F) (hvq : hasVar (subst (sig b F) q) = true) :
    ∃ v, q = .x v ∧ b ≤ v ∧ v < b + F.length := by
  obtain ⟨w, hw, hwd, hwy, hw1, huniq⟩ := hM _ hmem hvq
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

/-- An admissible image is the image of an admissible abstracted item. -/
theorem adm_back {d b : Nat} {y A1 : Tm} {I : List Tm} (hM : MarkedC d y A1 I)
    (hy : ∀ w, occ w y = true → w < b) (h1 : ∀ w, occ w A1 = true → w < b) (hd : d < b)
    (hF : ∀ f ∈ I, ∀ w, occ w f = true → w < b) {q : Tm}
    (hq : ∀ w, occ w q = true → occ w y = true ∨ occ w A1 = true ∨ w = d ∨
      ∃ k, k < I.length ∧ w = b + 0 + k ∧ hasVar (I.getD k .S) = true)
    (h : Adm I (subst (sig b I) q)) : Adm (absL b 0 I) q := by
  cases hσ : hasVar (subst (sig b I) q) with
  | false => exact Or.inr (hasVar_back (fun w hw => sig_hasVar hy h1 hd (hq w hw)) hσ)
  | true =>
    rcases h with hm | hc
    · have hq' : ∀ w, occ w q = true →
          occ w y = true ∨ occ w A1 = true ∨ w = d ∨ (b ≤ w ∧ w < b + I.length) := by
        intro w hw
        rcases hq w hw with h | h | h | ⟨k, hk, e, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      obtain ⟨v, rfl, hv1, hv2⟩ := coincideC hM hF hq' hm hσ
      have hk : v - b < I.length := by omega
      have hσ' : hasVar (sig b I (b + 0 + (v - b))) = true := by
        rw [show b + 0 + (v - b) = v by omega]; exact hσ
      rw [sig_at hk] at hσ'
      have := mem_absL (b := b) I 0 (v - b) hk hσ'
      rw [show b + 0 + (v - b) = v by omega] at this
      exact Or.inl this
    · rw [hσ] at hc; cases hc

/-- **Leak lifting with closed items as program.**  If the abstracted run is defined up to `L` and every
SLOT-CARRYING item has a private marker (items free of `x d`), a `LeakC` window of the actual run at a time
`s < L` is the image of a `LeakC` window of the abstracted run at time `s`. -/
theorem leak_liftC {d b L s : Nat} {y A1 A2 v : Tm} {R : List Tm} (hb : bnd d y A1 (A2 :: R) ≤ b)
    (hM : MarkedC d y A1 (A2 :: R)) (hFd : ∀ f ∈ A2 :: R, occ d f = false)
    (hL : trun L (absTC d y A1 b (A2 :: R)) = some v) (hs : s < L)
    (hk : LeakAtC d (A2 :: R) (startT d y A1 A2 R) s) :
    LeakAtC d (absL b 0 (A2 :: R)) (absTC d y A1 b (A2 :: R)) s := by
  obtain ⟨hy, h1, hd, hF⟩ := bnd_facts hb
  obtain ⟨u, hu, hsu⟩ := prefix_S hs hL
  obtain ⟨p, q, c, R', hst, hp, hq, hc, hvqc⟩ := hk
  rw [run_liftC hy h1 hd hu, subst_S_headed _ hsu] at hst
  have e := ton_S_inj (Option.some.inj hst)
  have hvar : ∀ z ∈ targs u, ∀ w, occ w z = true → occ w y = true ∨ occ w A1 = true ∨ w = d ∨
      ∃ k, k < (A2 :: R).length ∧ w = b + 0 + k ∧ hasVar ((A2 :: R).getD k .S) = true := fun z hz w hw =>
    occ_absTC (occ_trun w hu (Arrival.occ_of_mem_targs w u z hz hw))
  rcases ht : targs u with _ | ⟨p', _ | ⟨q', _ | ⟨c', R''⟩⟩⟩ <;> rw [ht] at e hvar <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  refine ⟨p', q', c', R'', by rw [hu, eq_ton u, thd_S hsu, ht], occ_back hFd hd hp,
    adm_back hM hy h1 hd hF (hvar _ (by simp)) hq, adm_back hM hy h1 hd hF (hvar _ (by simp)) hc, ?_⟩
  rcases hvqc with h | h
  · exact Or.inl (hasVar_fwd h)
  · exact Or.inr (hasVar_fwd h)

/-! ### The decidable condition -/

/-- A `LeakC` window at the term `t` (as a `Bool`). -/
def leakB (d : Nat) (F : List Tm) (t : Tm) : Bool :=
  thdS t && match targs t with
    | p :: q :: c :: _ => decide (LeakC d F p q c)
    | _ => false

theorem leakB_of_leakAt {d s : Nat} {F : List Tm} {t0 : Tm} (hk : LeakAtC d F t0 s) :
    ∃ t, trun s t0 = some t ∧ leakB d F t = true := by
  obtain ⟨p, q, c, R, h, hl⟩ := hk
  refine ⟨_, h, ?_⟩
  simp only [leakB, thdS_ton, targs_ton, targs, List.nil_append, decide_eq_true hl]; rfl

/-- No `LeakC` window at any time `< L` (as a `Bool`). -/
def noLeakUpTo (d : Nat) (F : List Tm) (t0 : Tm) (L : Nat) : Bool :=
  (List.range L).all fun s => match trun s t0 with
    | some t => !leakB d F t
    | none => true

theorem noLeak_of_upTo {d L s : Nat} {F : List Tm} {t0 : Tm} (h : noLeakUpTo d F t0 L = true) (hs : s < L) :
    ¬ LeakAtC d F t0 s := by
  intro hk
  obtain ⟨t, ht, hb⟩ := leakB_of_leakAt hk
  have := List.all_eq_true.1 h s (List.mem_range.2 hs)
  simp only [ht, hb, Bool.not_true] at this
  cases this

/-- **The no-unfold condition, closed items kept**: the partially abstracted run (fresh base
`b = bnd d y A1 I`; only slot-carrying items abstracted) ENDS CLEANLY at `L` (head neither `S` nor fresh) and
passes no `LeakC` window before `L` (checked, not proved: `LeakDescent.no_leak` does not cover a mix of fresh
variables and closed items). -/
def noUnfoldC (d : Nat) (y A1 : Tm) (I : List Tm) (L : Nat) : Bool :=
  match trun L (absTC d y A1 (bnd d y A1 I) I) with
  | some u => cleanAt (bnd d y A1 I) u &&
      noLeakUpTo d (absL (bnd d y A1 I) 0 I) (absTC d y A1 (bnd d y A1 I) I) L
  | none => false

/-- **No `LeakC` ever when no slot-carrying item is unfolded** (`MarkedC`, items free of `x d`). -/
theorem noLeakC_of_noUnfoldC {d L : Nat} {y A1 A2 : Tm} {R : List Tm} (hM : MarkedC d y A1 (A2 :: R))
    (hFd : ∀ f ∈ A2 :: R, occ d f = false) (hU : noUnfoldC d y A1 (A2 :: R) L = true) :
    ∀ s, ¬ LeakAtC d (A2 :: R) (startT d y A1 A2 R) s := by
  have hb : bnd d y A1 (A2 :: R) ≤ bnd d y A1 (A2 :: R) := Nat.le_refl _
  obtain ⟨hy, h1, hd, _⟩ := bnd_facts hb
  unfold noUnfoldC at hU
  cases hL : trun L (absTC d y A1 (bnd d y A1 (A2 :: R)) (A2 :: R)) with
  | none => rw [hL] at hU; cases hU
  | some u =>
    rw [hL, Bool.and_eq_true] at hU
    intro s hk
    rcases Nat.lt_or_ge s L with hs | hs
    · exact noLeak_of_upTo hU.2 hs (leak_liftC hb hM hFd hL hs hk)
    · have hact := run_liftC (A2 := A2) (R := R) hy h1 hd hL
      have hns : thdS (subst (sig (bnd d y A1 (A2 :: R)) (A2 :: R)) u) = false := thdS_subst_clean hU.1
      obtain ⟨p, q, c, R', hst, _⟩ := hk
      obtain ⟨k, rfl⟩ : ∃ k, s = L + k := ⟨s - L, by omega⟩
      rw [trun_add k L, hact, Option.bind_some] at hst
      cases k with
      | zero =>
        simp only [trun, Option.some.injEq] at hst
        rw [hst, thdS_ton] at hns; cases hns
      | succ k => simp [trun, hns] at hst

/-- **Rest slots conserve with closed items as program** (class W, `PhaseOk`): the hypotheses of
`headSy_i_noLeakC`, its no-leak hypothesis replaced by markers on the SLOT-CARRYING read forms and the
decidable `noUnfoldC` (closed read items stay concrete and MAY be unfolded). -/
theorem headSy_i_noUnfoldC (c : KCert) (i : Nat) (hP : c.PhaseOk i) {y a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, RoundCert.fill (c.cx (c.ph i).drv) u = .S ⋆ y ⋆ u)
    {m : Nat} (hm : m < (a2 :: rest).length)
    {j : Nat} (hj : j < c.k) (hn : OrbitImage.NonDeg (c.cx j)) (ho : occ j ((a2 :: rest).getD m .S) = true)
    (hzm : occ c.k ((a2 :: rest).getD m .S) = false)
    (hyd : occ (c.ph i).drv y = false) (h1d : occ (c.ph i).drv a1 = false)
    (hitd : ∀ u ∈ a2 :: rest, occ (c.ph i).drv u = false)
    (hoth : ∀ u ∈ a2 :: rest, u = (a2 :: rest).getD m .S ∨ occ j u = false)
    (hM : MarkedC (c.ph i).drv y (subst (sr c (c.ph i)) a1) ((a2 :: rest).map (subst (sr c (c.ph i)))))
    {L : Nat}
    (hU : noUnfoldC (c.ph i).drv y (subst (sr c (c.ph i)) a1) ((a2 :: rest).map (subst (sr c (c.ph i)))) L = true) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  have hd : (c.ph i).drv < c.k := hP.1
  refine headSy_i_noLeakC c i hP htop hcx hm hj hn ho hzm hyd h1d hitd hoth ?_
  refine noLeakC_of_noUnfoldC hM ?_ hU
  intro f hf
  have hf' : f ∈ (a2 :: rest).map (subst (sr c (c.ph i))) := hf
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf'
  exact UntouchedSuffix.sr_free c _ hd (hitd u hu)

/-! ## 4. All items closed: the laws hold outright -/

/-- With every item closed there is no `LeakC` window: `q`, `c` admissible means both closed. -/
theorem no_leakC_closed {d : Nat} {I : List Tm} (hcl : ∀ r ∈ I, hasVar r = false) {p q c : Tm} :
    ¬ LeakC d I p q c := by
  rintro ⟨_, hq, hc, hv⟩
  have hq' : hasVar q = false := hq.elim (hcl q) id
  have hc' : hasVar c = false := hc.elim (hcl c) id
  rcases hv with h | h
  · rw [hq'] at h; cases h
  · rw [hc'] at h; cases h

/-- **Closed items only: `Law2` and `LawAt` for every `v` and `m`** (in effect: every arrival argument is signed or closed, so carries no `x v`), for every `y`, `A1` (free of `x d`), with
no run condition. -/
theorem laws_of_closed {d : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false)
    (h1 : occ d A1 = false) (hcl : ∀ r ∈ A2 :: R, hasVar r = false) :
    (∀ v, Law2 d v y A1 A2 R) ∧ ∀ v m, LawAt d v m y A1 A2 R := by
  have h2 : occ d A2 = false := occ_of_closed d (hcl A2 (List.mem_cons_self ..))
  have hR : ∀ r ∈ R, occ d r = false := fun r hr => occ_of_closed d (hcl r (List.mem_cons_of_mem _ hr))
  have hn : ∀ s, ¬ LeakAtC d (A2 :: R) (startT d y A1 A2 R) s :=
    fun _ ⟨_, _, _, _, _, hl⟩ => no_leakC_closed hcl hl
  refine ⟨fun v => law2C_of_noLeakC hy h1 h2 hR ?_ hn, fun v m => lawAtC_of_noLeakC hy h1 h2 hR ?_ hn⟩
  · intro r hr hv; rw [hcl r (List.mem_cons_of_mem _ hr)] at hv; cases hv
  · intro r hr hv; rw [hcl r hr] at hv; cases hv

/-! ## 5. Instances (hand-built or census; `decide`, no search) -/

section census
open MultiCounter
open OrbitImage.OrbitCouple (c3 check3 c39_checked)

/-- CENSUS, slot 1 (= `A1`, the only pumped non-driver slot) is ALREADY covered by `Arrival.prefix_conserves`:
`c39` and `c3` as `Arrival.c15_prefix_conserves` (class W, arity 2, `S S [·]` `Good` after two generic steps;
slot 1 in the frozen prefix). -/
theorem c39_prefix_conserves : (Ex39.c39.ph 0).wrAt 1 = (Ex39.c39.ph 0).rdAt 1 := by
  obtain ⟨v, -, hv⟩ := c39_checked
  exact Arrival.prefix_conserves_of_goodAt Ex39.c39 (Ex39.c39.ph 0) (items := [.x 1, cl Ex39.T0]) rfl
    (by decide) rfl rfl (by decide) (m := 2) (s := 2) (by decide) Arrival.c15_goodAt
    (Ex39.c39.phaseOk_all hv 0).2.1 1 (by decide) (by decide) ⟨0, by decide, rfl⟩

theorem c3_prefix_conserves : (c3.ph 0).wrAt 1 = (c3.ph 0).rdAt 1 :=
  Arrival.prefix_conserves_of_goodAt c3 (c3.ph 0) (items := [.x 1, .S, .x 2]) rfl (by decide) rfl rfl
    (by decide) (m := 2) (s := 2) (by decide) (by decide)
    (c3.phaseOk_all check3 0).2.1 1 (by decide) (by decide) ⟨0, by decide, rfl⟩

/-- CENSUS, `c15` and `c39`: the free items `W`, `T0` are closed, so `Law2` and `LawAt` hold for EVERY `v` and
`m` on their runs (read data: `y = S`, `A1 = S S (x 1)`), with no run condition.  No slot sits in a rest item,
so no conservation fact follows beyond slot 1 (above). -/
theorem census_laws :
    ((∀ v, Law2 0 v .S (.S ⋆ .S ⋆ .x 1) (cl Ex15.W) []) ∧ ∀ v m, LawAt 0 v m .S (.S ⋆ .S ⋆ .x 1) (cl Ex15.W) []) ∧
    ((∀ v, Law2 0 v .S (.S ⋆ .S ⋆ .x 1) (cl Ex39.T0) []) ∧ ∀ v m, LawAt 0 v m .S (.S ⋆ .S ⋆ .x 1) (cl Ex39.T0) []) :=
  ⟨laws_of_closed rfl rfl (by decide), laws_of_closed rfl rfl (by decide)⟩

theorem c3_reads : subst (sr c3 (c3.ph 0)) (.x 1) = .S ⋆ .S ⋆ .x 1 ∧
    [Tm.S, .x 2].map (subst (sr c3 (c3.ph 0))) = [.S, .x 2] := by decide +kernel

theorem c3_markedC : MarkedC 0 .S (subst (sr c3 (c3.ph 0)) (.x 1)) ([Tm.S, .x 2].map (subst (sr c3 (c3.ph 0)))) := by
  rw [c3_reads.1, c3_reads.2]
  intro f hf hv
  rcases List.mem_cons.1 hf with rfl | hf
  · cases hv
  · rw [List.mem_singleton] at hf; subst hf
    exact ⟨2, rfl, by decide, rfl, rfl, fun g hg hog => by
      rcases List.mem_cons.1 hg with rfl | hg
      · cases hog
      · exact List.mem_singleton.1 hg⟩

/-- CENSUS, `c3`: the closed item `S` IS unfolded (`LeakLift.census_unfolds`), kept concrete here; the
slot-carrying `x 2` (`rd 2 = 0`) is not; the run ends cleanly at time 5 with no `LeakC` window. -/
theorem c3_noUnfoldC : noUnfoldC 0 .S (subst (sr c3 (c3.ph 0)) (.x 1))
    ([Tm.S, .x 2].map (subst (sr c3 (c3.ph 0)))) 5 = true := by decide +kernel

/-- **`c3`'s rest slot 2 conserves through `headSy_i_noUnfoldC`** (`rd 2 = wr 2 = 0` is also readable off the
data: the instance checks that the hypotheses discharge on a census certificate, not a new fact). -/
theorem c3_slot2_conserves : (c3.ph 0).wrAt 2 = (c3.ph 0).rdAt 2 :=
  headSy_i_noUnfoldC c3 0 (c3.phaseOk_all check3 0) (y := .S) (a1 := .x 1) (a2 := .S) (rest := [.x 2]) rfl
    (fun _ => rfl) (m := 1) (by decide) (j := 2) (by decide) ⟨rfl, _, _, rfl⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inr rfl
      · exact Or.inl (by rw [List.mem_singleton] at hu; rw [hu]; rfl))
    c3_markedC c3_noUnfoldC

/-- **The census phases conserve every non-driver slot by laws**: slot 1 by `Arrival`'s prefix law (all three),
`c3`'s slot 2 by `headSy_i_noUnfoldC`. -/
theorem census_conserve : Conserve.ConserveAt Ex15.c15 0 ∧ Conserve.ConserveAt Ex39.c39 0 ∧
    Conserve.ConserveAt c3 0 := by
  refine ⟨fun j hj hjd => ?_, fun j hj hjd => ?_, fun j hj hjd => ?_⟩
  · have : j = 1 := by have : j < 2 := hj; have : j ≠ 0 := hjd; omega
    subst this; exact Arrival.c15_prefix_conserves
  · have : j = 1 := by have : j < 2 := hj; have : j ≠ 0 := hjd; omega
    subst this; exact c39_prefix_conserves
  · have : j = 1 ∨ j = 2 := by have : j < 3 := hj; have : j ≠ 0 := hjd; omega
    rcases this with rfl | rfl
    · exact c3_prefix_conserves
    · exact c3_slot2_conserves

end census

/-! ### Hand-built: a closed rest item that IS unfolded, a pumped slot-carrying rest item that is not -/

/-- The closed item `S (S S)`. -/
def K0 : Tm := .S ⋆ (.S ⋆ .S)

/-- Driver `y = S`, `A1 = S S (x 1)`, items `K0` (closed; reaches the head at time 4) and `S S (x 3)`
(pumped slot 3, never at the head): the partially abstracted run ends cleanly at time 7 with no `LeakC`. -/
theorem hb_noUnfoldC : noUnfoldC 0 .S (LeakLift.ss 1) [K0, LeakLift.ss 3] 7 = true := by decide +kernel

/-- `LeakLift` does not cover this run: the fully abstracted run unfolds the first item (no `noUnfold` at any
time), and the closed item has no private marker. -/
theorem hb_not_leakLift : (∀ L, LeakLift.noUnfold 0 .S (LeakLift.ss 1) [K0, LeakLift.ss 3] L = false) ∧
    ¬ LeakLift.Marked 0 .S (LeakLift.ss 1) [K0, LeakLift.ss 3] := by
  refine ⟨LeakLift.noUnfold_never (N := 5) (by decide +kernel) (by decide +kernel), ?_⟩
  intro h
  obtain ⟨w, hw, -⟩ := h K0 (List.mem_cons_self ..)
  rw [occ_of_closed w (by decide : hasVar K0 = false)] at hw; cases hw

theorem hb_markedC : MarkedC 0 .S (LeakLift.ss 1) [K0, LeakLift.ss 3] := by
  intro f hf hv
  rcases List.mem_cons.1 hf with rfl | hf
  · cases hv
  · rw [List.mem_singleton] at hf; subst hf
    exact ⟨3, by decide, by decide, by decide, by decide, fun g hg hog => by
      rcases List.mem_cons.1 hg with rfl | hg
      · cases hog
      · exact List.mem_singleton.1 hg⟩

theorem hb_noLeakC : ∀ s, ¬ LeakAtC 0 [K0, LeakLift.ss 3] (startT 0 .S (LeakLift.ss 1) K0 [LeakLift.ss 3]) s :=
  noLeakC_of_noUnfoldC hb_markedC (by decide) hb_noUnfoldC

/-- **The laws on the hand-built run**: `LawAt` at the pumped rest position `m = 1` for every `v`, and `Law2`
for every `v ≠ 3`. -/
theorem hb_laws : (∀ v, LawAt 0 v 1 .S (LeakLift.ss 1) K0 [LeakLift.ss 3]) ∧
    (∀ v, v ≠ 3 → Law2 0 v .S (LeakLift.ss 1) K0 [LeakLift.ss 3]) := by
  refine ⟨fun v => lawAtC_of_noLeakC rfl rfl rfl (by decide) ?_ hb_noLeakC,
    fun v hv3 => law2C_of_noLeakC rfl rfl rfl (by decide) ?_ hb_noLeakC⟩
  · intro r hr hvr
    rcases List.mem_cons.1 hr with rfl | hr
    · cases hvr
    · exact Or.inl (by rw [List.mem_singleton] at hr; rw [hr]; rfl)
  · intro r hr _
    rw [List.mem_singleton] at hr; subst hr
    simp [LeakLift.ss, occ, Ne.symm hv3]

end ClosedFree
