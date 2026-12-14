import Ski.NoDec
open StallLaw FirstArrival TwinLaw PassengerTouch

/-!
# NoDec2: trailing arguments, and a passenger-variable head before `Z`

Atom model of `NoDec` (`Z = x 0`, `c = x 1`, `N = x 2` atoms, `e = S (S (S S c) N)`), `S`-only head run
(`StallLaw.trun`; `K`, `I` inert), up to the first term whose head is not `S`.

* **`no_dec_trail`** (task 1): for closed `t` and trailing items `r₁ … r_k` that contain no `Z` and are not
  `N`-headed (`Adm`), whenever the head run of `t Z e r₁ … r_k` brings `Z` to the head, `Z`'s first argument is
  not `N`-headed. Instances: closed `rᵢ` (`no_dec_closed_trail`) and fresh atoms `x i`, `i ≥ 3`
  (`no_dec_atom_trail`, the generic run-time `r`). Proof: `NoDec`'s invariant `Full` and Z-wrap reduction are
  stated for arbitrary terms; only the start lemmas change (`start_J_r`, `ord_init_r`, `start_full_r`).
* **`nhead_witness`** (task 2(b)): the closed `tW = S (S (S S S) (S S))` (7 leaves) brings `N` to the head of
  `tW Z e` at step 15, with first argument `A0 = S e (S S e)`; every earlier term is `S`-headed
  (`trun_mid`), so `Z` never reaches the head first (`nhead_before_Z`). So the routes `NoDec` does not follow
  (G1) are reachable, already without a trailing argument.
* **`marker_l0`, `marker_l1`, `marker_l2`** (task 2(a), format `c = S`): with real codes `c = S` and real
  numbers `N = num (Sk l) P` (`P = x 3`, the base/marker), `tW Z e_{l+1}` brings the base `P` to the head at
  step `15 + 8 l` for `l = 0, 1, 2`, again before `Z`. This `tW` peels every letter and fires the marker: it is
  NOT a decrement (`Z` never reaches the head), and it fires for every `l` checked, so it is not a zero test.
* **`vpush_reach`**: with no trailing argument, every node of every reachable term whose function part contains a
  variable has an argument that contains one (`V`-push; preserved by every head step, `vpush_step`). So closed
  items always precede the others, and at every call of a copy of `e` its arguments carry variables.
  `vpush_trail_fails`: a closed trailing argument breaks it at the start.

SCOPE (exact). `no_dec_trail`: closed `t` (`S`, `K`, `I`; `K`, `I` inert), trailing items with no `Z` and not
`N`-headed, the `S`-only run up to the first non-`S` head; as in `NoDec`, routes in which `c`, `N`, a trailing
item (or `K`, `I`) reaches the head before `Z` are not followed. Trailing items that contain `Z` are NOT covered.
`nhead_witness`, `marker_l*`: exact runs of one named term (`decide`); `marker_l*` only for `l = 0, 1, 2`.
NOT CLAIMED: that no closed `t` reaches `Z (N A) …` in the real model with codes and numbers (routes through `c`-
or `N`-heads are open); anything about the T0 ∃(+,|) law, the "fires when empty" clause (a zero test), or
universality.
-/

namespace NoDec2

open NoDec

local infixl:100 " ⋆ " => Tm.app

/-! ## Task 1: trailing arguments -/

/-- An admissible trailing item: no `Z`, not `N`-headed. -/
def Adm (r : Tm) : Prop := occ isZ r = false ∧ thd r ≠ .x 2

theorem ord_noZ : ∀ {r : Tm}, occ isZ r = false → ordOK isP isZ r = true
  | .app f a, h => by
    have h1 := occ_app_l isZ h
    have h2 := occ_app_r isZ h
    simp only [ordOK, h2, ord_noZ h1, ord_noZ h2, Bool.false_and, Bool.not_false, Bool.true_or,
      Bool.and_self]
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, _ => rfl

theorem ord_ton_noZ : ∀ (rs : List Tm) {u : Tm}, ordOK isP isZ u = true → (∀ r ∈ rs, occ isZ r = false) →
    ordOK isP isZ (ton u rs) = true
  | [], _, h, _ => h
  | r :: rs, u, h, hr => by
    show ordOK isP isZ (ton (u ⋆ r) rs) = true
    apply ord_ton_noZ rs _ (fun x hx => hr x (List.mem_cons_of_mem r hx))
    have hz := hr r List.mem_cons_self
    simp only [ordOK, hz, h, ord_noZ hz, Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self]

theorem ord_init_r {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) :
    ordOK isP isZ (ton t (Z :: e :: rs)) = true :=
  ord_ton_noZ rs (u := ton t [Z, e]) (ord_init ht) (fun r h => (hr r h).1)

theorem start_J_r {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) :
    J (ton t (Z :: e :: rs)) := by
  left
  refine ⟨fun x hx hpx => ?_, fun x hx => ?_⟩
  · rw [targs_ton] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · rw [occ_vfree isP (vfree_items t ht x hx)] at hpx; cases hpx
    · cases hpx
    · rfl
    · exact gB_noZ (hr x hx).1
  · rw [targs_ton] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · intro h2; have := occ_x2 h2; rw [occ_vfree isP (vfree_items t ht x hx)] at this; cases this
    · intro h2; cases h2
    · intro h2; cases h2
    · exact (hr x hx).2

theorem start_full_r {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) :
    Full (ton t (Z :: e :: rs)) := by
  refine ⟨start_J_r ht hr, ord_init_r ht hr, ?_⟩
  have hT : targs (ton t (Z :: e :: rs)) = targs t ++ Z :: e :: rs := targs_ton _ _
  have hcl : ∀ x ∈ targs t, vfree x = true := vfree_items t ht
  have hrs : ∀ x ∈ rs, occ isP x = true ∨ occ isZ x = false := fun x hx => .inr (hr x hx).1
  generalize targs t = l at hT hcl
  match l, hT, hcl with
  | [], hT, _ => right; right; left; exact ⟨Z, e :: rs, by rw [hT]; rfl, show thd Z = .x 0 from rfl⟩
  | [t1], hT, hcl =>
    right; right; right; left
    exact ⟨t1, Z, e, rs, by rw [hT]; rfl, occ_vfree isZ (hcl t1 (by simp)),
      occ_vfree isP (hcl t1 (by simp)), rfl, rfl, rfl, hrs⟩
  | p :: q :: rest, hT, hcl =>
    right; right; right; right
    refine prot_fresh (l := p :: q :: rest) (r := rs) (by simp) (by rw [hT]) (show thd Z = .x 0 from rfl) rfl
      (fun x hx => occ_vfree isP (hcl x hx)) rfl ?_
    intro p' q' hpq _
    injection hpq with h1 hpq; injection hpq with h2 _; subst h1; subst h2
    exact rr_noZ (occ_vfree isZ (hcl q (by simp)))

/-- **NO DECREMENT WITH TRAILING ARGUMENTS.**  For closed `t` and trailing items with no `Z` that are not
`N`-headed, whenever the head run of `t Z e r₁ … r_k` brings `Z` to the head, `Z`'s first argument is not
`N`-headed. -/
theorem no_dec_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) {m : Nat} {v w : Tm}
    (h : trun m (ton t (Z :: e :: rs)) = some v) (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) :
    thd w ≠ .x 2 := by
  intro hN
  obtain ⟨k, u, -, hk, hs, a, b, c, R, hu, ha, hPa, hPb, hPc, hg⟩ :=
    main m (start_J_r ht hr) (ord_init_r ht hr) (by rw [thd_ton]; exact thd_vfree ht) h hz w hw hN
  obtain ⟨hJ, -, hSt⟩ := reach k (start_full_r ht hr) hk hs
  obtain ⟨hbz, hgb⟩ := wrap_wrapN hJ hs hu hPc hg
  exact noWrapN hSt hs hu ha hPa hPb hPc hbz hgb

theorem adm_closed {r : Tm} (h : vfree r = true) : Adm r :=
  ⟨occ_vfree isZ h, fun h2 => by have := occ_x2 h2; rw [occ_vfree isP h] at this; cases this⟩

theorem adm_atom : ∀ {i : Nat}, 3 ≤ i → Adm (.x i)
  | i + 1, _ => ⟨rfl, fun h => by
      injection h with h; injection h with h; subst h; contradiction⟩

/-- Closed trailing items. -/
theorem no_dec_closed_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, vfree r = true)
    {m : Nat} {v w : Tm} (h : trun m (ton t (Z :: e :: rs)) = some v) (hz : thd v = .x 0)
    (hw : (targs v)[0]? = some w) : thd w ≠ .x 2 :=
  no_dec_trail ht (fun r hm => adm_closed (hr r hm)) h hz hw

/-- Fresh atoms as trailing items (the generic run-time `r`). -/
theorem no_dec_atom_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, ∃ i, 3 ≤ i ∧ r = .x i)
    {m : Nat} {v w : Tm} (h : trun m (ton t (Z :: e :: rs)) = some v) (hz : thd v = .x 0)
    (hw : (targs v)[0]? = some w) : thd w ≠ .x 2 :=
  no_dec_trail ht (fun r hm => by obtain ⟨i, hi, rfl⟩ := hr r hm; exact adm_atom hi) h hz hw

/-! ## Task 2(b): an `N`-head before `Z` -/

/-- Along a head run, every term strictly before the end is `S`-headed. -/
theorem trun_mid : ∀ (k : Nat) {m : Nat} {t u v : Tm}, k < m → trun k t = some u → trun m t = some v →
    thdS u = true
  | 0, m, t, u, v, hk, hu, hv => by
    simp only [trun, Option.some.injEq] at hu; subst hu
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases hs : thdS t with
    | true => rfl
    | false => simp [trun, hs] at hv
  | k + 1, m, t, u, v, hk, hu, hv => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases hs : thdS t with
    | false => simp [trun, hs] at hu
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at hu
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at hu hv
        exact trun_mid k (by omega) hu hv

/-- The witness `tW = S (S (S S S) (S S))`. -/
def tW : Tm := .S ⋆ (.S ⋆ (.S ⋆ .S ⋆ .S) ⋆ (.S ⋆ .S))

/-- `N`'s first argument at the `N`-head: `A0 = S e (S S e)`. -/
def A0 : Tm := .S ⋆ e ⋆ (.S ⋆ .S ⋆ e)

/-- **An `N`-head reached from a closed term.**  `tW Z e` reaches, in 15 head steps, a term with head `N` and first
argument `A0`. (Run: `[S (SSS)(SS), Z, e] → [SSS, SS, e, Z e] → [S, S, e, SS e, Z e] → [e, S e, SS e, Z e]`; `e`
is called with `B = S S e`, `A = S e (S S e)`; `A` calls the copy of `e` with `A' = S S e (N A)`, which brings
`N A` to the front.) -/
theorem nhead_witness :
    (trun 15 (ton tW [Z, e])).map (fun v => (thd v, (targs v).head?)) = some (N, some A0) := by decide

/-- In that run `Z` never reaches the head: every term before step 15 is `S`-headed. -/
theorem nhead_before_Z : ∀ k < 15, ∀ u, trun k (ton tW [Z, e]) = some u → thdS u = true := by
  intro k hk u hu
  have h := nhead_witness
  cases hv : trun 15 (ton tW [Z, e]) with
  | none => rw [hv] at h; cases h
  | some v => exact trun_mid k hk hu hv

/-! ## Task 2(a), format `c = S`: the real numbers -/

/-- The base (marker) atom. -/
def Pb : Tm := .x 3

/-- `num (Sk l) P` on atoms: `l` letters with code `S` on the base `P = x 3`. -/
def numT : Nat → Tm
  | 0 => Pb
  | n + 1 => Lt .S (numT n)

/-- With real codes and numbers, `tW Z e_1` brings the base `P` to the head at step 15. -/
theorem marker_l0 : (trun 15 (ton tW [Z, numT 1])).map thd = some Pb := by decide
/-- … `tW Z e_2` at step 23. -/
theorem marker_l1 : (trun 23 (ton tW [Z, numT 2])).map thd = some Pb := by decide
/-- … `tW Z e_3` at step 31. -/
theorem marker_l2 : (trun 31 (ton tW [Z, numT 3])).map thd = some Pb := by decide

/-! ## The `V`-push law (no trailing argument) -/

/-- Every node whose function part has a `P`-variable has an argument with a `P`-variable. -/
def vpush (P : Nat → Bool) : Tm → Bool
  | .app u v => (!occ P u || occ P v) && vpush P u && vpush P v
  | _ => true

theorem vpush_step (P : Nat → Bool) : ∀ {t t' : Tm}, vpush P t = true → tstep t = some t' → vpush P t' = true
  | .app f a, t', hI, h => by
    cases hf : tstep f with
    | some f' =>
      simp only [tstep, hf, Option.some.injEq] at h; subst h
      simp only [vpush, Bool.and_eq_true] at hI ⊢
      exact ⟨⟨by rw [occ_step P hf]; exact hI.1.1, vpush_step P hI.1.2 hf⟩, hI.2⟩
    | none =>
      simp only [tstep, hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        simp only [vpush, occ] at hI ⊢
        revert hI
        generalize occ P y = py; generalize occ P z = pz; generalize occ P a = pa
        generalize vpush P y = vy; generalize vpush P z = vz; generalize vpush P a = va
        revert py pz pa vy vz va; decide

theorem vpush_run (P : Nat → Bool) : ∀ (m : Nat) {t u : Tm}, vpush P t = true → trun m t = some u →
    vpush P u = true
  | 0, t, u, hI, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hI
  | m + 1, t, u, hI, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact vpush_run P m (vpush_step P hI h1) h

theorem vpush_vfree (P : Nat → Bool) : ∀ {t : Tm}, vfree t = true → vpush P t = true
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h
    simp [vpush, occ_vfree P h.1, vpush_vfree P h.1, vpush_vfree P h.2]
  | .S, _ => rfl | .K, _ => rfl | .I, _ => rfl
  | .x _, h => by cases h

/-- All variables. -/
def allV : Nat → Bool := fun _ => true

theorem vpush_init {t : Tm} (ht : vfree t = true) : vpush allV (ton t [Z, e]) = true := by
  show vpush allV (t ⋆ Z ⋆ e) = true
  simp only [vpush, occ, occ_vfree allV ht, vpush_vfree allV ht]
  rfl

/-- **`V`-push along every head run of `t Z e`** (`t` closed): every node whose function part contains a variable
has an argument containing one; so closed items precede all others, and the arguments of every call of a copy of
`e` carry variables. -/
theorem vpush_reach {t : Tm} (ht : vfree t = true) {m : Nat} {u : Tm} (hu : trun m (ton t [Z, e]) = some u) :
    vpush allV u = true :=
  vpush_run allV m (vpush_init ht) hu

/-- A closed trailing argument breaks `V`-push at the start. -/
theorem vpush_trail_fails {t r : Tm} (hr : vfree r = true) : vpush allV (ton t [Z, e, r]) = false := by
  show vpush allV (t ⋆ Z ⋆ e ⋆ r) = false
  have h1 : occ allV (t ⋆ Z ⋆ e) = true := by simp [occ, Z, allV]
  simp [vpush, h1, occ_vfree allV hr]

end NoDec2
