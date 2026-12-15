import Ski.PassengerTouch
open StallLaw FirstArrival TwinLaw

/-!
# NoDec: for closed pure-`S` `t`, `Z` never reaches the head of `t Z e` with an `N`-headed first argument
(atom model, no trailing argument, `S`-only head run)

The closed-`s` DEC-BODY question: is there a closed `t` with `t Z e →Hd Z (N A) …`, where `e = L c N =
S (S (S S c) N)` is one race letter on the rest `N`? Here `Z = x 0`, `c = x 1`, `N = x 2` are ATOMS, and the run
is `StallLaw`'s `S`-only head run (`K`, `I` inert).

* `gB t` (Z-absorption): every `Z` heads a `Z`-spine with at least one argument, whose first argument is not
  `N`-headed (arguments of a `Z`-spine are frozen until `Z` reaches the head). `gB_step`: preserved by every
  head step; `absorbed_no_dec`.
* `dec_needs_wrap`, `dec_needs_wrapN`: for closed `t`, a decrement is preceded by a Z-wrap (`Wrap`, `WrapN`:
  a step `S [a, b, c, …]` with `a`, `b` passenger-free, `a` not `Z`-headed, `gB (b ⋆ c) = false` (`WrapN`
  refines this to `b ≠ Z ∧ gB b = false`), `c` carrying the passenger). `orig_touch_no_wrap`: the original passenger
  never Z-wraps (for `2 ≤ |targs t|`, as in `PassengerTouch`).
* `no_wrap_reach`: no term reachable from `t Z e` (`t` closed) is a Z-wrap. Proof: one whole-term invariant
  `Full = J ∧ ordOK ∧ St`, `St = gB ∨ NZ ∨ ZN ∨ Sp ∨ Prot`, with `PassengerTouch.Inv` strengthened by chain and
  `Rr` records on the spilled item (`start_full`, `full_step`, `reach`, `noWrapN`).
* **`no_dec`**: for every closed `t`, whenever the head run of `t Z e` first brings `Z` to the head, `Z`'s
  first argument is not `N`-headed. So `t Z e` never head-reduces to `Z N …` or `Z (N A) …`.
* `wrap_to_dec` (`decide`): the open Z-wrap `S (S S S) (S Z) e` does reach `Z (N A) …` in 13 steps, so the
  conclusion is not trivially true of `S`-terms.

SCOPE (exact). Closed pure-`S` `t` (or `t` with `K`, `I` treated as inert); start `t Z e` with no trailing
argument; the run up to the first non-`S` head. Routes in which `c` or `N` (or `K`, `I`) reaches the head before
`Z` are not followed and are NOT covered; real DEC-BODY with concrete codes and number is covered only up to the
first such head. That "first argument not `N`-headed" excludes every `l`-letter result is the hand letter-count
argument of the DEC-BODY notes (P2-D1 §3), not formalized here.
NOT CLAIMED: anything with a trailing argument; the "fires when empty" clause (a zero test); the definability
of firing sets (∃(+,|)); universality either way.
-/

namespace NoDec

local infixl:100 " ⋆ " => Tm.app

def gB : Tm → Bool
  | .x i => i != 0
  | .app f a => if f = .x 0 then !(thd a == .x 2) else if thd f = .x 0 then gB f else gB f && gB a
  | _ => true

theorem thd_app (f a : Tm) : thd (f ⋆ a) = thd f := rfl

theorem gB_app_nonZ {f a : Tm} (h : thd f ≠ .x 0) : gB (f ⋆ a) = (gB f && gB a) := by
  have hf : f ≠ .x 0 := by rintro rfl; exact h rfl
  simp [gB, hf, h]

theorem gB_app_Zh {f a : Tm} (h : thd f = .x 0) (hf : f ≠ .x 0) : gB (f ⋆ a) = gB f := by
  simp [gB, hf, h]

theorem gB_ton_nonZ : ∀ (l : List Tm) {h : Tm}, thd h ≠ .x 0 → gB (ton h l) = (gB h && l.all gB)
  | [], h, _ => by simp [ton]
  | x :: l, h, hh => by
    show gB (ton (h ⋆ x) l) = _
    rw [gB_ton_nonZ l (by rw [thd_app]; exact hh), gB_app_nonZ hh]
    simp [Bool.and_assoc]

theorem gB_ton_Zh : ∀ (l : List Tm) {h : Tm}, thd h = .x 0 → h ≠ .x 0 → gB (ton h l) = gB h
  | [], h, _, _ => rfl
  | x :: l, h, hh, hn => by
    show gB (ton (h ⋆ x) l) = _
    rw [gB_ton_Zh l (by rw [thd_app]; exact hh) (by intro h'; cases h'), gB_app_Zh hh hn]

/-- A `G`-good `Z`-headed term has a first argument, and it is not `N`-headed. -/
theorem gB_first : ∀ (u : Tm), thd u = .x 0 → gB u = true → ∃ w rest, targs u = w :: rest ∧ thd w ≠ .x 2
  | .x 0, _, h => by simp [gB] at h
  | .app f a, hu, h => by
    by_cases hf : f = .x 0
    · subst hf; simp [gB] at h; exact ⟨a, [], rfl, h⟩
    · rw [gB_app_Zh (f := f) (a := a) hu hf] at h
      obtain ⟨w, rest, h1, h2⟩ := gB_first f hu h
      exact ⟨w, rest ++ [a], by simp [targs, h1], h2⟩
  | .S, hu, _ => by cases hu
  | .K, hu, _ => by cases hu
  | .I, hu, _ => by cases hu
  | .x (_ + 1), hu, _ => by cases hu

/-- One head step on items: the new term. -/
theorem step_eq {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : t₁ = ton a (c :: (b ⋆ c) :: R) := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  rw [eq_ton t₁, h1, h2, ton_append, ton_thd_targs]

theorem eq_tonS {t : Tm} (hs : thdS t = true) : t = ton .S (targs t) := by
  have := ton_thd_targs t; rw [thd_S hs] at this; exact this.symm

theorem gB_items {t : Tm} (hs : thdS t = true) : gB t = (targs t).all gB := by
  conv => lhs; rw [eq_tonS hs]
  rw [gB_ton_nonZ _ (by intro h; cases h)]; rfl

/-- **Z-absorption law, one step.**  `G`-goodness of the whole term is preserved by every head step. -/
theorem gB_step {t t₁ : Tm} (hs : thdS t = true) (h : tstep t = some t₁) (hg : gB t = true) : gB t₁ = true := by
  obtain ⟨a, b, c, R, ht⟩ := step_three hs h
  rw [step_eq hs ht h]
  rw [gB_items hs, ht] at hg
  simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨ha, hb, hc, hR⟩ := hg
  by_cases hza : thd a = .x 0
  · have han : a ≠ .x 0 := by rintro rfl; simp [gB] at ha
    rw [gB_ton_Zh _ hza han]; exact ha
  · rw [gB_ton_nonZ _ hza]
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
    refine ⟨ha, hc, ?_, hR⟩
    by_cases hzb : thd b = .x 0
    · have hbn : b ≠ .x 0 := by rintro rfl; simp [gB] at hb
      rw [gB_app_Zh hzb hbn]; exact hb
    · rw [gB_app_nonZ hzb]; simp [hb, hc]

/-- **Z-absorption law, runs.**  Once the whole term is `G`-good, every later `Z`-head has a first argument that is
not `N`-headed. -/
theorem gB_run : ∀ (m : Nat) {u v : Tm}, gB u = true → trun m u = some v → gB v = true
  | 0, u, v, hg, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hg
  | m + 1, u, v, hg, h => by
    cases hs : thdS u with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at h
      | some u₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact gB_run m (gB_step hs h1 hg) h

theorem absorbed_no_dec {m : Nat} {u v : Tm} (hg : gB u = true) (h : trun m u = some v) (hz : thd v = .x 0) :
    ∃ w rest, targs v = w :: rest ∧ thd w ≠ .x 2 :=
  gB_first v hz (gB_run m hg h)

/-! ## Occurrence facts -/

theorem occ_item (P : Nat → Bool) {t x : Tm} (hx : x ∈ targs t) (h : occ P t = false) : occ P x = false := by
  rw [← ton_thd_targs t, occ_ton] at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  have := h.2 x hx; simpa using this

theorem occ_x2 : ∀ {x : Tm}, thd x = .x 2 → occ isP x = true
  | .app f _, h => by simp [occ, occ_x2 (x := f) h]
  | .x i, h => by cases h; rfl
  | .S, h => by cases h
  | .K, h => by cases h
  | .I, h => by cases h

theorem occ_x0 : ∀ {x : Tm}, thd x = .x 0 → occ isZ x = true
  | .app f _, h => by simp [occ, occ_x0 (x := f) h]
  | .x i, h => by cases h; rfl
  | .S, h => by cases h
  | .K, h => by cases h
  | .I, h => by cases h

theorem gB_noZ : ∀ {x : Tm}, occ isZ x = false → gB x = true
  | .app f a, h => by
    have h1 : occ isZ f = false := by cases hf : occ isZ f <;> simp_all [occ]
    have h2 : occ isZ a = false := by cases ha : occ isZ a <;> simp_all [occ]
    have hf : thd f ≠ .x 0 := fun h' => by rw [occ_x0 h'] at h1; exact Bool.noConfusion h1
    rw [gB_app_nonZ hf, gB_noZ h1, gB_noZ h2]; rfl
  | .x 0, h => absurd h (by decide)
  | .x (_ + 1), _ => rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl

/-! ## The invariant before absorption -/

/-- Every passenger-carrying item is `G`-good, and no item is `N`-headed. -/
def Inv2 (u : Tm) : Prop :=
  (∀ x ∈ targs u, occ isP x = true → gB x = true) ∧ (∀ x ∈ targs u, thd x ≠ .x 2)

def J (u : Tm) : Prop := Inv2 u ∨ gB u = true

/-- The Z-wrap configuration: a `Z`-only (passenger-free) item `b` that is not `G`-good, wrapped around a
passenger-carrying item `c`, by a step whose first item `a` is passenger-free and not `Z`-headed. -/
def Wrap (u : Tm) : Prop :=
  thdS u = true ∧ ∃ a b c R, targs u = a :: b :: c :: R ∧ thd a ≠ .x 0 ∧ occ isP a = false ∧
    occ isP b = false ∧ occ isP c = true ∧ gB (b ⋆ c) = false

theorem mem_idx {l : List Tm} {x : Tm} (h : x ∈ l) : ∃ j : Nat, l[j]? = some x := List.mem_iff_getElem?.1 h

/-- If the first item is passenger-carrying, every item is `G`-good (order law). -/
theorem whole_good {u a : Tm} {r : List Tm} (hs : thdS u = true) (hu : targs u = a :: r)
    (hP : occ isP a = true) (hI : Inv2 u) (ho : ordOK isP isZ u = true) : gB u = true := by
  rw [gB_items hs, List.all_eq_true]
  intro x hx
  cases hpx : occ isP x with
  | true => exact hI.1 x hx hpx
  | false =>
    cases hzx : occ isZ x with
    | false => exact gB_noZ hzx
    | true =>
      exfalso
      obtain ⟨j, hj⟩ := mem_idx hx
      have ho' : ordOK isP isZ (ton .S (targs u)) = true := by rw [← eq_tonS hs]; exact ho
      rcases j with _ | j
      · rw [hu] at hj; simp at hj; subst hj; rw [hP] at hpx; cases hpx
      · have := ord_items isP isZ .S (targs u) ho' 0 (j + 1) (by omega) a x (by rw [hu]; rfl) hj hP hzx
        rw [hpx] at this; cases this

theorem J_step {u u₁ a b c : Tm} {R : List Tm} (hs : thdS u = true) (hu : targs u = a :: b :: c :: R)
    (h : tstep u = some u₁) (_ha : thd a ≠ .x 0) (ho : ordOK isP isZ u = true) (hJ : J u)
    (hw : ¬ (occ isP a = false ∧ occ isP b = false ∧ occ isP c = true ∧ gB (b ⋆ c) = false)) : J u₁ := by
  rcases hJ with hI | hg
  · cases hPa : occ isP a with
    | true => exact .inr (gB_step hs h (whole_good hs hu hPa hI ho))
    | false =>
      left
      have hmem : ∀ x, x ∈ targs u₁ ↔ x ∈ targs a ∨ x = c ∨ x = b ⋆ c ∨ x ∈ R := by
        intro x; rw [(step_items hs hu h).2]; simp
      have hin : ∀ x, x ∈ targs u ↔ x = a ∨ x = b ∨ x = c ∨ x ∈ R := by intro x; rw [hu]; simp
      refine ⟨fun x hx hpx => ?_, fun x hx => ?_⟩
      · rcases (hmem x).1 hx with hx | rfl | rfl | hx
        · rw [occ_item isP hx hPa] at hpx; cases hpx
        · exact hI.1 _ ((hin _).2 (.inr (.inr (.inl rfl)))) hpx
        · cases hPb : occ isP b with
          | false =>
            have hPc : occ isP c = true := by simpa [occ, hPb] using hpx
            cases hg : gB (b ⋆ c) with
            | true => rfl
            | false => exact absurd ⟨hPa, hPb, hPc, hg⟩ hw
          | true =>
            have hgb := hI.1 b ((hin _).2 (.inr (.inl rfl))) hPb
            by_cases hzb : thd b = .x 0
            · have hbn : b ≠ .x 0 := by rintro rfl; simp [occ, isP] at hPb
              rw [gB_app_Zh hzb hbn]; exact hgb
            · rw [gB_app_nonZ hzb, hgb]
              cases hPc : occ isP c with
              | true => exact hI.1 c ((hin _).2 (.inr (.inr (.inl rfl)))) hPc
              | false =>
                cases hzc : occ isZ c with
                | false => exact gB_noZ hzc
                | true =>
                  have ho' : ordOK isP isZ (ton .S (targs u)) = true := by rw [← eq_tonS hs]; exact ho
                  have := ord_items isP isZ .S (targs u) ho' 1 2 (by omega) b c (by rw [hu]; rfl)
                    (by rw [hu]; rfl) hPb hzc
                  rw [hPc] at this; cases this
        · exact hI.1 x ((hin _).2 (.inr (.inr (.inr hx)))) hpx
      · rcases (hmem x).1 hx with hx | rfl | rfl | hx
        · intro h2; have := occ_x2 h2; rw [occ_item isP hx hPa] at this; cases this
        · exact hI.2 _ ((hin _).2 (.inr (.inr (.inl rfl))))
        · rw [thd_app]; exact hI.2 _ ((hin _).2 (.inr (.inl rfl)))
        · exact hI.2 x ((hin _).2 (.inr (.inr (.inr hx))))
  · exact .inr (gB_step hs h hg)

/-- The last step into a `Z`-head. -/
theorem J_final {u v a b c : Tm} {R : List Tm} (hs : thdS u = true) (hu : targs u = a :: b :: c :: R)
    (h : tstep u = some v) (ha : thd a = .x 0) (hJ : J u) : ∀ w, (targs v)[0]? = some w → thd w ≠ .x 2 := by
  intro w hw
  rcases hJ with hI | hg
  · have hv := (step_items hs hu h).2
    have ham : a ∈ targs u := by rw [hu]; simp
    by_cases han : a = .x 0
    · subst han
      rw [hv] at hw; simp [targs] at hw; subst hw
      exact hI.2 _ (by rw [hu]; simp)
    · have hne : targs a ≠ [] := by
        intro h0; apply han; rw [eq_ton a, ha, h0]; rfl
      obtain ⟨w', rest, ha'⟩ : ∃ w' rest, targs a = w' :: rest := by
        cases h' : targs a with
        | nil => exact absurd h' hne
        | cons w' rest => exact ⟨w', rest, rfl⟩
      rw [hv, ha'] at hw; simp at hw; subst hw
      cases hPa : occ isP a with
      | false =>
        intro h2; have := occ_x2 h2
        rw [occ_item isP (t := a) (by rw [ha']; simp) hPa] at this; cases this
      | true =>
        obtain ⟨w'', rest', h1, h2⟩ := gB_first a ha (hI.1 a ham hPa)
        rw [ha'] at h1; injection h1 with h1; subst h1; exact h2
  · obtain ⟨w', rest, h1, h2⟩ := gB_first v (by rw [(step_items hs hu h).1]; exact ha) (gB_step hs h hg)
    rw [h1] at hw; injection hw with hw; subst hw; exact h2

theorem main : ∀ (m : Nat) {u v : Tm}, J u → ordOK isP isZ u = true → thd u ≠ .x 0 → trun m u = some v →
    thd v = .x 0 → ∀ w, (targs v)[0]? = some w → thd w = .x 2 →
    ∃ k u', k < m ∧ trun k u = some u' ∧ Wrap u'
  | 0, u, v, _, _, hz, h, hv, _, _, _ => by
    simp only [trun, Option.some.injEq] at h; subst h; exact absurd hv hz
  | m + 1, u, v, hJ, ho, hz, h, hv, w, hw, hN => by
    cases hs : thdS u with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at h
      | some u₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨a, b, c, R, hu⟩ := step_three hs h1
        have hth := (step_items hs hu h1).1
        by_cases ha : thd a = .x 0
        · cases m with
          | zero =>
            simp only [trun, Option.some.injEq] at h; subst h
            exact absurd hN (J_final hs hu h1 ha hJ w hw)
          | succ m' =>
            have : thdS u₁ = false := by
              cases h' : thdS u₁ with
              | false => rfl
              | true => have := thd_S h'; rw [hth, ha] at this; cases this
            simp [trun, this] at h
        · by_cases hwr : occ isP a = false ∧ occ isP b = false ∧ occ isP c = true ∧ gB (b ⋆ c) = false
          · exact ⟨0, u, by omega, rfl, hs, a, b, c, R, hu, ha, hwr⟩
          · obtain ⟨k, u', hk, h2, h3⟩ := main m (J_step hs hu h1 ha ho hJ hwr) (ord_step isP isZ ho h1)
              (by rw [hth]; exact ha) h hv w hw hN
            refine ⟨k + 1, u', by omega, ?_, h3⟩
            simp only [trun, hs, h1, if_true, Option.bind_some]; exact h2

theorem start_J {t : Tm} (ht : vfree t = true) : J (ton t [Z, e]) := by
  left
  refine ⟨fun x hx hpx => ?_, fun x hx => ?_⟩
  · rw [targs_ton] at hx; simp at hx
    rcases hx with hx | rfl | rfl
    · rw [occ_vfree isP (vfree_items t ht x hx)] at hpx; cases hpx
    · cases hpx
    · rfl
  · rw [targs_ton] at hx; simp at hx
    rcases hx with hx | rfl | rfl
    · intro h2; have := occ_x2 h2; rw [occ_vfree isP (vfree_items t ht x hx)] at this; cases this
    · intro h2; cases h2
    · intro h2; cases h2

theorem thd_vfree : ∀ {t : Tm}, vfree t = true → thd t ≠ .x 0
  | .app f _, h => by simp only [vfree, Bool.and_eq_true] at h; exact thd_vfree (t := f) h.1
  | .x _, h => by cases h
  | .S, _ => by intro h; cases h
  | .K, _ => by intro h; cases h
  | .I, _ => by intro h; cases h

/-- **THE Z-WRAP REDUCTION.**  For closed `t`: if a head run of `t Z e` brings `Z` to the head with an `N`-headed
first argument (a decrement `Z (N A) …`), then strictly earlier in the run there is a Z-wrap: a step
`S [a, b, c, …]` with `a` passenger-free and not `Z`-headed, `b` passenger-free and not `G`-good (it carries a
`Z` that does not head a frozen `Z`-spine, or is a bare `Z` meeting an `N`-headed `c`), and `c` passenger-carrying. -/
theorem dec_needs_wrap {t : Tm} (ht : vfree t = true) {m : Nat} {v w : Tm}
    (h : trun m (ton t [Z, e]) = some v) (hz : thd v = .x 0) (hw : (targs v)[0]? = some w)
    (hN : thd w = .x 2) : ∃ k u, k < m ∧ trun k (ton t [Z, e]) = some u ∧ Wrap u :=
  main m (start_J ht) (ord_init ht) (by rw [thd_ton]; exact thd_vfree ht) h hz w hw hN


theorem gB_Zh_free : ∀ {x : Tm}, thd x = .x 0 → x ≠ .x 0 → occ isP x = false → gB x = true
  | .app f a, h, _, hp => by
    have hf : occ isP f = false := by cases h' : occ isP f <;> simp_all [occ]
    have ha : occ isP a = false := by cases h' : occ isP a <;> simp_all [occ]
    by_cases hfz : f = .x 0
    · subst hfz
      have : thd a ≠ .x 2 := fun h2 => by rw [occ_x2 h2] at ha; cases ha
      simp [gB, this]
    · rw [gB_app_Zh (f := f) (a := a) h hfz]; exact gB_Zh_free h hfz hf
  | .x 0, _, hn, _ => absurd rfl hn
  | .x (_ + 1), h, _, _ => by cases h
  | .S, h, _, _ => by cases h
  | .K, h, _, _ => by cases h
  | .I, h, _, _ => by cases h

/-- **The original passenger's first touch is never a Z-wrap.**  (With `|targs t| ≥ 2`; at the step that consumes
the original `e` at index 2, unless the first item is `Z`-headed, the node formed is `G`-good.) -/
theorem orig_touch_no_wrap {t u a b c : Tm} {R : List Tm} (h2 : 2 ≤ (targs t).length)
    (k : Trk (ton t [Z, e]) ((targs t).length + 1) u 2) (hs : thdS u = true)
    (hu : targs u = a :: b :: c :: R) (ha : thd a ≠ .x 0) (hb : occ isP b = false) : gB (b ⋆ c) = true := by
  rcases PassengerTouch.passenger_first_touch h2 k hs (by rw [hu]; rfl) (by rw [hu]; rfl) with h | ⟨X, x1, hX, -, h1⟩
  · exact absurd h ha
  · subst h1
    have hz : thd (X ⋆ a) = .x 0 := hX
    rw [gB_app_Zh hz (by intro h; cases h)]
    exact gB_Zh_free hz (by intro h; cases h) hb



/-! # P2-D5: the boundary protocol — no Z-wrap on reachable terms -/

open PassengerTouch

/-- Chains of left neighbours over `X0`: every wrap by the bare `S` is a wrap of a `Z`-headed item. -/
inductive ChS (X0 : Tm) : Tm → Prop
  | base : ChS X0 X0
  | app {b L : Tm} : ChS X0 L → (b = .S → Zh L) → ChS X0 (b ⋆ L)

def Q (x : Tm) : Prop := ∀ w, x = .S ⋆ w → Zh w ∨ occ isZ w = false

def Rr : Tm → Prop
  | .app f v => Q (f ⋆ v) ∧ (f = .S ⋆ (.S ⋆ .S) → Rr v)
  | x => Q x

theorem occ_app_l (P : Nat → Bool) {f v : Tm} (h : occ P (f ⋆ v) = false) : occ P f = false := by
  cases hf : occ P f <;> simp_all [occ]
theorem occ_app_r (P : Nat → Bool) {f v : Tm} (h : occ P (f ⋆ v) = false) : occ P v = false := by
  cases hv : occ P v <;> simp_all [occ]
theorem occ_app_of_r (P : Nat → Bool) {f v : Tm} (h : occ P v = true) : occ P (f ⋆ v) = true := by
  simp [occ, h]

theorem rr_noZ : ∀ {x : Tm}, occ isZ x = false → Rr x
  | .app f v, h => by
    refine ⟨fun w hw => ?_, fun _ => rr_noZ (occ_app_r isZ h)⟩
    injection hw with _ h2; subst h2; exact .inr (occ_app_r isZ h)
  | .S, _ => fun w hw => by cases hw
  | .K, _ => fun w hw => by cases hw
  | .I, _ => fun w hw => by cases hw
  | .x _, _ => fun w hw => by cases hw

theorem rr_Zh : ∀ {x : Tm}, Zh x → Rr x
  | .app f v, h => by
    refine ⟨fun w hw => ?_, fun hf => ?_⟩
    · injection hw with h1 _; subst h1; cases h
    · subst hf; cases h
  | .S, _ => fun w hw => by cases hw
  | .K, _ => fun w hw => by cases hw
  | .I, _ => fun w hw => by cases hw
  | .x _, _ => fun w hw => by cases hw

theorem rr_ch {X0 L : Tm} (hX : Zh X0) (h : ChS X0 L) : Rr L := by
  induction h with
  | base => exact rr_Zh hX
  | @app b L _ hS ih =>
    refine ⟨fun w hw => ?_, fun _ => ih⟩
    injection hw with h1 h2; subst h2; exact .inl (hS h1)

theorem rr_SS (b : Tm) : Rr (b ⋆ (.S ⋆ .S)) := by
  refine ⟨fun w hw => ?_, fun _ => ⟨fun w hw => ?_, fun h => ?_⟩⟩
  · injection hw with _ h2; subst h2; exact .inr rfl
  · injection hw with _ h2; subst h2; exact .inr rfl
  · cases h

/-- The first-touch invariant of `PassengerTouch`, strengthened by the chain record (`ChS`), the rule
"a bare `S` before the left neighbour only at the start", and the `Rr` records. -/
def Inv' (X0 : Tm) (u : Tm) (j : Nat) : Prop :=
  2 ≤ j ∧
  (∃ L, (targs u)[j - 1]? = some L ∧ RB X0 L ∧ ChS X0 L ∧
    (L = X0 ∨ ∃ M, (targs u)[j - 2]? = some M ∧ RB X0 M) ∧
    (∀ M, (targs u)[j - 2]? = some M → M = .S → L = X0)) ∧
  (j = 3 → thdS u = true → ∀ i0 i1 i2, (targs u)[0]? = some i0 → (targs u)[1]? = some i1 →
      (targs u)[2]? = some i2 →
      (∀ n, i0 = T n → Zh i1 ∨ Zh i2) ∧ (i0 = .S → Zh i2 ∨ ∃ x1, i2 = x1 ⋆ i1 ∧ Rr x1) ∧
      (i0 = .S ⋆ .S → Rr i1)) ∧
  (j = 2 → thdS u = true → ∀ i0 i1, (targs u)[0]? = some i0 → (targs u)[1]? = some i1 →
      Zh i0 ∨ ∃ X x1, Zh X ∧ i0 = x1 ⋆ X ∧ i1 = X ⋆ i0 ∧ Rr x1)

theorem inv_step' {X0 t t₁ a b c : Tm} {R : List Tm} {j : Nat} (hX : Zh X0) (hs : thdS t = true)
    (ht : targs t = a :: b :: c :: R) (h : tstep t = some t₁) (hj : 3 ≤ j) (hI : Inv' X0 t j) :
    Inv' X0 t₁ (j - 1 + (targs a).length) := by
  obtain ⟨hth, hta⟩ := step_items hs ht h
  obtain ⟨-, ⟨L, hL, hRB, hCh, hor, hC1⟩, hc, -⟩ := hI
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  generalize hm : (targs a).length = m
  have hidx : i + 3 - 1 + m = m + (i + 2) := by omega
  rw [hidx]
  rw [ht] at hL
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rcases i with _ | _ | i
    · simp at hL; subst hL
      refine ⟨b ⋆ c, ?_, .app b hRB, .app hCh (fun hb => ?_), .inr ⟨c, ?_, hRB⟩, fun M hM hMS => ?_⟩
      · rw [hta, ← hm]; have : (targs a).length + (0 + 2) - 1 = (targs a).length + 1 := by omega
        rw [this]; exact gm1
      · have := hC1 b (by rw [ht]; rfl) hb; rw [this]; exact hX
      · rw [hta, ← hm]; have : (targs a).length + (0 + 2) - 2 = (targs a).length := by omega
        rw [this]; exact gm
      · rw [hta, ← hm] at hM
        have : (targs a).length + (0 + 2) - 2 = (targs a).length := by omega
        rw [this, gm] at hM; injection hM with hM; subst hM; subst hMS
        have := RB.of_S hRB; subst this; cases hX
    · simp at hL
      refine ⟨L, ?_, hRB, hCh, ?_, fun M hM hMS => ?_⟩
      · rw [hta, ← hm]; have : (targs a).length + (0 + 1 + 2) - 1 = (targs a).length + (0 + 2) := by omega
        rw [this, gmR]; simp [hL]
      · rcases hor with h0 | ⟨M, hM, hMR⟩
        · exact .inl h0
        · rw [ht] at hM; simp at hM; subst hM
          refine .inr ⟨b ⋆ c, ?_, .app b hMR⟩
          rw [hta, ← hm]; have : (targs a).length + (0 + 1 + 2) - 2 = (targs a).length + 1 := by omega
          rw [this]; exact gm1
      · rw [hta, ← hm] at hM
        have : (targs a).length + (0 + 1 + 2) - 2 = (targs a).length + 1 := by omega
        rw [this, gm1] at hM; injection hM with hM; subst hM; cases hMS
    · refine ⟨L, ?_, hRB, hCh, ?_, fun M hM hMS => ?_⟩
      · rw [hta, ← hm]; have : (targs a).length + (i + 1 + 1 + 2) - 1 = (targs a).length + ((i + 1) + 2) := by omega
        rw [this, gmR]; simpa using hL
      · rcases hor with h0 | ⟨M, hM, hMR⟩
        · exact .inl h0
        · refine .inr ⟨M, ?_, hMR⟩
          rw [ht] at hM
          rw [hta, ← hm]; have : (targs a).length + (i + 1 + 1 + 2) - 2 = (targs a).length + (i + 2) := by omega
          rw [this, gmR]; simpa using hM
      · apply hC1 M _ hMS
        rw [hta, ← hm] at hM
        have : (targs a).length + (i + 1 + 1 + 2) - 2 = (targs a).length + (i + 2) := by omega
        rw [this, gmR] at hM
        rw [ht]; simpa using hM
  · intro h3 hs1 i0 i1 i2 h0 h1 h2
    rw [hta] at h0 h1 h2
    rcases i with _ | _ | i
    · have hm1 : m = 1 := by omega
      subst hm1
      match hA : targs a, hm with
      | [a1], _ =>
        rw [hA] at h0 h1 h2; simp at h0 h1 h2; subst h0; subst h1; subst h2
        simp at hL; subst hL
        have hta1 : thd a = .S := by rw [← hth]; exact thd_S hs1
        have haa : a = .S ⋆ a1 := by rw [eq_ton a, hta1, hA]; rfl
        have hcc := hc rfl hs a b c (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)
        refine ⟨fun n hn => ?_, fun ha1 => .inr ⟨b, rfl, ?_⟩, fun ha1 => rr_ch hX hCh⟩
        · subst hn
          rcases hcc.1 (n + 1) (by rw [haa]; rfl) with h | h
          · exact .inr (Zh_app h)
          · exact .inl h
        · subst ha1; exact hcc.2.2 haa
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [List.length_eq_zero_iff] at hm
      rw [hm] at h0 h1 h2; simp at h0 h1 h2; subst h0; subst h1
      simp at hL; rw [hL] at h2; injection h2 with h2; subst h2
      rcases hor with h0 | ⟨M, hM, hMR⟩
      · subst h0
        refine ⟨fun _ _ => .inr hX, fun _ => .inl hX, fun hcS => ?_⟩
        subst hcS; exact rr_SS b
      · rw [ht] at hM; simp at hM; subst hM
        refine ⟨fun n hn => ?_, fun hn => ?_, fun hn => ?_⟩
        · subst hn; have := RB_T n hMR; rw [hX] at this; cases this
        · subst hn; have := RB_T 0 hMR; rw [hX] at this; cases this
        · subst hn; have := RB_T 1 hMR; rw [hX] at this; cases this
    · exact absurd h3 (by omega)
  · intro h2 hs1 i0 i1 h0 h1
    have hi : i = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hi; subst hm0
    rw [List.length_eq_zero_iff] at hm
    rw [hta, hm] at h0 h1; simp at h0 h1; subst h0; subst h1
    simp at hL; subst hL
    have hta1 : thd a = .S := by rw [← hth]; exact thd_S hs1
    have haS : a = .S := by rw [eq_ton a, hta1, hm]; rfl
    have hh := hc rfl hs a b c (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)
    have h1 := hh.1 0 haS
    rcases hh.2.1 haS with h | ⟨x1, hx, hr⟩
    · exact .inl h
    · rcases h1 with h1 | h1
      · exact .inr ⟨b, x1, h1, hx, rfl, hr⟩
      · exact .inl h1

/-! ## The states -/

/-- No `Z`-only item: every item carries the passenger or has no `Z`. -/
def NZ (u : Tm) : Prop := ∀ x ∈ targs u, occ isP x = true ∨ occ isZ x = false
/-- The first item is `Z`-headed (`Z` reaches the head at the next step). -/
def ZN (u : Tm) : Prop := ∃ x r, targs u = x :: r ∧ Zh x
/-- A spill `[w, X, B, r]`: `w` `Z`-free, `X` `Z`-headed, `B` the boundary. -/
def Sp (u : Tm) : Prop := ∃ w X B r, targs u = w :: X :: B :: r ∧ occ isZ w = false ∧ occ isP w = false ∧
  Zh X ∧ occ isP X = false ∧ occ isP B = true ∧ ∀ x ∈ r, occ isP x = true ∨ occ isZ x = false
/-- The boundary (first passenger-carrying item) at index `j`, protected by `Inv'` over a `Z`-headed `X0`. -/
def Prot (u : Tm) : Prop := ∃ X0 j B, Zh X0 ∧ Inv' X0 u j ∧ (targs u)[j]? = some B ∧ occ isP B = true ∧
  ∀ x ∈ (targs u).take j, occ isP x = false

def St (u : Tm) : Prop := gB u = true ∨ NZ u ∨ ZN u ∨ Sp u ∨ Prot u

def Full (u : Tm) : Prop := J u ∧ ordOK isP isZ u = true ∧ St u

/-- The Wizard's N1 form of a Z-wrap: `b` is not the bare `Z` and is not `G`-good. -/
def WrapN (u : Tm) : Prop :=
  thdS u = true ∧ ∃ a b c R, targs u = a :: b :: c :: R ∧ thd a ≠ .x 0 ∧ occ isP a = false ∧
    occ isP b = false ∧ occ isP c = true ∧ b ≠ .x 0 ∧ gB b = false

theorem gB_of_items {u x : Tm} (hs : thdS u = true) (hg : gB u = true) (hx : x ∈ targs u) : gB x = true := by
  rw [gB_items hs, List.all_eq_true] at hg; exact hg x hx

/-- **No N1-wrap in any state.** -/
theorem noWrapN {u a b c : Tm} {R : List Tm} (hSt : St u) (hs : thdS u = true) (hu : targs u = a :: b :: c :: R)
    (ha : thd a ≠ .x 0) (_hPa : occ isP a = false) (hPb : occ isP b = false) (hPc : occ isP c = true)
    (hbz : b ≠ .x 0) (hgb : gB b = false) : False := by
  have hbm : b ∈ targs u := by rw [hu]; simp
  rcases hSt with hg | hN | ⟨x, r, hx, hZ⟩ | ⟨w, X, B, r, hx, -, -, hZX, hPX, -, -⟩ | ⟨X0, j, B, hX, hI, hB, hPB, hpre⟩
  · rw [gB_of_items hs hg hbm] at hgb; cases hgb
  · rcases hN b hbm with h | h
    · rw [hPb] at h; cases h
    · rw [gB_noZ h] at hgb; cases hgb
  · rw [hu] at hx; injection hx with hx; subst hx; exact ha hZ
  · rw [hu] at hx; injection hx with _ hx; injection hx with hx; subst hx
    rw [gB_Zh_free hZX hbz hPb] at hgb; cases hgb
  · obtain ⟨hj2, -, -, h2c⟩ := hI
    rcases Nat.lt_or_ge 2 j with hj | hj
    · have : c ∈ (targs u).take j := by
        rw [hu]; obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩; simp
      rw [hpre c this] at hPc; cases hPc
    · have hj2' : j = 2 := by omega
      rcases h2c hj2' hs a b (by rw [hu]; rfl) (by rw [hu]; rfl) with h | ⟨X, x1, hZX, -, hb, -⟩
      · exact ha h
      · subst hb
        rw [gB_Zh_free (Zh_app hZX) (by intro h; cases h) hPb] at hgb; cases hgb

/-- A D4 wrap at a point where `J` holds is an N1-wrap (or impossible). -/
theorem wrap_wrapN {u a b c : Tm} {R : List Tm} (hJ : J u) (hs : thdS u = true) (hu : targs u = a :: b :: c :: R)
    (hPc : occ isP c = true) (hg : gB (b ⋆ c) = false) : b ≠ .x 0 ∧ gB b = false := by
  have hbm : b ∈ targs u := by rw [hu]; simp
  have hcm : c ∈ targs u := by rw [hu]; simp
  rcases hJ with hI | hG
  · have hgc := hI.1 c hcm hPc
    have hNc := hI.2 c hcm
    by_cases hb : b = .x 0
    · subst hb
      have : gB (.x 0 ⋆ c) = !(thd c == .x 2) := by simp [gB]
      rw [this] at hg
      cases hh : (thd c == .x 2) with
      | true => exact absurd (by simpa using hh) hNc
      | false => rw [hh] at hg; cases hg
    · refine ⟨hb, ?_⟩
      by_cases hzb : thd b = .x 0
      · rw [gB_app_Zh hzb hb] at hg; exact hg
      · rw [gB_app_nonZ hzb, hgc] at hg; simpa using hg
  · have hgb := gB_of_items hs hG hbm
    have hgc := gB_of_items hs hG hcm
    exfalso
    by_cases hb : b = .x 0
    · subst hb; simp [gB] at hgb
    · by_cases hzb : thd b = .x 0
      · rw [gB_app_Zh hzb hb, hgb] at hg; cases hg
      · rw [gB_app_nonZ hzb, hgb, hgc] at hg; cases hg

/-- A fresh protected boundary: `l ++ X :: B :: r` with `X` `Z`-headed, `|l| ≥ 2`. -/
theorem prot_fresh {u X B : Tm} {l r : List Tm} (hl : 2 ≤ l.length) (hu : targs u = l ++ X :: B :: r)
    (hX : Zh X) (hPX : occ isP X = false) (hPl : ∀ x ∈ l, occ isP x = false) (hPB : occ isP B = true)
    (h3 : ∀ p q, l = [p, q] → p = .S ⋆ .S → Rr q) : Prot u := by
  refine ⟨X, l.length + 1, B, hX, ⟨by omega, ⟨X, ?_, .refl X, .base, .inl rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩,
    ?_, hPB, ?_⟩
  · rw [hu]; simp
  · intro h3' _ i0 i1 i2 h0 h1 h2
    match l, hl, h3', hu with
    | [p, q], _, _, hu =>
      rw [hu] at h0 h1 h2; simp at h0 h1 h2; subst h0; subst h1; subst h2
      exact ⟨fun _ _ => .inr hX, fun _ => .inl hX, fun hp => h3 p q rfl hp⟩
  · intro h; exact absurd h (by omega)
  · rw [hu, List.getElem?_append_right (by omega)]; simp
  · intro x hx
    rw [hu] at hx
    have : (l ++ X :: B :: r).take (l.length + 1) = l ++ [X] := by
      rw [List.take_length_add_append]; rfl
    rw [this] at hx; simp at hx
    rcases hx with hx | rfl
    · exact hPl x hx
    · exact hPX

/-! ## The step -/

theorem full_step {u u₁ : Tm} (hF : Full u) (hs : thdS u = true) (h : tstep u = some u₁)
    (hs1 : thdS u₁ = true) : Full u₁ := by
  obtain ⟨hJ, ho, hSt⟩ := hF
  obtain ⟨a, b, c, R, hu⟩ := step_three hs h
  obtain ⟨hth, hta⟩ := step_items hs hu h
  have haS : thd a = .S := by rw [← hth]; exact thd_S hs1
  have ha : thd a ≠ .x 0 := by rw [haS]; intro h; cases h
  have hw : ¬ (occ isP a = false ∧ occ isP b = false ∧ occ isP c = true ∧ gB (b ⋆ c) = false) := by
    rintro ⟨hPa, hPb, hPc, hg⟩
    obtain ⟨hbz, hgb⟩ := wrap_wrapN hJ hs hu hPc hg
    exact noWrapN hSt hs hu ha hPa hPb hPc hbz hgb
  refine ⟨J_step hs hu h ha ho hJ hw, ord_step isP isZ ho h, ?_⟩
  have hgood : gB u = true → St u₁ := fun hg => .inl (gB_step hs h hg)
  have hin : ∀ y, y ∈ targs u ↔ y = a ∨ y = b ∨ y = c ∨ y ∈ R := by intro y; rw [hu]; simp
  cases hPa : occ isP a with
  | true =>
    apply hgood
    rcases hJ with hI | hg
    · exact whole_good hs hu hPa hI ho
    · exact hg
  | false =>
    rcases hSt with hg | hN | ⟨x, r, hx, hZ⟩ | ⟨w, X, B, r, hx, hZw, hPw, hZX, hPX, hPB, hr⟩ |
        ⟨X0, j, B, hX, hI, hB, hPB, hpre⟩
    · exact hgood hg
    · right; left
      intro x hx
      rw [hta] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · right
        rcases hN a ((hin a).2 (.inl rfl)) with h' | h'
        · rw [hPa] at h'; cases h'
        · exact occ_item isZ hx h'
      · exact hN _ ((hin _).2 (.inr (.inr (.inl rfl))))
      · rcases hN b ((hin b).2 (.inr (.inl rfl))) with h1 | h1
        · left; simp [occ, h1]
        · rcases hN c ((hin c).2 (.inr (.inr (.inl rfl)))) with h2 | h2
          · left; simp [occ, h2]
          · right; simp [occ, h1, h2]
      · exact hN x ((hin x).2 (.inr (.inr (.inr hx))))
    · rw [hu] at hx; injection hx with hx; subst hx; exact absurd hZ ha
    · rw [hu] at hx; injection hx with h1 hx; injection hx with h2 hx; injection hx with h3 h4
      subst h1; subst h2; subst h3; subst h4
      right; left
      intro x hx
      rw [hta] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact .inr (occ_item isZ hx hZw)
      · exact .inl hPB
      · exact .inl (occ_app_of_r isP hPB)
      · exact hr x hx
    · have hI' := hI
      obtain ⟨hj2, -, -, h2c⟩ := hI'
      rcases Nat.lt_or_ge 2 j with hj | hj
      · right; right; right; right
        refine ⟨X0, j - 1 + (targs a).length, B, hX, inv_step' hX hs hu h hj hI, ?_, hPB, ?_⟩
        · rw [hta, get_step hj, ← hu]; exact hB
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
          have hidx : i + 3 - 1 + (targs a).length = (targs a).length + (i + 2) := by omega
          rw [hta, hidx, List.take_length_add_append]
          rw [hu] at hpre
          intro x hx
          have hx' : x ∈ targs a ∨ x = c ∨ x = b ⋆ c ∨ x ∈ R.take i := by simpa using hx
          rcases hx' with hx | rfl | rfl | hx
          · exact occ_item isP hx hPa
          · exact hpre _ (by simp)
          · have hb := hpre b (by simp); have hc := hpre c (by simp); simp [occ, hb, hc]
          · exact hpre x (by simp [hx])
      · have hj2' : j = 2 := by omega
        subst hj2'
        have hBc : c = B := by rw [hu] at hB; simpa using hB
        subst hBc
        have ho' : ordOK isP isZ (ton .S (targs u)) = true := by rw [← eq_tonS hs]; exact ho
        have hRr : ∀ x ∈ R, occ isP x = true ∨ occ isZ x = false := by
          intro x hx
          cases hz : occ isZ x with
          | false => exact .inr rfl
          | true =>
            left
            obtain ⟨k, hk⟩ := mem_idx hx
            exact ord_items isP isZ .S (targs u) ho' 2 (k + 3) (by omega) c x (by rw [hu]; rfl)
              (by rw [hu]; simpa using hk) hPB hz
        rcases h2c rfl hs a b (by rw [hu]; rfl) (by rw [hu]; rfl) with hZa | ⟨X, x1, hZX, hax, hbx, hr⟩
        · exact absurd hZa ha
        · subst hax
          have hPx1 := occ_app_l isP hPa
          have hPX := occ_app_r isP hPa
          have hta' : targs u₁ = targs x1 ++ X :: c :: (b ⋆ c) :: R := by rw [hta]; simp [targs]
          have hx1S : thd x1 = .S := haS
          match hl : targs x1 with
          | [] => right; right; left; exact ⟨X, c :: (b ⋆ c) :: R, by rw [hta', hl]; rfl, hZX⟩
          | [w] =>
            have hx1 : x1 = .S ⋆ w := by rw [eq_ton x1, hx1S, hl]; rfl
            rw [hx1] at hr
            rcases hr.1 w rfl with hZw | hZw
            · right; right; left; exact ⟨w, X :: c :: (b ⋆ c) :: R, by rw [hta', hl]; rfl, hZw⟩
            · right; right; right; left
              refine ⟨w, X, c, (b ⋆ c) :: R, by rw [hta', hl]; rfl, hZw,
                occ_item isP (t := x1) (by rw [hl]; simp) hPx1, hZX, hPX, hPB, ?_⟩
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact .inl (occ_app_of_r isP hPB)
              · exact hRr x hx
          | p :: q :: rest =>
            right; right; right; right
            refine prot_fresh (l := p :: q :: rest) (by simp) (by rw [hta', hl]) hZX hPX
              (fun x hx => occ_item isP (t := x1) (by rw [hl]; exact hx) hPx1) hPB ?_
            intro p' q' hpq hp
            injection hpq with h1 hpq; injection hpq with h2 h3; subst h1; subst h2; subst h3
            have hx1 : x1 = .S ⋆ p ⋆ q := by rw [eq_ton x1, hx1S, hl]; rfl
            rw [hx1] at hr
            exact hr.2 (by rw [hp])

theorem reach : ∀ (m : Nat) {u v : Tm}, Full u → trun m u = some v → thdS v = true → Full v
  | 0, u, v, hF, h, _ => by simp only [trun, Option.some.injEq] at h; subst h; exact hF
  | m + 1, u, v, hF, h, hv => by
    cases hs : thdS u with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at h
      | some u₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        have hs1 : thdS u₁ = true := by
          cases m with
          | zero => simp only [trun, Option.some.injEq] at h; subst h; exact hv
          | succ m' =>
            cases h' : thdS u₁ with
            | true => rfl
            | false => simp [trun, h'] at h
        exact reach m (full_step hF hs h1 hs1) h hv

theorem start_full {t : Tm} (ht : vfree t = true) : Full (ton t [Z, e]) := by
  refine ⟨start_J ht, ord_init ht, ?_⟩
  have hT : targs (ton t [Z, e]) = targs t ++ [Z, e] := targs_ton _ _
  have hcl : ∀ x ∈ targs t, vfree x = true := vfree_items t ht
  generalize targs t = l at hT hcl
  match l, hT, hcl with
  | [], hT, _ => right; right; left; exact ⟨Z, [e], by rw [hT]; rfl, show thd Z = .x 0 from rfl⟩
  | [t1], hT, hcl =>
    right; right; right; left
    refine ⟨t1, Z, e, [], by rw [hT]; rfl, occ_vfree isZ (hcl t1 (by simp)),
      occ_vfree isP (hcl t1 (by simp)), rfl, rfl, rfl, by simp⟩
  | p :: q :: rest, hT, hcl =>
    right; right; right; right
    refine prot_fresh (l := p :: q :: rest) (by simp) (by rw [hT]) (show thd Z = .x 0 from rfl) rfl
      (fun x hx => occ_vfree isP (hcl x hx)) rfl ?_
    intro p' q' hpq _
    injection hpq with h1 hpq; injection hpq with h2 _; subst h1; subst h2
    exact rr_noZ (occ_vfree isZ (hcl q (by simp)))

/-! ## Conclusions -/

/-- **No Z-wrap is reachable.**  For closed `t`, no term on a head run of `t Z e` is a Z-wrap (D4 form) or an
N1-wrap. -/
theorem no_wrap_reach {t : Tm} (ht : vfree t = true) {k : Nat} {u : Tm} (hk : trun k (ton t [Z, e]) = some u) :
    ¬ Wrap u ∧ ¬ WrapN u := by
  constructor
  · rintro ⟨hs, a, b, c, R, hu, ha, hPa, hPb, hPc, hg⟩
    obtain ⟨hJ, -, hSt⟩ := reach k (start_full ht) hk hs
    obtain ⟨hbz, hgb⟩ := wrap_wrapN hJ hs hu hPc hg
    exact noWrapN hSt hs hu ha hPa hPb hPc hbz hgb
  · rintro ⟨hs, a, b, c, R, hu, ha, hPa, hPb, hPc, hbz, hgb⟩
    obtain ⟨-, -, hSt⟩ := reach k (start_full ht) hk hs
    exact noWrapN hSt hs hu ha hPa hPb hPc hbz hgb

/-- **THE CLOSED-s DEC-BODY NO-GO.**  For closed `t` (`S`, `K`, `I` allowed; `K`, `I` are inert under the
`S`-only head step), no head run of `t Z e` brings `Z` to the head with an `N`-headed first argument; in
particular `t Z e` never reaches `Z (N A) …`. -/
theorem no_dec {t : Tm} (ht : vfree t = true) {m : Nat} {v w : Tm}
    (h : trun m (ton t [Z, e]) = some v) (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) :
    thd w ≠ .x 2 := by
  intro hN
  obtain ⟨k, u, -, hk, hW⟩ := dec_needs_wrap ht h hz hw hN
  exact (no_wrap_reach ht hk).1 hW

/-- D4's reduction, with `J` recorded at the wrap point. -/
theorem main' : ∀ (m : Nat) {u v : Tm}, J u → ordOK isP isZ u = true → thd u ≠ .x 0 → trun m u = some v →
    thd v = .x 0 → ∀ w, (targs v)[0]? = some w → thd w = .x 2 →
    ∃ k u', k < m ∧ trun k u = some u' ∧ Wrap u' ∧ J u'
  | 0, u, v, _, _, hz, h, hv, _, _, _ => by
    simp only [trun, Option.some.injEq] at h; subst h; exact absurd hv hz
  | m + 1, u, v, hJ, ho, hz, h, hv, w, hw, hN => by
    cases hs : thdS u with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at h
      | some u₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨a, b, c, R, hu⟩ := step_three hs h1
        have hth := (step_items hs hu h1).1
        by_cases ha : thd a = .x 0
        · cases m with
          | zero =>
            simp only [trun, Option.some.injEq] at h; subst h
            exact absurd hN (J_final hs hu h1 ha hJ w hw)
          | succ m' =>
            have : thdS u₁ = false := by
              cases h' : thdS u₁ with
              | false => rfl
              | true => have := thd_S h'; rw [hth, ha] at this; cases this
            simp [trun, this] at h
        · by_cases hwr : occ isP a = false ∧ occ isP b = false ∧ occ isP c = true ∧ gB (b ⋆ c) = false
          · exact ⟨0, u, by omega, rfl, ⟨hs, a, b, c, R, hu, ha, hwr⟩, hJ⟩
          · obtain ⟨k, u', hk, h2, h3⟩ := main' m (J_step hs hu h1 ha ho hJ hwr) (ord_step isP isZ ho h1)
              (by rw [hth]; exact ha) h hv w hw hN
            refine ⟨k + 1, u', by omega, ?_, h3⟩
            simp only [trun, hs, h1, if_true, Option.bind_some]; exact h2

/-- **The reduction with the Wizard's N1 form of `Wrap`** (`b ≠ Z ∧ gB b = false`).  (Independent of the
protocol; by `no_wrap_reach` its conclusion never holds, so its hypothesis never does.) -/
theorem dec_needs_wrapN {t : Tm} (ht : vfree t = true) {m : Nat} {v w : Tm}
    (h : trun m (ton t [Z, e]) = some v) (hz : thd v = .x 0) (hw : (targs v)[0]? = some w)
    (hN : thd w = .x 2) : ∃ k u, k < m ∧ trun k (ton t [Z, e]) = some u ∧ WrapN u := by
  obtain ⟨k, u, hk, h1, ⟨hs, a, b, c, R, hu, ha, hPa, hPb, hPc, hg⟩, hJ⟩ :=
    main' m (start_J ht) (ord_init ht) (by rw [thd_ton]; exact thd_vfree ht) h hz w hw hN
  obtain ⟨hbz, hgb⟩ := wrap_wrapN hJ hs hu hPc hg
  exact ⟨k, u, hk, h1, hs, a, b, c, R, hu, ha, hPa, hPb, hPc, hbz, hgb⟩




/-- From the Z-wrap configuration `S [S S S, S Z, e]` (passenger-free `S S S`, unabsorbed `S Z`, passenger `e`),
13 head steps reach `Z` at the head with first argument `N A`, `A = S e (S Z e)` (two calls of `e`). -/
theorem wrap_to_dec : (trun 13 (ton .S [.S ⋆ .S ⋆ .S, .S ⋆ Z, e])).map (fun v => (thd v, (targs v).head?)) =
    some (Z, some (N ⋆ (.S ⋆ e ⋆ (.S ⋆ Z ⋆ e)))) := by decide

end NoDec
