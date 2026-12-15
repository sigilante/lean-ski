import Ski.NoDec3
open StallLaw FirstArrival TwinLaw PassengerTouch

/-!
# NoDec4: no one-letter decrement with a CONCRETE continuation `Z` (codes `c = S`, real numbers on the marker `P`)

NoDec3 takes the continuation `Z` to be an atom (`x 0`), so its run stops when `Z` reaches the head. In the real
loop `Z = c X s` is a term (`ForLoop.u_rule`: `W c X s → X s (c X s)`), and when it reaches the head it goes on
reducing. This module follows the run with a concrete `Zc` in the place of `Z`.

The event. `rho Zc` substitutes `Zc` for the atom `x 0`. By the lifting law (`StallLaw.lift`, here `trun_rho` on
`Tm`), every step of the generic run of `t Z e_{l+1}` (atom `Z`, which NoDec3 follows up to its first non-`S`
head) is, under `rho Zc`, a step of the concrete run of `t Zc e_{l+1}`, with the same step count. The generic run
stops at its first non-`S` head; when that head is `Z`, at step `m`, the concrete term at step `m` is
`Zc w (…)`, with `w` the instance of the generic first argument of `Z`. Before step `m` every generic term has
head `S` (`NoDec2.trun_mid`), so the head of every earlier concrete term is an `S` of the generic term, not the
instance of `Z`. Step `m` is therefore the FIRST time the continuation itself is at the head: the moment the body
hands control to the continuation, which is the event clause C1 (P2-D1 §1) constrains. After it the run is the
continuation's own run (`c X s` is the rest of the loop, and its run calls the body again).

* **`concrete_no_dec`**: for every closed `t`, every closed `Zc` (`vfree`: `S`, `K`, `I`), and every `l`: if
  the generic run of `t Z e_{l+1}` brings `Z` to the head at step `m`, then the concrete run of `t Zc e_{l+1}`
  takes exactly `m` head steps to a term `Zc w r₁ … r_k`, and `w` is neither `e_l` nor `e_l A` (any `A`).
  `concrete_no_dec_noP`: the same for every term `Zc` in which the marker atom `x 3` does not occur (for
  example `c X s` with `s` a further atom). `concrete_no_dec_closed_trail`: closed trailing items.
* **`concrete_before`**: before step `m` every concrete term is the instance of a generic term with head `S`.

Proof. NoDec3's simulation with the forbidden set `badZ l Zc w := bad l (rho Zc w)` (the forbidden set read
after the substitution) in place of `bad l`; NoDec3's `Z`-absorption law `gBp_step` holds for any forbidden set.
The letter count (`notbadZ`) carries over: `Zc` holds no marker, so neither `Zc` nor any of its subterms is a
number `e_k` or a `J`-node `J S e_k`, and the descent of `NoDec3.sub_ne_lt` goes through with the new case
`a = x 0`. (Without that hypothesis the count can fail: for `Zc = S`, `x 0 (J S e_{l-1})` becomes `e_l`.)

SCOPE (exact). Closed `t`; `Zc` closed (or any term without the marker atom `x 3`); start `t Zc e_{l+1}` (no
trailing argument), or with closed trailing items; every `l ≥ 0`; the `S`-only head run (`K`, `I` inert); the
event is the first head position of the instance of `Z` (the generic run's stop at `Z`). Forbidden first
arguments: exactly `e_l` and `e_l A`, syntactically.
NOT CLAIMED: anything after that event, in particular whether some later term of the concrete run (produced by
the continuation's own reduction, e.g. the next loop iteration) has the form `Zc e_l r'`; a term `Zc e_l r'`
that arises before the event by coincidence of syntax (an `S`-spine of the generic term that happens to spell
`Zc`, which is not the continuation); runs whose generic run stops at `P`, `K`, `I`, or never stops (there `Zc`
is never handed control); first arguments merely convertible to `e_l`; other codes; a non-atomic base `P`;
real `K`/`I` reduction; the zero-test clause C2; the T0 ∃(+,|) law; universality either way.
-/

namespace NoDec4

open NoDec NoDec2 NoDec3

local infixl:100 " ⋆ " => Tm.app

/-! ## The substitution `x 0 := Zc` and the lifting law on `Tm` -/

/-- `x 0 ↦ Zc`; every other atom and constant is fixed. -/
def rho (Zc : Tm) : Tm → Tm
  | .x 0 => Zc
  | .x (i + 1) => .x (i + 1)
  | .app f a => rho Zc f ⋆ rho Zc a
  | .S => .S
  | .K => .K
  | .I => .I

theorem thdS_rho (Zc : Tm) : ∀ {t : Tm}, thdS t = true → thdS (rho Zc t) = true
  | .S, _ => rfl
  | .app f _, h => thdS_rho Zc (t := f) h

/-- The substitution commutes with every `S`-headed head step. -/
theorem tstep_rho (Zc : Tm) : ∀ {t : Tm}, thdS t = true → tstep (rho Zc t) = (tstep t).map (rho Zc)
  | .S, _ => rfl
  | .app f a, h => by
    have ih := tstep_rho Zc (t := f) h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at ih
      simp only [rho, tstep, hf, ih, Option.map_some]
    | none =>
      rw [hf] at ih
      match f, h, hf, ih with
      | .S, _, _, _ => rfl
      | .app .S b, _, _, _ => rfl
      | .app (.app .S c) b, _, _, _ => rfl
      | .app (.app (.app g p) q) b, h, hf, ih =>
        simp only [rho] at ih ⊢
        rw [tstep, ih]
        all_goals (try simp only [Option.map_none])
        all_goals (try rw [tstep, hf])
        all_goals first | rfl | (intro y z hyz; cases hyz)

/-- **Lifting law on `Tm`.** A generic run of `m` steps is, under `x 0 := Zc`, a run of exactly `m` steps. -/
theorem trun_rho (Zc : Tm) : ∀ (m : Nat) {t v : Tm}, trun m t = some v → trun m (rho Zc t) = some (rho Zc v)
  | 0, t, v, h => by
    simp only [trun, Option.some.injEq] at h ⊢; rw [h]
  | m + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        simp only [trun, thdS_rho Zc hs, if_true, tstep_rho Zc hs, h1, Option.map_some, Option.bind_some]
        exact trun_rho Zc m h

theorem rho_ton (Zc : Tm) : ∀ (xs : List Tm) (h : Tm), rho Zc (ton h xs) = ton (rho Zc h) (xs.map (rho Zc))
  | [], _ => rfl
  | a :: xs, h => rho_ton Zc xs (h ⋆ a)

theorem rho_noZ (Zc : Tm) : ∀ {t : Tm}, occ isZ t = false → rho Zc t = t
  | .x 0, h => absurd h (by decide)
  | .x (_ + 1), _ => rfl
  | .app f a, h => by
    simp only [rho, rho_noZ Zc (occ_app_l isZ h), rho_noZ Zc (occ_app_r isZ h)]
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl

theorem rho_vfree (Zc : Tm) : ∀ {t : Tm}, vfree t = true → rho Zc t = t
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h
    simp only [rho, rho_vfree Zc h.1, rho_vfree Zc h.2]
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, h => by cases h

theorem rho_numT (Zc : Tm) (l : Nat) : rho Zc (numT l) = numT l := rho_noZ Zc (occ_numT l)

/-! ## The letter count after `x 0 := Zc` -/

/-- The marker atom `x 3`. -/
def isM : Nat → Bool := fun i => i == 3

theorem occ_numT_M : ∀ k : Nat, occ isM (numT k) = true
  | 0 => rfl
  | k + 1 => by simp [numT, Lt, Jt, occ, occ_numT_M k]

theorem ne_numT {f : Tm} (h : occ isM f = false) (k : Nat) : f ≠ numT k := by
  rintro rfl; rw [occ_numT_M] at h; cases h

theorem ne_jt {f : Tm} (h : occ isM f = false) (k : Nat) : f ≠ Jt .S (numT k) := by
  rintro rfl; simp [Jt, occ, occ_numT_M k] at h

theorem occ_vfree_M : ∀ {t : Tm}, vfree t = true → occ isM t = false
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h
    simp [occ, occ_vfree_M h.1, occ_vfree_M h.2]
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, h => by cases h

theorem rs_eq_app {Zc : Tm} {l : Nat} {a p q : Tm} (h : rho Zc (sub l a) = p ⋆ q) :
    (∃ a1 a2, a = a1 ⋆ a2 ∧ rho Zc (sub l a1) = p ∧ rho Zc (sub l a2) = q) ∨ (a = .x 2 ∧ numT l = p ⋆ q) ∨
      (a = .x 0 ∧ Zc = p ⋆ q) := by
  match a, h with
  | .app a1 a2, h =>
    simp only [sub, rho, Tm.app.injEq] at h
    exact .inl ⟨a1, a2, rfl, h.1, h.2⟩
  | .x 2, h =>
    have h' : rho Zc (numT l) = p ⋆ q := h
    rw [rho_numT] at h'
    exact .inr (.inl ⟨rfl, h'⟩)
  | .x 0, h => exact .inr (.inr ⟨rfl, h⟩)
  | .x 1, h => simp [sub, rho] at h
  | .x (_ + 3), h => simp [sub, rho] at h
  | .S, h => simp [sub, rho] at h
  | .K, h => simp [sub, rho] at h
  | .I, h => simp [sub, rho] at h

theorem rs_jt {Zc : Tm} (hZ : occ isM Zc = false) {l k : Nat} {a : Tm} (h : rho Zc (sub l a) = Jt .S (numT k)) :
    ∃ a2, rho Zc (sub l a2) = numT k := by
  rcases rs_eq_app h with ⟨a1, a2, -, -, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact ⟨a2, h2⟩
  · obtain ⟨l', -, hp⟩ := numT_app h2
    simp at hp
  · exact absurd h2 (ne_jt hZ k)

/-- No image is a SHORTER number than `e_l`. -/
theorem rs_ne_lt {Zc : Tm} (hZ : occ isM Zc = false) : ∀ (k : Nat) {l : Nat}, k < l → ∀ w : Tm,
    rho Zc (sub l w) ≠ numT k
  | 0, l, hk, w => by
    intro h
    match w, h with
    | .x 0, h => exact ne_numT hZ 0 h
    | .x 1, h => simp [sub, rho, numT, Pb] at h
    | .x 2, h =>
      have h' : rho Zc (numT l) = numT 0 := h
      rw [rho_numT] at h'
      cases l with
      | zero => exact absurd hk (Nat.lt_irrefl 0)
      | succ l' => simp [numT, Pb, Lt] at h'
    | .x (i + 3), h => simp [sub, rho, numT, Pb] at h
    | .app _ _, h => simp [sub, rho, numT, Pb] at h
    | .S, h => simp [sub, rho, numT, Pb] at h
    | .K, h => simp [sub, rho, numT, Pb] at h
    | .I, h => simp [sub, rho, numT, Pb] at h
  | k + 1, l, hk, w => by
    intro h
    have h' : rho Zc (sub l w) = .S ⋆ Jt .S (numT k) := h
    rcases rs_eq_app h' with ⟨a1, a2, -, -, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · obtain ⟨b2, hb⟩ := rs_jt hZ h2
      exact rs_ne_lt hZ k (Nat.lt_of_succ_lt hk) b2 hb
    · have : l = k + 1 := numT_inj (h2.trans rfl)
      subst this; exact Nat.lt_irrefl _ hk
    · exact ne_numT hZ (k + 1) h2

/-- A term that is not `N`-headed has no image `e_l`. -/
theorem rs_ne_num {Zc : Tm} (hZ : occ isM Zc = false) {l : Nat} : ∀ {a : Tm}, thd a ≠ .x 2 →
    rho Zc (sub l a) ≠ numT l := by
  intro a ha h
  cases l with
  | zero =>
    match a, h with
    | .x 0, h => exact ne_numT hZ 0 h
    | .x 1, h => simp [sub, rho, numT, Pb] at h
    | .x 2, _ => exact ha rfl
    | .x (i + 3), h => simp [sub, rho, numT, Pb] at h
    | .app _ _, h => simp [sub, rho, numT, Pb] at h
    | .S, h => simp [sub, rho, numT, Pb] at h
    | .K, h => simp [sub, rho, numT, Pb] at h
    | .I, h => simp [sub, rho, numT, Pb] at h
  | succ l' =>
    have h' : rho Zc (sub (l' + 1) a) = .S ⋆ Jt .S (numT l') := h
    rcases rs_eq_app h' with ⟨a1, a2, -, -, h2⟩ | ⟨rfl, -⟩ | ⟨-, h2⟩
    · obtain ⟨b2, hb⟩ := rs_jt hZ h2
      exact rs_ne_lt hZ l' (Nat.lt_succ_self l') b2 hb
    · exact ha rfl
    · exact ne_numT hZ (l' + 1) h2

/-- **The letter count after `x 0 := Zc`.** The image of a non-`N`-headed term is not forbidden. -/
theorem notbadZ {Zc : Tm} (hZ : occ isM Zc = false) {l : Nat} {a : Tm} (ha : thd a ≠ .x 2) :
    bad l (rho Zc (sub l a)) = false := by
  have h1 := rs_ne_num hZ (l := l) ha
  unfold bad
  cases hs : rho Zc (sub l a) with
  | app f g =>
    rw [hs] at h1
    have h3 : f ≠ numT l := by
      rcases rs_eq_app hs with ⟨a1, a2, rfl, hf, -⟩ | ⟨rfl, -⟩ | ⟨-, h2⟩
      · rw [← hf]; exact rs_ne_num hZ (l := l) (a := a1) ha
      · exact absurd rfl ha
      · subst h2; exact ne_numT (occ_app_l isM hZ) l
    simp [h1, h3]
  | x i => rw [hs] at h1; simp [h1]
  | S => rw [hs] at h1; simp [h1]
  | K => rw [hs] at h1; simp [h1]
  | I => rw [hs] at h1; simp [h1]

/-! ## NoDec3's simulation, for any forbidden set that satisfies the letter count -/

/-- The letter count for a forbidden set `bd`: images of non-`N`-headed terms are not forbidden. -/
def HNB (l : Nat) (bd : Tm → Bool) : Prop := ∀ a, thd a ≠ .x 2 → bd (sub l a) = false

/-- The forbidden set read after `x 0 := Zc`. -/
def badZ (l : Nat) (Zc : Tm) (w : Tm) : Bool := bad l (rho Zc w)

theorem hnb_Z {l : Nat} {Zc : Tm} (hZ : occ isM Zc = false) : HNB l (badZ l Zc) :=
  fun _ ha => notbadZ hZ ha

theorem gB_subP {l : Nat} {bd : Tm → Bool} (hnb : HNB l bd) : ∀ {w : Tm}, gB w = true → gBp bd (sub l w) = true
  | .x 0, h => by simp [gB] at h
  | .x 1, _ => rfl
  | .x 2, _ => gBp_noZ bd (occ_numT l)
  | .x (_ + 3), _ => by simp [sub, gBp]
  | .app f a, h => by
    by_cases hf : f = .x 0
    · subst hf
      simp only [gB, if_true] at h
      have ha : thd a ≠ .x 2 := by intro h2; simp [h2] at h
      show gBp bd (.x 0 ⋆ sub l a) = true
      simp [gBp, hnb a ha]
    · by_cases hz : thd f = .x 0
      · rw [gB_app_Zh hz hf] at h
        show gBp bd (sub l f ⋆ sub l a) = true
        rw [gBp_app_Zh bd (thd_sub_x0 l hz) (sub_ne_x0 l hf)]
        exact gB_subP hnb h
      · rw [gB_app_nonZ hz] at h
        simp only [Bool.and_eq_true] at h
        show gBp bd (sub l f ⋆ sub l a) = true
        rw [gBp_app_nonZ bd (thd_sub_ne l hz), gB_subP hnb h.1, gB_subP hnb h.2]; rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl

def GoodP (bd : Tm → Bool) (r : Tm) : Prop := thd r = .x 0 → ∀ w, (targs r)[0]? = some w → bd w = false

def SimP (l : Nat) (bd : Tm → Bool) (r : Tm) : Prop :=
  (∃ u, r = sub l u ∧ Full u ∧ thdS u = true) ∨ gBp bd r = true ∨ (thdS r = false ∧ GoodP bd r)

theorem simP_step {l : Nat} {bd : Tm → Bool} (hnb : HNB l bd) {r r₁ : Tm} (hS : SimP l bd r)
    (hs : thdS r = true) (h : tstep r = some r₁) : SimP l bd r₁ := by
  rcases hS with ⟨u, rfl, hF, hsu⟩ | hg | ⟨hs', -⟩
  · rw [tstep_sub l hsu] at h
    cases h1 : tstep u with
    | none => rw [h1] at h; cases h
    | some u₁ =>
      rw [h1] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨a, b, c, R, hu⟩ := step_three hsu h1
      obtain ⟨hth, -⟩ := step_items hsu hu h1
      cases hs1 : thdS u₁ with
      | true => exact .inl ⟨u₁, rfl, full_step hF hsu h1 hs1, hs1⟩
      | false =>
        obtain ⟨hJ, ho, -⟩ := hF
        have hna := thd_not_app u₁
        have hnS : thd u₁ ≠ .S := fun h' => by rw [thdS_of h'] at hs1; cases hs1
        have hsub := thd_sub l u₁
        generalize hg : thd u₁ = g at hth hna hnS hsub
        match g, hth, hna, hnS, hsub with
        | .x 0, hth, _, _, _ =>
          right; right
          rw [sub_Zh hg]
          refine ⟨thdS_ton_x 0 _, fun _ w hw => ?_⟩
          rw [targs_ton] at hw
          simp only [targs, List.nil_append, List.getElem?_map] at hw
          cases hw0 : (targs u₁)[0]? with
          | none => rw [hw0] at hw; cases hw
          | some w0 =>
            rw [hw0] at hw; simp only [Option.map_some, Option.some.injEq] at hw; subst hw
            exact hnb _ (J_final hsu hu h1 hth.symm hJ w0 hw0)
        | .x (i + 1), hth, _, _, _ =>
          right; left
          have hPa : occ isP a = true := occ_thd isP hth.symm rfl
          have hgu : gB u = true := hJ.elim (fun hI => whole_good hsu hu hPa hI ho) id
          exact gB_subP hnb (gB_step hsu h1 hgu)
        | .K, _, _, _, hsub =>
          right; right
          have hK : thd (sub l u₁) = .K := hsub
          refine ⟨stop_of_thd (by rw [hK]; intro h'; cases h'), fun hz => ?_⟩
          rw [hK] at hz; cases hz
        | .I, _, _, _, hsub =>
          right; right
          have hI : thd (sub l u₁) = .I := hsub
          refine ⟨stop_of_thd (by rw [hI]; intro h'; cases h'), fun hz => ?_⟩
          rw [hI] at hz; cases hz
        | .S, _, _, hnS, _ => exact absurd rfl hnS
        | .app p q, _, hna, _, _ => exact absurd rfl (hna p q)
  · exact .inr (.inl (gBp_step bd hs h hg))
  · rw [hs] at hs'; cases hs'

theorem simP_run {l : Nat} {bd : Tm → Bool} (hnb : HNB l bd) : ∀ (m : Nat) {r v : Tm}, SimP l bd r →
    trun m r = some v → SimP l bd v
  | 0, r, v, hS, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hS
  | m + 1, r, v, hS, h => by
    cases hs : thdS r with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep r with
      | none => simp [trun, hs, h1] at h
      | some r₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact simP_run hnb m (simP_step hnb hS hs h1) h

theorem simP_good {l : Nat} {bd : Tm → Bool} {r : Tm} (hS : SimP l bd r) : GoodP bd r := by
  rcases hS with ⟨u, rfl, -, hsu⟩ | hg | ⟨-, hG⟩
  · intro hz; rw [thd_S (thdS_sub l hsu)] at hz; cases hz
  · intro hz w hw
    obtain ⟨w', rest, h1, h2⟩ := gBp_first bd _ hz hg
    rw [h1] at hw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h2
  · exact hG

theorem simP_start {l : Nat} {bd : Tm → Bool} {u : Tm} (hF : Full u)
    (hh : thd u = .S ∨ thd u = .K ∨ thd u = .I) : SimP l bd (sub l u) := by
  rcases hh with hS | hK | hI
  · exact .inl ⟨u, rfl, hF, thdS_of hS⟩
  · have : thd (sub l u) = .K := by rw [thd_sub, hK]; rfl
    exact .inr (.inr ⟨stop_of_thd (by rw [this]; intro h; cases h), fun hz => by rw [this] at hz; cases hz⟩)
  · have : thd (sub l u) = .I := by rw [thd_sub, hI]; rfl
    exact .inr (.inr ⟨stop_of_thd (by rw [this]; intro h; cases h), fun hz => by rw [this] at hz; cases hz⟩)

/-! ## The generic run never makes a bare `Z` -/

theorem tstep_app : ∀ {t t₁ : Tm}, tstep t = some t₁ → ∃ f a, t₁ = f ⋆ a
  | .app f a, t₁, h => by
    simp only [tstep] at h
    split at h
    · cases h; exact ⟨_, _, rfl⟩
    · split at h
      · cases h; exact ⟨_, _, rfl⟩
      · cases h
  | .S, _, h => by simp [tstep] at h
  | .K, _, h => by simp [tstep] at h
  | .I, _, h => by simp [tstep] at h
  | .x _, _, h => by simp [tstep] at h

theorem trun_ne_x0 : ∀ (m : Nat) {t v : Tm}, t ≠ .x 0 → trun m t = some v → v ≠ .x 0
  | 0, t, v, ht, h => by simp only [trun, Option.some.injEq] at h; subst h; exact ht
  | m + 1, t, v, _, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨f, a, rfl⟩ := tstep_app h1
        exact trun_ne_x0 m (by intro h'; cases h') h

/-! ## The theorems -/

/-- **Generic form, trailing items.** If the generic run of `t Z e_{l+1} (sub l r₁) …` stops at `Z` with first
argument `w`, then `w` with `x 0 := Zc` is neither `e_l` nor `e_l A`, for every `Zc` without the marker. -/
theorem generic_badZ_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) (l : Nat)
    {Zc : Tm} (hZ : occ isM Zc = false) {m : Nat} {v w : Tm}
    (h : trun m (ton t (Z :: numT (l + 1) :: rs.map (sub l))) = some v) (hz : thd v = .x 0)
    (hw : (targs v)[0]? = some w) : bad l (rho Zc w) = false := by
  have hS : SimP l (badZ l Zc) (ton t (Z :: numT (l + 1) :: rs.map (sub l))) := by
    rw [← sub_start ht l rs]
    exact simP_start (start_full_r ht hr) (by rw [thd_ton]; exact thd_vfree' ht)
  exact simP_good (simP_run (hnb_Z hZ) m hS h) hz w hw

/-- The generic `Z`-head has a first argument. -/
theorem generic_args {t : Tm} (ht : vfree t = true) {rs : List Tm} {m : Nat} {v : Tm}
    (hv : trun m (ton t rs) = some v)
    (hz : thd v = .x 0) : ∃ w rest, targs v = w :: rest := by
  have h0 : ton t rs ≠ .x 0 := by
    intro h'
    have := congrArg thd h'
    rw [thd_ton] at this
    rcases thd_vfree' ht with h1 | h1 | h1 <;> rw [h1] at this <;> cases this
  have hv0 := trun_ne_x0 m h0 hv
  cases hl : targs v with
  | nil =>
    exact absurd (by rw [eq_ton v, hz, hl]; rfl) hv0
  | cons w rest => exact ⟨w, rest, rfl⟩

/-- **NO ONE-LETTER DECREMENT WITH A CONCRETE CONTINUATION, ANY `Zc` WITHOUT THE MARKER, TRAILING ITEMS.** -/
theorem concrete_no_dec_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) (l : Nat)
    {Zc : Tm} (hZ : occ isM Zc = false) {m : Nat} {v : Tm}
    (h : trun m (ton t (Z :: numT (l + 1) :: rs.map (sub l))) = some v) (hz : thd v = .x 0) :
    ∃ w rest, trun m (ton t (Zc :: numT (l + 1) :: (rs.map (sub l)).map (rho Zc))) = some (ton Zc (w :: rest)) ∧
      w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  obtain ⟨w0, rest0, hv⟩ := generic_args ht h hz
  have hb := generic_badZ_trail ht hr l hZ h hz (by rw [hv]; rfl)
  refine ⟨rho Zc w0, rest0.map (rho Zc), ?_, bad_false hb⟩
  have h1 := trun_rho Zc m h
  rw [rho_ton, rho_vfree Zc ht] at h1
  simp only [List.map_cons, rho_numT] at h1
  have hZc : rho Zc Z = Zc := rfl
  rw [hZc] at h1
  rw [h1, eq_ton v, hz, hv, rho_ton]
  rfl

/-- **NO ONE-LETTER DECREMENT WITH A CONCRETE CONTINUATION (any term without the marker).** For closed `t`, every
`l`, and every `Zc` in which the marker `x 3` does not occur: if the generic run of `t Z e_{l+1}` brings `Z` to the
head at step `m`, the concrete run of `t Zc e_{l+1}` reaches `Zc w r₁ … r_k` in exactly `m` head steps, and `w` is
neither `e_l` nor `e_l A`. -/
theorem concrete_no_dec_noP {t : Tm} (ht : vfree t = true) (l : Nat) {Zc : Tm} (hZ : occ isM Zc = false)
    {m : Nat} {v : Tm} (h : trun m (ton t [Z, numT (l + 1)]) = some v) (hz : thd v = .x 0) :
    ∃ w rest, trun m (ton t [Zc, numT (l + 1)]) = some (ton Zc (w :: rest)) ∧
      w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A :=
  concrete_no_dec_trail (rs := []) ht (by simp) l hZ h hz

/-- **NO ONE-LETTER DECREMENT WITH A CONCRETE CLOSED CONTINUATION.** For every closed `t`, every closed `Zc`
(`S`, `K`, `I`; e.g. the loop rest `c X s` with `c`, `X`, `s` closed) and every `l`: if the generic run of
`t Z e_{l+1}` brings `Z` to the head at step `m` (its first non-`S` head), then the concrete run of
`t Zc e_{l+1}` reaches `Zc w r₁ … r_k` in exactly `m` head steps (the first time the continuation is at the head:
`concrete_before`), and `w` is neither `e_l` nor `e_l A`. -/
theorem concrete_no_dec {t : Tm} (ht : vfree t = true) (l : Nat) {Zc : Tm} (hZ : vfree Zc = true)
    {m : Nat} {v : Tm} (h : trun m (ton t [Z, numT (l + 1)]) = some v) (hz : thd v = .x 0) :
    ∃ w rest, trun m (ton t [Zc, numT (l + 1)]) = some (ton Zc (w :: rest)) ∧
      w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A :=
  concrete_no_dec_noP ht l (occ_vfree_M hZ) h hz

/-- Closed trailing items. -/
theorem concrete_no_dec_closed_trail {t : Tm} (ht : vfree t = true) {rs : List Tm}
    (hr : ∀ r ∈ rs, vfree r = true) (l : Nat) {Zc : Tm} (hZ : vfree Zc = true) {m : Nat} {v : Tm}
    (h : trun m (ton t (Z :: numT (l + 1) :: rs)) = some v) (hz : thd v = .x 0) :
    ∃ w rest, trun m (ton t (Zc :: numT (l + 1) :: rs)) = some (ton Zc (w :: rest)) ∧
      w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  have hmap : rs.map (sub l) = rs := by
    conv => rhs; rw [← List.map_id rs]
    exact List.map_congr_left (fun r hm => sub_vfree l (hr r hm))
  have hmap2 : rs.map (rho Zc) = rs := by
    conv => rhs; rw [← List.map_id rs]
    exact List.map_congr_left (fun r hm => rho_vfree Zc (hr r hm))
  rw [← hmap] at h
  have := concrete_no_dec_trail ht (fun r hm => adm_closed (hr r hm)) l (occ_vfree_M hZ) h hz
  rw [hmap, hmap2] at this
  exact this

/-- **The event is the first hand-over.** Before step `m`, every concrete term is the instance (`x 0 := Zc`) of a
generic term with head `S`: its head is an `S` of the generic term, not the instance of `Z`. -/
theorem concrete_before {t : Tm} (Zc : Tm) {m k : Nat} {u v : Tm} (hk : k < m) (hu : trun k t = some u)
    (hv : trun m t = some v) : thdS u = true ∧ trun k (rho Zc t) = some (rho Zc u) :=
  ⟨trun_mid k hk hu hv, trun_rho Zc k hu⟩

/-- The step count of the event is unique: the generic run stops at its first non-`S` head. -/
theorem event_unique {t : Tm} {m m' : Nat} {v v' : Tm} (h : trun m t = some v) (hz : thd v = .x 0)
    (h' : trun m' t = some v') (hz' : thd v' = .x 0) : m = m' ∧ v = v' := by
  have hs : thdS v = false := stop_of_thd (by rw [hz]; intro h; cases h)
  have hs' : thdS v' = false := stop_of_thd (by rw [hz']; intro h; cases h)
  exact stop_unique h hs h' hs'

/-! ## The hypothesis is met -/

/-- The router `b = S (S S) (S S)` (`ForLoop.b`, closed): the generic run of `b Z e_2` brings `Z` to the head at step 9
(the Wizard's N4 witness), so `concrete_no_dec` applies to it with `m = 9`, `l = 1`. -/
theorem generic_hit_l1 : (trun 9 (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) [Z, numT 2])).map thd = some (.x 0) := by decide

/-- With the concrete closed continuation `Zc = S (S (S S)) S` (`c = S`, `X = S (S S)`, `s = S`) the run of
`b Zc e_2` does not stop at step 9: `Zc` is `S`-headed and goes on reducing. -/
theorem concrete_goes_on_l1 :
    (trun 10 (ton (.S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)) [.S ⋆ (.S ⋆ (.S ⋆ .S)) ⋆ .S, numT 2])).isSome = true := by decide

end NoDec4
