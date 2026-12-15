import Ski.NoDec2
open StallLaw FirstArrival TwinLaw PassengerTouch

/-!
# NoDec3: no one-letter decrement in the real model (codes `c = S`, real numbers on the marker `P`)

The real model of the closed-`s` DEC-BODY question: `Z = x 0` the run-time continuation (an atom), `P = x 3` the
base holding the marker (an atom, `NoDec2.Pb`), and real numbers `e_l = numT l` (`l` letters `Lt S _` on `P`,
code `c = S`, the format `Race.Sk`). The passenger is `e_{l+1} = Lt S e_l`. The run is `StallLaw`'s `S`-only head
run (`trun`; `K`, `I` inert), followed up to the first term whose head is not `S`. That head is `Z`, `P`, or `K`,
`I`. The run goes on through every `c`-head (`c = S`) and every call of a copy of `e_{l+1}`, `e_l`, `e_{l-1}`, ….

* **`real_no_dec`**: for every closed `t` and every `l`, whenever the head run of `t Z e_{l+1}` brings `Z` to the
  head, `Z`'s first argument is neither `e_l` nor `e_l A` (for any `A`). So no closed `t` is a one-letter
  decrement in clause C1's sense (full or half number), for any `l`, and so not for two different `l` either.
  `real_no_dec_trail`: the same with trailing items `σ r₁ … σ r_k`, `rᵢ` admissible (`NoDec2.Adm`). Instances:
  closed items (`real_no_dec_closed_trail`) and fresh atoms `x j`, `j ≥ 4` (`real_no_dec_atom_trail`).

Proof (a simulation). `sub l` is the substitution `c := S`, `N := e_l` (and `x (i+3) ↦ x (i+4)`, keeping the marker
`x 3` out of the image of other atoms). It sends the atom-model start `t Z e` to the real start, and commutes with
every `S`-headed step (`tstep_sub`). The real run is the image of the atom run, which keeps `NoDec.Full`
(`full_step`), until the atom run reaches a non-`S` head:
* `Z` (`x 0`): `NoDec.J_final` gives a first argument that is not `N`-headed. Its image is not `e_l` or `e_l A`
  (`notbad`: the letter-count argument of P2-D1 §3, here proved).
* `c` or `N` (or another `x i`, `i ≥ 1`): the item that came to the head carries the passenger, so `J` and the
  order law make the whole previous term `G`-good (`NoDec.whole_good`). Every `Z` is then absorbed and its first
  argument is not `N`-headed (`gB_step`). The image is `G`-good for the real forbidden set
  (`gB_sub`: `gBp (bad l)`), and `gBp` is preserved by every later real step (`gBp_step`). No bare `Z` is
  ever made again, so every later `Z`-head keeps one of these frozen first arguments (`gBp_first`).
* `K`, `I`: the real run stops there too.
So the routes NoDec left open (G1: past a `c`- or `N`-head) carry no decrement. The reason is that by the time any
letter is called, every `Z` already holds its final first argument.

SCOPE (exact). Closed `t` (`vfree`: `S`, `K`, `I`; `K`, `I` inert under the `S`-only step), start
`t Z e_{l+1}` (no trailing argument) or with trailing items `sub l r`, `r` admissible (no `Z`, not `N`-headed), every
`l ≥ 0`, any head-run length, the `S`-only run up to and including the first non-`S` head. Forbidden first
arguments: exactly `e_l` and `e_l A` (clause C1's two formats).
NOT CLAIMED: anything after the first non-`S` head (in particular after the marker `P` fires); trailing items that
contain `Z`; other number formats (codes other than `S`, a base that is not an atom); the "fires when empty"
clause C2 (a zero test); the T0 ∃(+,|) law; universality either way.
-/

namespace NoDec3

open NoDec NoDec2

local infixl:100 " ⋆ " => Tm.app

/-! ## Z-absorption for an arbitrary forbidden set of first arguments -/

/-- Every `Z` heads a `Z`-spine with at least one argument, whose first argument is not `bad`. -/
def gBp (bad : Tm → Bool) : Tm → Bool
  | .x i => i != 0
  | .app f a => if f = .x 0 then !(bad a) else if thd f = .x 0 then gBp bad f else gBp bad f && gBp bad a
  | _ => true

theorem gBp_app_nonZ (bad : Tm → Bool) {f a : Tm} (h : thd f ≠ .x 0) :
    gBp bad (f ⋆ a) = (gBp bad f && gBp bad a) := by
  have hf : f ≠ .x 0 := by rintro rfl; exact h rfl
  simp [gBp, hf, h]

theorem gBp_app_Zh (bad : Tm → Bool) {f a : Tm} (h : thd f = .x 0) (hf : f ≠ .x 0) :
    gBp bad (f ⋆ a) = gBp bad f := by
  simp [gBp, hf, h]

theorem gBp_ton_nonZ (bad : Tm → Bool) : ∀ (l : List Tm) {h : Tm}, thd h ≠ .x 0 →
    gBp bad (ton h l) = (gBp bad h && l.all (gBp bad))
  | [], h, _ => by simp [ton]
  | x :: l, h, hh => by
    show gBp bad (ton (h ⋆ x) l) = _
    rw [gBp_ton_nonZ bad l (by rw [thd_app]; exact hh), gBp_app_nonZ bad hh]
    simp [Bool.and_assoc]

theorem gBp_ton_Zh (bad : Tm → Bool) : ∀ (l : List Tm) {h : Tm}, thd h = .x 0 → h ≠ .x 0 →
    gBp bad (ton h l) = gBp bad h
  | [], h, _, _ => rfl
  | x :: l, h, hh, hn => by
    show gBp bad (ton (h ⋆ x) l) = _
    rw [gBp_ton_Zh bad l (by rw [thd_app]; exact hh) (by intro h'; cases h'), gBp_app_Zh bad hh hn]

theorem gBp_first (bad : Tm → Bool) : ∀ (u : Tm), thd u = .x 0 → gBp bad u = true →
    ∃ w rest, targs u = w :: rest ∧ bad w = false
  | .x 0, _, h => by simp [gBp] at h
  | .app f a, hu, h => by
    by_cases hf : f = .x 0
    · subst hf; simp [gBp] at h; exact ⟨a, [], rfl, h⟩
    · rw [gBp_app_Zh bad (f := f) (a := a) hu hf] at h
      obtain ⟨w, rest, h1, h2⟩ := gBp_first bad f hu h
      exact ⟨w, rest ++ [a], by simp [targs, h1], h2⟩
  | .S, hu, _ => by cases hu
  | .K, hu, _ => by cases hu
  | .I, hu, _ => by cases hu
  | .x (_ + 1), hu, _ => by cases hu

theorem gBp_items (bad : Tm → Bool) {t : Tm} (hs : thdS t = true) : gBp bad t = (targs t).all (gBp bad) := by
  conv => lhs; rw [eq_tonS hs]
  rw [gBp_ton_nonZ bad _ (by intro h; cases h)]; rfl

/-- **Z-absorption law, one step, any forbidden set.** -/
theorem gBp_step (bad : Tm → Bool) {t t₁ : Tm} (hs : thdS t = true) (h : tstep t = some t₁)
    (hg : gBp bad t = true) : gBp bad t₁ = true := by
  obtain ⟨a, b, c, R, ht⟩ := step_three hs h
  rw [step_eq hs ht h]
  rw [gBp_items bad hs, ht] at hg
  simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨ha, hb, hc, hR⟩ := hg
  by_cases hza : thd a = .x 0
  · have han : a ≠ .x 0 := by rintro rfl; simp [gBp] at ha
    rw [gBp_ton_Zh bad _ hza han]; exact ha
  · rw [gBp_ton_nonZ bad _ hza]
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
    refine ⟨ha, hc, ?_, hR⟩
    by_cases hzb : thd b = .x 0
    · have hbn : b ≠ .x 0 := by rintro rfl; simp [gBp] at hb
      rw [gBp_app_Zh bad hzb hbn]; exact hb
    · rw [gBp_app_nonZ bad hzb]; simp [hb, hc]

theorem gBp_noZ (bad : Tm → Bool) : ∀ {x : Tm}, occ isZ x = false → gBp bad x = true
  | .app f a, h => by
    have h1 : occ isZ f = false := occ_app_l isZ h
    have h2 : occ isZ a = false := occ_app_r isZ h
    have hf : thd f ≠ .x 0 := fun h' => by rw [occ_x0 h'] at h1; exact Bool.noConfusion h1
    rw [gBp_app_nonZ bad hf, gBp_noZ bad h1, gBp_noZ bad h2]; rfl
  | .x 0, h => absurd h (by decide)
  | .x (_ + 1), _ => rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl

/-! ## The substitution `c := S`, `N := e_l` -/

/-- `x 0 ↦ Z`, `c = x 1 ↦ S`, `N = x 2 ↦ e_l`, `x (i+3) ↦ x (i+4)` (so the marker `x 3` is only reached through
`e_l`). -/
def sub (l : Nat) : Tm → Tm
  | .x 0 => .x 0
  | .x 1 => .S
  | .x 2 => numT l
  | .x (i + 3) => .x (i + 4)
  | .app f a => sub l f ⋆ sub l a
  | .S => .S
  | .K => .K
  | .I => .I

theorem thdS_sub (l : Nat) : ∀ {t : Tm}, thdS t = true → thdS (sub l t) = true
  | .S, _ => rfl
  | .app f _, h => thdS_sub l (t := f) h

/-- The substitution commutes with every `S`-headed head step. -/
theorem tstep_sub (l : Nat) : ∀ {t : Tm}, thdS t = true → tstep (sub l t) = (tstep t).map (sub l)
  | .S, _ => rfl
  | .app f a, h => by
    have ih := tstep_sub l (t := f) h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at ih
      simp only [sub, tstep, hf, ih, Option.map_some]
    | none =>
      rw [hf] at ih
      match f, h, hf, ih with
      | .S, _, _, _ => rfl
      | .app .S b, _, _, _ => rfl
      | .app (.app .S c) b, _, _, _ => rfl
      | .app (.app (.app g p) q) b, h, hf, ih =>
        simp only [sub] at ih ⊢
        rw [tstep, ih]
        all_goals (try simp only [Option.map_none])
        all_goals (try rw [tstep, hf])
        all_goals first | rfl | (intro y z hyz; cases hyz)

theorem sub_ton (l : Nat) : ∀ (xs : List Tm) (h : Tm), sub l (ton h xs) = ton (sub l h) (xs.map (sub l))
  | [], _ => rfl
  | a :: xs, h => sub_ton l xs (h ⋆ a)

theorem sub_vfree (l : Nat) : ∀ {t : Tm}, vfree t = true → sub l t = t
  | .app f a, h => by
    simp only [vfree, Bool.and_eq_true] at h
    simp only [sub, sub_vfree l h.1, sub_vfree l h.2]
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, h => by cases h

theorem thd_sub (l : Nat) : ∀ t : Tm, thd (sub l t) = thd (sub l (thd t))
  | .app f _ => thd_sub l f
  | .x 0 => rfl
  | .x 1 => rfl
  | .x 2 => rfl
  | .x (_ + 3) => rfl
  | .S => rfl
  | .K => rfl
  | .I => rfl

theorem thd_not_app : ∀ (t p q : Tm), thd t ≠ p ⋆ q
  | .app f _, p, q => thd_not_app f p q
  | .x _, _, _ => by intro h; cases h
  | .S, _, _ => by intro h; cases h
  | .K, _, _ => by intro h; cases h
  | .I, _, _ => by intro h; cases h

theorem thdS_iff {t : Tm} : thdS t = true ↔ thd t = .S := ⟨thd_S, thdS_of⟩

theorem occ_numT : ∀ l : Nat, occ isZ (numT l) = false
  | 0 => rfl
  | l + 1 => by simp [numT, Lt, Jt, occ, occ_numT l]

/-! ## The letter count: images of non-`N`-headed terms are not `e_l`, `e_l A` -/

theorem numT_inj : ∀ {a b : Nat}, numT a = numT b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [numT, Pb, Lt] at h
  | _ + 1, 0, h => by simp [numT, Pb, Lt] at h
  | a + 1, b + 1, h => by
    simp only [numT, Lt, Jt, Tm.app.injEq, true_and] at h
    rw [numT_inj h]

theorem numT_app {l : Nat} {p q : Tm} (h : numT l = p ⋆ q) : ∃ l', l = l' + 1 ∧ p = .S := by
  cases l with
  | zero => simp [numT, Pb] at h
  | succ l' =>
    simp only [numT, Lt, Tm.app.injEq] at h
    exact ⟨l', rfl, h.1.symm⟩

theorem sub_eq_app {l : Nat} {a p q : Tm} (h : sub l a = p ⋆ q) :
    (∃ a1 a2, a = a1 ⋆ a2 ∧ sub l a1 = p ∧ sub l a2 = q) ∨ (a = .x 2 ∧ numT l = p ⋆ q) := by
  match a, h with
  | .app a1 a2, h =>
    simp only [sub, Tm.app.injEq] at h
    exact .inl ⟨a1, a2, rfl, h.1, h.2⟩
  | .x 2, h => exact .inr ⟨rfl, h⟩
  | .x 0, h => simp [sub] at h
  | .x 1, h => simp [sub] at h
  | .x (_ + 3), h => simp [sub] at h
  | .S, h => simp [sub] at h
  | .K, h => simp [sub] at h
  | .I, h => simp [sub] at h

/-- The image of a `J`-node `S (S S S) n` (code `S`): its argument comes from an argument. -/
theorem sub_jt {l k : Nat} {a : Tm} (h : sub l a = Jt .S (numT k)) : ∃ a2, sub l a2 = numT k := by
  rcases sub_eq_app h with ⟨a1, a2, -, -, h2⟩ | ⟨-, h2⟩
  · exact ⟨a2, h2⟩
  · obtain ⟨l', -, hp⟩ := numT_app h2
    simp at hp

/-- No image is a SHORTER number than `e_l`. -/
theorem sub_ne_lt : ∀ (k : Nat) {l : Nat}, k < l → ∀ w : Tm, sub l w ≠ numT k
  | 0, l, hk, w => by
    intro h
    match w, h with
    | .x 0, h => simp [sub, numT, Pb] at h
    | .x 1, h => simp [sub, numT, Pb] at h
    | .x 2, h =>
      cases l with
      | zero => exact absurd hk (Nat.lt_irrefl 0)
      | succ l' => simp [sub, numT, Pb, Lt] at h
    | .x (i + 3), h => simp [sub, numT, Pb] at h
    | .app _ _, h => simp [sub, numT, Pb] at h
    | .S, h => simp [sub, numT, Pb] at h
    | .K, h => simp [sub, numT, Pb] at h
    | .I, h => simp [sub, numT, Pb] at h
  | k + 1, l, hk, w => by
    intro h
    have h' : sub l w = .S ⋆ Jt .S (numT k) := h
    rcases sub_eq_app h' with ⟨a1, a2, -, -, h2⟩ | ⟨-, h2⟩
    · obtain ⟨b2, hb⟩ := sub_jt h2
      exact sub_ne_lt k (Nat.lt_of_succ_lt hk) b2 hb
    · have : l = k + 1 := numT_inj (h2.trans rfl)
      subst this; exact Nat.lt_irrefl _ hk

/-- A term that is not `N`-headed has no image `e_l`. -/
theorem sub_ne_num {l : Nat} : ∀ {a : Tm}, thd a ≠ .x 2 → sub l a ≠ numT l := by
  intro a ha h
  cases l with
  | zero =>
    match a, h with
    | .x 0, h => simp [sub, numT, Pb] at h
    | .x 1, h => simp [sub, numT, Pb] at h
    | .x 2, _ => exact ha rfl
    | .x (i + 3), h => simp [sub, numT, Pb] at h
    | .app _ _, h => simp [sub, numT, Pb] at h
    | .S, h => simp [sub, numT, Pb] at h
    | .K, h => simp [sub, numT, Pb] at h
    | .I, h => simp [sub, numT, Pb] at h
  | succ l' =>
    have h' : sub (l' + 1) a = .S ⋆ Jt .S (numT l') := h
    rcases sub_eq_app h' with ⟨a1, a2, -, -, h2⟩ | ⟨rfl, -⟩
    · obtain ⟨b2, hb⟩ := sub_jt h2
      exact sub_ne_lt l' (Nat.lt_succ_self l') b2 hb
    · exact ha rfl

/-- The real forbidden first arguments: `e_l` and `e_l A` (clause C1, full and half number). -/
def bad (l : Nat) (w : Tm) : Bool :=
  (w == numT l) || (match w with
    | .app f _ => f == numT l
    | _ => false)

theorem bad_false {l : Nat} {w : Tm} (h : bad l w = false) : w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  unfold bad at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  refine ⟨h.1, ?_⟩
  rintro A rfl
  simp at h

/-- **The letter count.** The image of a non-`N`-headed term is not forbidden. -/
theorem notbad {l : Nat} {a : Tm} (ha : thd a ≠ .x 2) : bad l (sub l a) = false := by
  have h1 := sub_ne_num (l := l) ha
  unfold bad
  cases hs : sub l a with
  | app f g =>
    rw [hs] at h1
    have h3 : f ≠ numT l := by
      rcases sub_eq_app hs with ⟨a1, a2, rfl, hf, -⟩ | ⟨rfl, -⟩
      · rw [← hf]; exact sub_ne_num (l := l) (a := a1) ha
      · exact absurd rfl ha
    simp [h1, h3]
  | x i => rw [hs] at h1; simp [h1]
  | S => rw [hs] at h1; simp [h1]
  | K => rw [hs] at h1; simp [h1]
  | I => rw [hs] at h1; simp [h1]

theorem sub_ne_x0 (l : Nat) : ∀ {f : Tm}, f ≠ .x 0 → sub l f ≠ .x 0
  | .x 0, h => absurd rfl h
  | .x 1, _ => by simp [sub]
  | .x 2, _ => by cases l <;> simp [sub, numT, Pb, Lt]
  | .x (_ + 3), _ => by simp [sub]
  | .app _ _, _ => by simp [sub]
  | .S, _ => by simp [sub]
  | .K, _ => by simp [sub]
  | .I, _ => by simp [sub]

theorem thd_sub_x0 (l : Nat) {f : Tm} (h : thd f = .x 0) : thd (sub l f) = .x 0 := by
  rw [thd_sub, h]; rfl

theorem thd_sub_ne (l : Nat) {f : Tm} (h : thd f ≠ .x 0) : thd (sub l f) ≠ .x 0 := by
  rw [thd_sub]
  have hna := thd_not_app f
  generalize thd f = g at h hna
  match g, h, hna with
  | .x 0, h, _ => exact absurd rfl h
  | .x 1, _, _ => intro h'; cases h'
  | .x 2, _, _ => cases l <;> (intro h'; cases h')
  | .x (_ + 3), _, _ => intro h'; cases h'
  | .app p q, _, hna => exact absurd rfl (hna p q)
  | .S, _, _ => intro h'; cases h'
  | .K, _, _ => intro h'; cases h'
  | .I, _, _ => intro h'; cases h'

/-- **Transfer.** An atom-model `G`-good term has a real image that is `G`-good for the real forbidden set. -/
theorem gB_sub (l : Nat) : ∀ {w : Tm}, gB w = true → gBp (bad l) (sub l w) = true
  | .x 0, h => by simp [gB] at h
  | .x 1, _ => rfl
  | .x 2, _ => gBp_noZ (bad l) (occ_numT l)
  | .x (_ + 3), _ => by simp [sub, gBp]
  | .app f a, h => by
    by_cases hf : f = .x 0
    · subst hf
      simp only [gB, if_true] at h
      have ha : thd a ≠ .x 2 := by intro h2; simp [h2] at h
      show gBp (bad l) (.x 0 ⋆ sub l a) = true
      simp [gBp, notbad (l := l) ha]
    · by_cases hz : thd f = .x 0
      · rw [gB_app_Zh hz hf] at h
        show gBp (bad l) (sub l f ⋆ sub l a) = true
        rw [gBp_app_Zh (bad l) (thd_sub_x0 l hz) (sub_ne_x0 l hf)]
        exact gB_sub l h
      · rw [gB_app_nonZ hz] at h
        simp only [Bool.and_eq_true] at h
        show gBp (bad l) (sub l f ⋆ sub l a) = true
        rw [gBp_app_nonZ (bad l) (thd_sub_ne l hz), gB_sub l h.1, gB_sub l h.2]; rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl

/-! ## The simulation -/

/-- The real `Z`-head, if any, has a first argument that is not forbidden. -/
def Good (l : Nat) (r : Tm) : Prop := thd r = .x 0 → ∀ w, (targs r)[0]? = some w → bad l w = false

/-- The simulation state of a real term: the image of an `S`-headed atom term with `NoDec.Full`; or real
`G`-good (every `Z` absorbed, first argument not forbidden); or stopped with a good `Z`-head (if any). -/
def Sim (l : Nat) (r : Tm) : Prop :=
  (∃ u, r = sub l u ∧ Full u ∧ thdS u = true) ∨ gBp (bad l) r = true ∨ (thdS r = false ∧ Good l r)

theorem occ_thd (P : Nat → Bool) : ∀ {x : Tm} {i : Nat}, thd x = .x i → P i = true → occ P x = true
  | .app f _, _, h, hp => by simp [occ, occ_thd P (x := f) h hp]
  | .x _, _, h, hp => by cases h; exact hp
  | .S, _, h, _ => by cases h
  | .K, _, h, _ => by cases h
  | .I, _, h, _ => by cases h

theorem sub_Zh {l : Nat} {u : Tm} (h : thd u = .x 0) : sub l u = ton (.x 0) ((targs u).map (sub l)) := by
  conv => lhs; rw [eq_ton u, h]
  rw [sub_ton]; rfl

theorem stop_of_thd {r : Tm} (h : thd r ≠ .S) : thdS r = false := by
  cases hs : thdS r with
  | false => rfl
  | true => exact absurd (thd_S hs) h

/-- One real step preserves `Sim`. -/
theorem sim_step {l : Nat} {r r₁ : Tm} (hS : Sim l r) (hs : thdS r = true) (h : tstep r = some r₁) :
    Sim l r₁ := by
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
          -- `Z` comes to the head: `NoDec.J_final`
          right; right
          rw [sub_Zh hg]
          refine ⟨thdS_ton_x 0 _, fun _ w hw => ?_⟩
          rw [targs_ton] at hw
          simp only [targs, List.nil_append, List.getElem?_map] at hw
          cases hw0 : (targs u₁)[0]? with
          | none => rw [hw0] at hw; cases hw
          | some w0 =>
            rw [hw0] at hw; simp only [Option.map_some, Option.some.injEq] at hw; subst hw
            exact notbad (J_final hsu hu h1 hth.symm hJ w0 hw0)
        | .x (i + 1), hth, _, _, _ =>
          -- a `c`- or `N`-head: the whole previous term is `G`-good
          right; left
          have hPa : occ isP a = true := occ_thd isP hth.symm rfl
          have hgu : gB u = true := hJ.elim (fun hI => whole_good hsu hu hPa hI ho) id
          exact gB_sub l (gB_step hsu h1 hgu)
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
  · exact .inr (.inl (gBp_step (bad l) hs h hg))
  · rw [hs] at hs'; cases hs'

theorem sim_run {l : Nat} : ∀ (m : Nat) {r v : Tm}, Sim l r → trun m r = some v → Sim l v
  | 0, r, v, hS, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hS
  | m + 1, r, v, hS, h => by
    cases hs : thdS r with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep r with
      | none => simp [trun, hs, h1] at h
      | some r₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact sim_run m (sim_step hS hs h1) h

theorem sim_good {l : Nat} {r : Tm} (hS : Sim l r) : Good l r := by
  rcases hS with ⟨u, rfl, -, hsu⟩ | hg | ⟨-, hG⟩
  · intro hz; rw [thd_S (thdS_sub l hsu)] at hz; cases hz
  · intro hz w hw
    obtain ⟨w', rest, h1, h2⟩ := gBp_first (bad l) _ hz hg
    rw [h1] at hw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact h2
  · exact hG

theorem thd_vfree' : ∀ {t : Tm}, vfree t = true → thd t = .S ∨ thd t = .K ∨ thd t = .I
  | .app f _, h => by simp only [vfree, Bool.and_eq_true] at h; exact thd_vfree' (t := f) h.1
  | .x _, h => by cases h
  | .S, _ => .inl rfl
  | .K, _ => .inr (.inl rfl)
  | .I, _ => .inr (.inr rfl)

theorem sim_start {l : Nat} {u : Tm} (hF : Full u) (hh : thd u = .S ∨ thd u = .K ∨ thd u = .I) :
    Sim l (sub l u) := by
  rcases hh with hS | hK | hI
  · exact .inl ⟨u, rfl, hF, thdS_of hS⟩
  · have : thd (sub l u) = .K := by rw [thd_sub, hK]; rfl
    exact .inr (.inr ⟨stop_of_thd (by rw [this]; intro h; cases h), fun hz => by rw [this] at hz; cases hz⟩)
  · have : thd (sub l u) = .I := by rw [thd_sub, hI]; rfl
    exact .inr (.inr ⟨stop_of_thd (by rw [this]; intro h; cases h), fun hz => by rw [this] at hz; cases hz⟩)

/-- The image of the atom start `t Z e r…` is the real start `t Z e_{l+1} (sub r)…`. -/
theorem sub_start {t : Tm} (ht : vfree t = true) (l : Nat) (rs : List Tm) :
    sub l (ton t (Z :: e :: rs)) = ton t (Z :: numT (l + 1) :: rs.map (sub l)) := by
  rw [sub_ton, sub_vfree l ht]; rfl

/-! ## The theorems -/

/-- **NO ONE-LETTER DECREMENT IN THE REAL MODEL, WITH TRAILING ITEMS.**  For closed `t`, every `l`, and trailing
items `sub l r` with `r` admissible (no `Z`, not `N`-headed): whenever the head run of
`t Z e_{l+1} (sub l r₁) … (sub l r_k)` brings `Z` to the head, `Z`'s first argument is neither `e_l` nor
`e_l A`. -/
theorem real_no_dec_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, Adm r) (l : Nat)
    {m : Nat} {v w : Tm} (h : trun m (ton t (Z :: numT (l + 1) :: rs.map (sub l))) = some v)
    (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) : w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  have hS : Sim l (ton t (Z :: numT (l + 1) :: rs.map (sub l))) := by
    rw [← sub_start ht l rs]
    exact sim_start (start_full_r ht hr) (by rw [thd_ton]; exact thd_vfree' ht)
  exact bad_false (sim_good (sim_run m hS h) hz w hw)

/-- **NO ONE-LETTER DECREMENT IN THE REAL MODEL.**  For every closed `t` and every `l`, whenever the head run of
`t Z e_{l+1}` (code `S`, base the marker atom `P`) brings `Z` to the head, `Z`'s first argument is neither `e_l`
nor `e_l A`. The run is followed through every `c`-head and every letter call, up to the first non-`S` head. -/
theorem real_no_dec {t : Tm} (ht : vfree t = true) (l : Nat) {m : Nat} {v w : Tm}
    (h : trun m (ton t [Z, numT (l + 1)]) = some v) (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) :
    w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A :=
  real_no_dec_trail (rs := []) ht (by simp) l h hz hw

/-- Closed trailing items. -/
theorem real_no_dec_closed_trail {t : Tm} (ht : vfree t = true) {rs : List Tm} (hr : ∀ r ∈ rs, vfree r = true)
    (l : Nat) {m : Nat} {v w : Tm} (h : trun m (ton t (Z :: numT (l + 1) :: rs)) = some v)
    (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) : w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  have hmap : rs.map (sub l) = rs := by
    conv => rhs; rw [← List.map_id rs]
    exact List.map_congr_left (fun r hm => sub_vfree l (hr r hm))
  rw [← hmap] at h
  exact real_no_dec_trail ht (fun r hm => adm_closed (hr r hm)) l h hz hw

/-- Fresh atoms `x j` (`j ≥ 4`, distinct from `Z` and the marker) as trailing items. -/
theorem real_no_dec_atom_trail {t : Tm} (ht : vfree t = true) (js : List Nat) (hj : ∀ j ∈ js, 3 ≤ j) (l : Nat)
    {m : Nat} {v w : Tm} (h : trun m (ton t (Z :: numT (l + 1) :: js.map (fun j => Tm.x (j + 1)))) = some v)
    (hz : thd v = .x 0) (hw : (targs v)[0]? = some w) : w ≠ numT l ∧ ∀ A, w ≠ numT l ⋆ A := by
  have hmap : (js.map Tm.x).map (sub l) = js.map (fun j => Tm.x (j + 1)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, (Nat.sub_add_cancel (hj j hm)).symm⟩
    rfl
  rw [← hmap] at h
  refine real_no_dec_trail ht (rs := js.map Tm.x) ?_ l h hz hw
  intro r hm
  obtain ⟨j, hjm, rfl⟩ := List.mem_map.1 hm
  exact adm_atom (hj j hjm)

/-! ## The forbidden set is met by an open term -/

/-- The open Z-wrap `S (S S S) (S Z) e_{l+1}` of `NoDec.wrap_to_dec` (`Z` inside the term, so not of the form
`t Z e_{l+1}` with `t` closed) brings `Z` to the head at step 13 with a forbidden first argument (`e_l A`), for
`l = 1`. -/
theorem real_wrap_l1 :
    (trun 13 (ton .S [.S ⋆ .S ⋆ .S, .S ⋆ Z, numT 2])).map (fun v => (thd v, bad 1 ((targs v).headD .S))) =
      some (.x 0, true) := by decide

/-- … and for `l = 2`. -/
theorem real_wrap_l2 :
    (trun 13 (ton .S [.S ⋆ .S ⋆ .S, .S ⋆ Z, numT 3])).map (fun v => (thd v, bad 2 ((targs v).headD .S))) =
      some (.x 0, true) := by decide

end NoDec3
