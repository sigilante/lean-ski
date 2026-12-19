import Ski.OuterLists
open Term HnfS

/-!
# Goal Q, kill check (a): a first contact is always argument 0 or 1

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, the asymmetric zero exit; Hobbit's kill checks).

**Proved here.**
* `first_contact_le_one` (EVERY closed `w`, pure `S` or not; every `N`, every `k`): if the open head run of `w` on
  `x 0 … x (N-1)` reaches, after `k` steps, a term whose head is a variable `x i`, then `i ≤ 1`.
  Proof: an invariant of the head run (`Inv`).  Write the term as `S cs Is x2 x3 …` with `cs` closed and the
  items `Is` built from `x 0`, `x 1` only.  The variables `x 2, x 3, …` are never touched before the first
  contact, because the number `kv` of items that contain a variable never drops, starts at 2, and becomes 3
  as soon as an item with a closed head is made; while it is 2 every item has a variable head.
* `no_row_four`: so in `OuterLists.two_contacts` the contact index is `0` or `1`: the first contact of the end
  visitor's program is never entry 4 (`t P₁` / `nn u P₂`), nor 6 or 7.  **Kill check (a) of Goal Q fails**, as a
  law: idea 1 (the row-4 exit as a FIRST contact) is impossible for every `w`.
* `shift_channel_vacuous`: the hypothesis of `ShiftLaw.shift_channel` (a closed `B` whose first contact is
  argument `p + 4`) is never met; that theorem is vacuous.
* `c2_four_args` (check (b), recorded): `nn u P₂ a` hands `a` exactly `y a`, `X₂ a`, `y a (a (y a)) (X₂ a)` and
  `u P₂ a`, in 7 steps.  (b) would pass (`u` and `P₂` are among them); (c) is not stated (extra trailing
  arguments only lengthen the stack of a head run, `Hd.apps`).  Both are moot after (a).

**Not proved.**  Nothing about later contacts (entry 4 may still be reached after the first contact, through a
handed argument or a re-entry of `w`); nothing about `K`, `I` heads beyond "not a variable"; nothing about
universality.
-/

namespace RowFour
open StallLaw (Tm trun tstep thdS ton xs cl)
open ShiftLaw (mx)
open TwoCalls (hd)

local infixl:100 " ⋆ " => Tm.app

/-- The indicator of "contains a variable". -/
def ind (a : Tm) : Nat := if mx a = 0 then 0 else 1
/-- The number of items that contain a variable. -/
def kv : List Tm → Nat
  | [] => 0
  | a :: l => ind a + kv l

/-- The invariant: either the run has stopped at a head that is not `S` and, if it is a variable, it is `x 0` or
`x 1`; or the term is `S cs Is x2 …` with `cs` closed, `Is` over `x 0, x 1`, and enough variable items. -/
def Inv (t : Tm) : Prop :=
  (thdS t = false ∧ ∀ i, hd t = .x i → i ≤ 1) ∨
  ∃ cs Is M, t = ton .S (cs ++ Is ++ xs 2 M) ∧ (∀ c ∈ cs, mx c = 0) ∧ (∀ J ∈ Is, mx J ≤ 2) ∧
    (3 ≤ kv Is ∨ (2 ≤ kv Is ∧ ∀ J ∈ Is, ∃ j, hd J = .x j))

theorem kv_append : ∀ l l' : List Tm, kv (l ++ l') = kv l + kv l'
  | [], _ => by simp only [List.nil_append, kv, Nat.zero_add]
  | a :: l, l' => by simp only [List.cons_append, kv, kv_append l l', Nat.add_assoc]

theorem hd_ton : ∀ (l : List Tm) (h : Tm), hd (ton h l) = hd h
  | [], _ => rfl
  | a :: l, h => (hd_ton l (h ⋆ a)).trans rfl

theorem thdS_ton : ∀ (l : List Tm) (h : Tm), thdS (ton h l) = thdS h
  | [], _ => rfl
  | a :: l, h => (thdS_ton l (h ⋆ a)).trans rfl

theorem hd_mx : ∀ {t : Tm} {i : Nat}, hd t = .x i → i + 1 ≤ mx t
  | .x j, i, h => by cases h; exact Nat.le_refl _
  | .app f _, _, h => Nat.le_trans (hd_mx (t := f) h) (Nat.le_max_left _ _)
  | .S, _, h | .K, _, h | .I, _, h => by cases h

theorem hd_atom : ∀ (t f a : Tm), hd t ≠ .app f a
  | .app g _, f, a => hd_atom g f a
  | .S, _, _ => fun h => by cases h
  | .K, _, _ => fun h => by cases h
  | .I, _, _ => fun h => by cases h
  | .x _, _, _ => fun h => by cases h

theorem thdS_var : ∀ {t : Tm} {i : Nat}, hd t = .x i → thdS t = false
  | .x _, _, _ => rfl
  | .app f _, _, h => thdS_var (t := f) h
  | .S, _, h | .K, _, h | .I, _, h => by cases h

/-- Every item of `h a₁ ⋯ aₘ` is below it in `mx`, and so is `h`. -/
theorem mx_ton : ∀ (l : List Tm) (h : Tm), mx h ≤ mx (ton h l) ∧ ∀ a ∈ l, mx a ≤ mx (ton h l)
  | [], _ => ⟨Nat.le_refl _, fun _ ha => absurd ha List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := mx_ton l (h ⋆ a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 b hb

/-- A closed-headed spine with a variable somewhere has a variable item. -/
theorem kv_pos : ∀ (l : List Tm) (h : Tm), mx h = 0 → mx (ton h l) ≠ 0 → 1 ≤ kv l
  | [], _, h0, hn => absurd h0 hn
  | a :: l, h, h0, hn => by
    by_cases ha : mx a = 0
    · have := kv_pos l (h ⋆ a) (by simp only [mx, h0, ha, Nat.max_self]) hn
      simp only [kv, ind, ha, if_true, Nat.zero_add]; exact this
    · simp only [kv, ind, ha, if_false]; exact Nat.le_add_right _ _

theorem tstep_ton : ∀ (l : List Tm) {X X' : Tm}, tstep X = some X' → tstep (ton X l) = some (ton X' l)
  | [], _, _, h => h
  | a :: l, X, X', h => tstep_ton l (X := X ⋆ a) (X' := X' ⋆ a) (by rw [MultiCounter.tstep_app, h])

theorem s_rule (a b c : Tm) (l : List Tm) : tstep (ton .S (a :: b :: c :: l)) = some (ton (a ⋆ c ⋆ (b ⋆ c)) l) :=
  tstep_ton l rfl

/-- A closed head in front of good items gives the invariant. -/
theorem close_up (X : Tm) (hX : mx X = 0) (cs Is : List Tm) (M : Nat) (hc : ∀ c ∈ cs, mx c = 0)
    (hI : ∀ J ∈ Is, mx J ≤ 2) (hk : 3 ≤ kv Is ∨ (2 ≤ kv Is ∧ ∀ J ∈ Is, ∃ j, hd J = .x j)) :
    Inv (ton X (cs ++ Is ++ xs 2 M)) := by
  obtain ⟨l, hl⟩ := ShiftLaw.spine X
  have hl0 : ∀ c ∈ l, mx c = 0 := fun c hc' => by
    have := (mx_ton l (hd X)).2 c hc'; rw [← hl, hX] at this; exact Nat.le_zero.1 this
  have e : ton X (cs ++ Is ++ xs 2 M) = ton (hd X) (l ++ cs ++ Is ++ xs 2 M) := by
    calc ton X (cs ++ Is ++ xs 2 M) = ton (ton (hd X) l) (cs ++ Is ++ xs 2 M) := by rw [← hl]
      _ = _ := by rw [← ShiftLaw.ton_append]; simp only [List.append_assoc]
  rw [e]
  cases hh : hd X with
  | S => exact Or.inr ⟨l ++ cs, Is, M, rfl, fun c hc' => (List.mem_append.1 hc').elim (hl0 c) (hc c), hI, hk⟩
  | K => exact Or.inl ⟨by rw [thdS_ton]; rfl, fun i h => by rw [hd_ton] at h; cases h⟩
  | I => exact Or.inl ⟨by rw [thdS_ton]; rfl, fun i h => by rw [hd_ton] at h; cases h⟩
  | x j => exact absurd (hd_mx hh) (by rw [hX]; exact Nat.not_succ_le_zero j)
  | app f a => exact absurd hh (hd_atom X f a)

theorem ind_mono {a b : Tm} (h : mx b = 0 → mx a = 0) : ind a ≤ ind b := by
  by_cases hb : mx b = 0
  · simp only [ind, hb, h hb, if_true, Nat.le_refl]
  · by_cases ha : mx a = 0 <;> simp only [ind, ha, hb, if_true, if_false] <;> omega
theorem ind_le (a : Tm) : ind a ≤ 1 := by by_cases ha : mx a = 0 <;> simp only [ind, ha, if_true, if_false] <;> omega
theorem ind_var {a : Tm} {j : Nat} (h : hd a = .x j) : ind a = 1 := by
  have := hd_mx h; simp only [ind]; rw [if_neg (by omega)]
theorem kv_le : ∀ l : List Tm, kv l ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by have := kv_le l; have := ind_le a; simp only [kv, List.length_cons]; omega
theorem mx_app_le {f a : Tm} (hf : mx f ≤ 2) (ha : mx a ≤ 2) : mx (f ⋆ a) ≤ 2 := Nat.max_le.2 ⟨hf, ha⟩
theorem mx_app_zero {f a : Tm} (h : mx (f ⋆ a) = 0) : mx f = 0 ∧ mx a = 0 :=
  ⟨Nat.le_zero.1 (h ▸ Nat.le_max_left _ _), Nat.le_zero.1 (h ▸ Nat.le_max_right _ _)⟩
theorem few {l : List Tm} {P : Prop} (hk : 3 ≤ kv l ∨ (2 ≤ kv l ∧ P)) (hl : l.length ≤ 1) : False := by
  have := kv_le l; rcases hk with hk | ⟨hk, _⟩ <;> omega

/-- **The step**: a head step keeps the invariant. -/
theorem step {t t' : Tm} (hI : Inv t) (hs : thdS t = true) (ht : tstep t = some t') : Inv t' := by
  rcases hI with ⟨h0, _⟩ | ⟨cs, Is, M, rfl, hc, hJ, hk⟩
  · rw [h0] at hs; cases hs
  match cs, Is, M, hc, hJ, hk, ht with
  | a :: b :: c :: cs', Is, M, hc, hJ, hk, ht =>
    rw [show a :: b :: c :: cs' ++ Is ++ xs 2 M = a :: b :: c :: (cs' ++ Is ++ xs 2 M) from rfl, s_rule] at ht
    cases ht
    have h3 : mx (a ⋆ c ⋆ (b ⋆ c)) = 0 := by
      simp only [mx, hc a (by simp), hc b (by simp), hc c (by simp), Nat.max_self]
    exact close_up _ h3 cs' Is M (fun d hd' => hc d (by simp [hd'])) hJ hk
  | [a, b], J1 :: Is', M, hc, hJ, hk, ht =>
    rw [show [a, b] ++ J1 :: Is' ++ xs 2 M = a :: b :: J1 :: (Is' ++ xs 2 M) from rfl, s_rule] at ht
    cases ht
    have hb := hc b (by simp)
    have hbJ : mx (b ⋆ J1) = mx J1 := by simp only [mx, hb, Nat.zero_max]
    refine close_up a (hc a (by simp)) [] (J1 :: (b ⋆ J1) :: Is') M (by simp) (fun J hJ' => ?_) ?_
    · rcases List.mem_cons.1 hJ' with rfl | hJ'
      · exact hJ _ (by simp)
      rcases List.mem_cons.1 hJ' with rfl | hJ'
      · rw [hbJ]; exact hJ _ (by simp)
      exact hJ _ (by simp [hJ'])
    · have e : ind (b ⋆ J1) = ind J1 := by simp only [ind, hbJ]
      simp only [kv] at hk ⊢; rw [e]
      rcases hk with hk | ⟨hk, hv⟩
      · exact Or.inl (by omega)
      · obtain ⟨j, hj⟩ := hv J1 (by simp); have := ind_var hj; exact Or.inl (by omega)
  | [a], J1 :: J2 :: Is', M, hc, hJ, hk, ht =>
    rw [show [a] ++ J1 :: J2 :: Is' ++ xs 2 M = a :: J1 :: J2 :: (Is' ++ xs 2 M) from rfl, s_rule] at ht
    cases ht
    refine close_up a (hc a (by simp)) [] (J2 :: (J1 ⋆ J2) :: Is') M (by simp) (fun J hJ' => ?_) ?_
    · rcases List.mem_cons.1 hJ' with rfl | hJ'
      · exact hJ _ (by simp)
      rcases List.mem_cons.1 hJ' with rfl | hJ'
      · exact mx_app_le (hJ _ (by simp)) (hJ _ (by simp))
      exact hJ _ (by simp [hJ'])
    · have e : ind J1 ≤ ind (J1 ⋆ J2) := ind_mono fun h => (mx_app_zero h).1
      simp only [kv] at hk ⊢
      rcases hk with hk | ⟨hk, hv⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, fun J hJ' => ?_⟩
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact hv _ (by simp)
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact hv J1 (by simp)
        exact hv _ (by simp [hJ'])
  | [], J1 :: J2 :: J3 :: Is', M, _, hJ, hk, ht =>
    rw [show [] ++ J1 :: J2 :: J3 :: Is' ++ xs 2 M = J1 :: J2 :: J3 :: (Is' ++ xs 2 M) from rfl, s_rule] at ht
    cases ht
    obtain ⟨B, hB⟩ := ShiftLaw.spine J1
    have hm1 := hJ J1 (by simp)
    cases hh : hd J1 with
    | x j =>
      refine Or.inl ⟨by rw [thdS_ton]; exact thdS_var (t := J1 ⋆ J3 ⋆ (J2 ⋆ J3)) hh, fun i hi => ?_⟩
      rw [hd_ton] at hi; change hd J1 = _ at hi; rw [hh] at hi; cases hi
      have := hd_mx hh; omega
    | K | I =>
      refine Or.inl ⟨?_, fun i hi => ?_⟩
      · rw [thdS_ton, hB, hh]; change thdS (ton _ B) = false; rw [thdS_ton]; rfl
      · rw [hd_ton] at hi; change hd J1 = _ at hi; rw [hh] at hi; cases hi
    | app f a => exact absurd hh (hd_atom J1 f a)
    | S =>
      rw [hh] at hB
      refine Or.inr ⟨[], B ++ J3 :: (J2 ⋆ J3) :: Is', M, ?_, by simp, fun J hJ' => ?_, ?_⟩
      · rw [hB]; simp only [ton, List.foldl_append, List.nil_append, List.append_assoc, List.cons_append, List.foldl_cons]
      · rcases List.mem_append.1 hJ' with hJ' | hJ'
        · exact Nat.le_trans ((mx_ton B .S).2 J hJ') (hB ▸ hm1)
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact hJ _ (by simp)
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact mx_app_le (hJ _ (by simp)) (hJ _ (by simp))
        exact hJ _ (by simp [hJ'])
      · rcases hk with hk | ⟨_, hv⟩
        · have e1 : ind J1 ≤ kv B := by
            by_cases h0 : mx J1 = 0
            · simp only [ind, h0, if_true]; exact Nat.zero_le _
            · simp only [ind, h0, if_false]; exact kv_pos B .S rfl (hB ▸ h0)
          have e2 : ind J2 ≤ ind (J2 ⋆ J3) := ind_mono fun h => (mx_app_zero h).1
          simp only [kv, kv_append] at hk ⊢; exact Or.inl (by omega)
        · obtain ⟨j, hj⟩ := hv J1 (by simp); rw [hh] at hj; cases hj
  | [], [J1, J2], 0, _, _, _, ht => exact absurd ht (by intro h; cases h)
  | [], [J1, J2], m + 1, _, hJ, hk, ht =>
    rw [show [] ++ [J1, J2] ++ xs 2 (m + 1) = J1 :: J2 :: Tm.x 2 :: xs 3 m from rfl, s_rule] at ht
    cases ht
    have hv : ∃ j, hd J1 = .x j := by
      rcases hk with hk | ⟨_, hv⟩
      · exact absurd (Nat.le_trans hk (kv_le [J1, J2])) (by simp)
      · exact hv J1 (by simp)
    obtain ⟨j, hj⟩ := hv
    refine Or.inl ⟨by rw [thdS_ton]; exact thdS_var (t := J1 ⋆ .x 2 ⋆ (J2 ⋆ .x 2)) hj, fun i hi => ?_⟩
    rw [hd_ton] at hi; change hd J1 = _ at hi; rw [hj] at hi; cases hi
    have := hd_mx hj; have := hJ J1 (by simp); omega
  | [_, _], [], _, _, _, hk, _ => exact (few hk (by simp)).elim
  | [_], [_], _, _, _, hk, _ => exact (few hk (by simp)).elim
  | [_], [], _, _, _, hk, _ => exact (few hk (by simp)).elim
  | [], [_], _, _, _, hk, _ => exact (few hk (by simp)).elim
  | [], [], _, _, _, hk, _ => exact (few hk (by simp)).elim

theorem run_inv : ∀ {k : Nat} {t g : Tm}, Inv t → trun k t = some g → Inv g
  | 0, t, g, hI, h => by simp only [trun, Option.some.injEq] at h; subst h; exact hI
  | k + 1, t, g, hI, h => by
    cases h0 : thdS t with
    | false => simp [trun, h0] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, h0, h1] at h
      | some t₁ =>
        simp only [trun, h0, h1, if_true, Option.bind_some] at h
        exact run_inv (step hI h0 h1) h

/-- **The law**: the first variable that the head run of a closed term meets is `x 0` or `x 1`. -/
theorem first_contact_le_one (w : Term) {N k i : Nat} {g : Tm} (h : trun k (ton (cl w) (xs 0 N)) = some g)
    (hi : hd g = .x i) : i ≤ 1 := by
  match N, h with
  | 0, h | 1, h =>
    have h1 := (ShiftLaw.trun_ok h (ShiftLaw.start_ok w _).1).1
    rw [(ShiftLaw.start_ok w _).2] at h1
    have := hd_mx hi; omega
  | n + 2, h =>
    have h0 : Inv (ton (cl w) ([] ++ [.x 0, .x 1] ++ xs 2 n)) :=
      close_up _ (ShiftLaw.cl_ok w).2 [] _ n (by simp) (fun J hJ => by
        rcases List.mem_cons.1 hJ with rfl | hJ
        · decide
        rcases List.mem_cons.1 hJ with rfl | hJ
        · decide
        exact absurd hJ List.not_mem_nil)
        (Or.inr ⟨by decide, fun J hJ => by
          rcases List.mem_cons.1 hJ with rfl | hJ
          · exact ⟨0, rfl⟩
          rcases List.mem_cons.1 hJ with rfl | hJ
          · exact ⟨1, rfl⟩
          exact absurd hJ List.not_mem_nil⟩)
    rcases run_inv h0 h with ⟨_, h2⟩ | ⟨_, _, _, rfl, _⟩
    · exact h2 i hi
    · rw [hd_ton] at hi; cases hi

/-- **No row 4** (kill check (a)): in `OuterLists.two_contacts` the contact index is `0` or `1`, so the first
contact of the end visitor's program is `P` (row 0) or entry 1 (row 1), never entry 4, 6 or 7. -/
theorem no_row_four (w : Term) {N k i : Nat} {g : Tm} (h : trun k (ton (cl w) (xs 0 N)) = some g)
    (hi : hd g = .x i) : i = 0 ∨ i = 1 := by
  have := first_contact_le_one w h hi; omega

/-- The hypothesis of `ShiftLaw.shift_channel` is never met: no closed `B` first contacts argument `p + 4`. -/
theorem shift_channel_vacuous (B : Term) {N k p : Nat} {g : Tm} (h : trun k (ton (cl B) (xs 0 N)) = some g) :
    hd g ≠ .x (p + 4) := fun hp => by have := first_contact_le_one B h hp; omega

set_option maxRecDepth 8000 in
/-- Check (b), recorded: what `nn u P₂` hands its argument `a` (row 4, call 2). -/
theorem c2_four_args (w y u a : Term) : ParityStack.Hd 7 (SameCopy.nn u ⬝ OuterLists.P2 w y u ⬝ a)
    (a ⬝ (y ⬝ a) ⬝ (OuterLists.X2 w u ⬝ a) ⬝ (y ⬝ a ⬝ (a ⬝ (y ⬝ a)) ⬝ (OuterLists.X2 w u ⬝ a)) ⬝
      (u ⬝ OuterLists.P2 w y u ⬝ a)) := .of_runH rfl

end RowFour
