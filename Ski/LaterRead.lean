import Ski.HeadPersist

/-!
# LaterRead: the loose slot 2 and reads with older tags behind `k1` (Goal O, closing gaps, part 2)

Layout `(c, k0, c, k1)`, `c = S S`, read `rd0 x = S x R c K0 c K1` of a closed pure-`S` letter `x` (`R, K0, K1`
= `x 7, x 0, x 1`).  Closes the two gaps declared in `TagAfter`.
GAP (a), LOOSE SLOT 2 — CLOSED (obstructed).  `tag_after_loose`: no reached term (any head) has arguments
`(a0, a1, s, Y, T, …)` with `s` ANY `S`-headed item (`c`, the bare `S`, or other) and `Y` `k1`-headed.  Proof as in
`TagAfter`: the term is the contact `a K1 (b K1)` with `a = f s`; `BadL s` (`TagAfter.Bad` with `c` replaced by `s`)
is closed under predecessors up to `EndS` (the item before `K1` is the bare `S`), which is itself closed under
predecessors (`ends_tail`: the last two items are never produced by a step); the start is in neither
(`not_badL_rd`).  `TagAfter.tag_after_k1_obstructed` is the instance `s = c` (`tag_after_c`).  No positive datum.
GAP (b), LATER READS — CLOSED in the following form.  `rest_read`: for ANY rest `r` (older tags, `k1`-free or not),
every term reached from `rd0 x r…` is `u r…` with `u` reached from `rd0 x` in the same number of steps (`run_lift`;
the read never gets stuck `S`-headed, `rd_steps`, by head persistence).  Hence `one_k1_rest`
(`nV 1 ≤ 1 + nV 1 r`), `tag1_after_rest` (if `r` has no `k1`-headed item, slots 3 and 4 are not both `k1`-headed)
and `tag_after_rest` (slot 2 `S`-headed, slot 3 `k1`-headed: the read's own part has at most 4 items, so the slot-4
item is an OLD tag of `r`; no new tag is written after `k1`).  `rest_mid` (kernel-checked, letter `S`, time 3) shows
the bound 4 is attained in mid-run, so with a rest the any-head form of `TagAfter` cannot be stated as
"unreachable": the slot-4 item is then the old tag.
NOT CLAIMED.  Rests with `k1`-headed old tags get only `one_k1_rest`.  Only this layout and chain; nothing about
universality.
-/

namespace LaterRead

open StallLaw (Tm trun tstep thdS ton thd targs targs_ton)
open TagAfter (rd0 targs_snoc eq_S)
open HeadPersist (persist_var nV nV_append isV)
open Interleave (c rd)
open ChainGate (ps)

local infixl:100 " ⋆ " => Tm.app

/-! ## Gap (a): slot 2 an `S`-headed item other than the bare `S` -/

/-- `TagAfter.Bad` with the chain `c` replaced by any `s`. -/
def BadL (s t : Tm) : Prop := thd t = .S ∧ ∃ Y B, thd B ≠ .S ∧
  (targs t = [Y ⋆ s, B, .x 1] ∨ ∃ n, targs t = .S :: B :: (List.replicate n .S ++ [Y ⋆ s, .x 1]))

/-- The item just before `k1` is the bare `S`. -/
def EndS (t : Tm) : Prop := ∃ l, targs t = l ++ [.S, .x 1]

/-- In `TagAfter.no_app_tail` the chain `c ≠ S` was used; for a general `s` the match forces `c' = S`, last but
one. -/
theorem app_tail {s c' b Y : Tm} {r : List Tm} : ∀ (n : Nat) (l : List Tm),
    l ++ c' :: (b ⋆ c') :: r = List.replicate n .S ++ [Y ⋆ s, .x 1] → c' = .S ∧ r = [.x 1]
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, _ :: _ :: l, h => by simp at h
  | n + 1, [], h => by
    simp only [List.replicate_succ, List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2⟩
    | succ n => simp [List.replicate_succ] at h
  | n + 1, _ :: l, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact app_tail n l h.2

/-- `EndS` is closed under predecessors: the last two items are never produced by a step. -/
theorem ends_tail {c' b : Tm} {r : List Tm} : ∀ (L l : List Tm),
    L ++ c' :: (b ⋆ c') :: r = l ++ [.S, .x 1] → ∃ l', r = l' ++ [.S, .x 1]
  | [], [], h => by simp at h
  | [], [_], h => by simp at h
  | [], _ :: _ :: l, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact ⟨l, h.2.2⟩
  | [_], [], h => by simp at h
  | _ :: _ :: L, [], h => by simp at h
  | _ :: L, _ :: l, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact ends_tail L l h.2

theorem endS_back {t t₁ : Tm} (hs : thdS t = true) (e : tstep t = some t₁) (hb : EndS t₁) : EndS t := by
  obtain ⟨a, b, c', r, ht⟩ := UnitLaw.three_items hs e
  obtain ⟨l, hl⟩ := hb
  rw [(TwinLaw.step_items hs ht e).2] at hl
  obtain ⟨l', rfl⟩ := ends_tail _ _ hl
  exact ⟨a :: b :: c' :: l', by rw [ht]; rfl⟩

/-- **`BadL s` is closed under predecessors up to `EndS`** (`s` any `S`-headed term, the bare `S` included). -/
theorem badL_back {s t t₁ : Tm} (hs2 : thd s = .S) (hs : thdS t = true)
    (e : tstep t = some t₁) (hb : BadL s t₁) : BadL s t ∨ EndS t := by
  obtain ⟨a, b, c', r, ht⟩ := UnitLaw.three_items hs e
  obtain ⟨hd, ha⟩ := TwinLaw.step_items hs ht e
  obtain ⟨h1, Y, B, hB, hl⟩ := hb
  rw [hd] at h1
  rw [ha] at hl
  have hS := FirstArrival.thd_S hs
  match hta : targs a, hl with
  | [], Or.inl hl =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl, rfl, -⟩ := hl
    refine Or.inl ⟨hS, ?_⟩
    rw [ht, eq_S h1 hta]
    exact ⟨Y, b, hB, Or.inr ⟨0, rfl⟩⟩
  | _ :: l, Or.inl hl =>
    match l, hl with
    | [], hl => simp at hl
    | [_], hl => simp at hl
    | _ :: _ :: _, hl => simp at hl
  | [], Or.inr ⟨n, hl⟩ =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine Or.inl ⟨hS, ?_⟩
    rw [ht, eq_S h1 hta]
    exact ⟨Y, b, hB, Or.inr ⟨n + 1, by simp [List.replicate_succ]⟩⟩
  | _ :: l, Or.inr ⟨n, hl⟩ =>
    simp only [List.cons_append, List.cons.injEq] at hl
    match l, hl.2 with
    | [], hl2 =>
      simp only [List.nil_append, List.cons.injEq] at hl2
      obtain ⟨rfl, hl2⟩ := hl2
      cases n with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.cons.injEq, Tm.app.injEq] at hl2
        obtain ⟨⟨-, rfl⟩, -⟩ := hl2
        exact (hB hs2).elim
      | succ n => simp [List.replicate_succ] at hl2
    | _ :: l', hl2 =>
      simp only [List.cons_append, List.cons.injEq] at hl2
      obtain ⟨rfl, rfl⟩ := app_tail n l' hl2.2
      exact Or.inr ⟨[a, b], by rw [ht]; rfl⟩

theorem badL_run {s : Tm} (hs2 : thd s = .S) :
    ∀ {n : Nat} {t u : Tm}, trun n t = some u → BadL s u ∨ EndS u → BadL s t ∨ EndS t
  | 0, t, u, h, hb => by simp only [trun, Option.some.injEq] at h; subst h; exact hb
  | n + 1, t, u, h, hb => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        rcases badL_run hs2 h hb with hb1 | hb1
        · exact badL_back hs2 hs h1 hb1
        · exact Or.inr (endS_back hs h1 hb1)

theorem not_badL_rd (s x : Tm) : ¬ (BadL s (rd0 x) ∨ EndS (rd0 x)) := by
  rintro (⟨-, Y, B, -, hl | ⟨n, hl⟩⟩ | ⟨l, hl⟩)
  · simp [rd, targs] at hl
  · cases n <;> simp [rd, targs, c, List.replicate_succ] at hl
  · have e : [x, .x 7, c, .x 0] ++ [c, .x 1] = l ++ [.S, .x 1] := hl
    have := (List.append_inj' e rfl).2
    simp [c] at this

/-- **Loose slot 2.**  No reached term of the read of a closed pure-`S` letter has arguments `(a0, a1, s, Y, T, …)`
with `s` ANY `S`-headed item (the chain `c`, the bare `S`, …) and `Y` headed by `k1`, whatever `T` is. -/
theorem tag_after_loose {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u)
    {s : Tm} (hs2 : thd s = .S)
    {a0 a1 Y T : Tm} {rest : List Tm} (hargs : targs u = a0 :: a1 :: s :: Y :: T :: rest) : thd Y ≠ .x 1 := by
  intro hY
  rcases TagAfter.shape_rd px h with ⟨t', rfl, hn⟩ | ⟨a, b, m, hm, rfl, ha, _, hab⟩
  · have hmem : Y ∈ (targs t' ++ [Tm.x 1]).dropLast := by
      have e : targs t' ++ [Tm.x 1] = a0 :: a1 :: s :: Y :: T :: rest := hargs
      rw [e]; simp
    rw [List.dropLast_concat] at hmem
    exact TagAfter.nk_thd (TagAfter.nk_targs hn Y hmem) hY
  · have e : targs a ++ [.x 1, b ⋆ .x 1] = a0 :: a1 :: s :: Y :: T :: rest := by
      rw [← hargs]; simp [targs]
    have hbS : thd b ≠ .S := by
      rcases hab with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro e' <;> cases e'
    match hta : targs a, e with
    | [], e => simp at e
    | [_], e => simp at e
    | [_, _], e => simp at e
    | [p, q, s'], e =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨-, -, rfl, -⟩ := e
      obtain ⟨f, rfl⟩ := targs_snoc (l := [p, q]) hta
      exact not_badL_rd _ x (badL_run hs2 hm (Or.inl ⟨rfl, f, b, hbS, Or.inl rfl⟩))
    | _ :: _ :: _ :: w :: l, e =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      exact TagAfter.nk_thd (TagAfter.nk_targs ha w (by rw [hta]; simp)) hY

/-- `TagAfter.tag_after_k1_obstructed` is the instance `s = c`. -/
theorem tag_after_c {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u)
    {a0 a1 Y T : Tm} {rest : List Tm} (hargs : targs u = a0 :: a1 :: c :: Y :: T :: rest) : thd Y ≠ .x 1 :=
  tag_after_loose px h rfl hargs

/-! ## Gap (b): older tags (any rest `r`) behind `k1` -/

theorem steps3 {u : Tm} (hs : thdS u = true) (hl : 3 ≤ (targs u).length) : ∃ u', tstep u = some u' := by
  match hu : targs u, hl with
  | a :: b :: c' :: l, _ =>
    have e0 : u = ton (.S ⋆ a ⋆ b ⋆ c') l := by
      rw [TwinLaw.eq_ton u, FirstArrival.thd_S hs, hu]; rfl
    rw [e0]; exact ⟨_, OrbitImage.OrbitCouple.tstep_ton (t := .S ⋆ a ⋆ b ⋆ c') rfl l⟩
  | [], h | [_], h | [_, _], h => simp at h

/-- **Lift.**  If no term reached from `t` is stuck with head `S`, every run of `t r…` is a run of `t` with `r`
carried along untouched. -/
theorem run_lift (r : List Tm) : ∀ {n : Nat} {t w : Tm},
    (∀ m u, trun m t = some u → thdS u = true → ∃ u', tstep u = some u') →
    trun n (ton t r) = some w → ∃ u, trun n t = some u ∧ w = ton u r
  | 0, t, w, _, e => by simp only [trun, Option.some.injEq] at e; exact ⟨t, rfl, e.symm⟩
  | n + 1, t, w, H, e => by
    have hs' := OrbitImage.OrbitCouple.thdS_ton r t
    cases hs : thdS t with
    | false => rw [hs] at hs'; simp [trun, hs'] at e
    | true =>
      obtain ⟨t₁, h1⟩ := H 0 t rfl hs
      rw [hs] at hs'
      simp only [trun, hs', OrbitImage.OrbitCouple.tstep_ton h1 r, if_true, Option.bind_some] at e
      have H1 : ∀ m u, trun m t₁ = some u → thdS u = true → ∃ u', tstep u = some u' := fun m u hm hu =>
        H (m + 1) u (by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hm) hu
      obtain ⟨u, hu, rfl⟩ := run_lift r H1 e
      exact ⟨u, by simp only [trun, hs, h1, if_true, Option.bind_some]; exact hu, rfl⟩

theorem two_le {l : List Tm} {v w : Tm} (hv : v ∈ l) (hw : w ∈ l) (hne : v ≠ w) : 2 ≤ l.length := by
  match l, hv, hw with
  | [_], hv, hw => simp only [List.mem_singleton] at hv hw; exact absurd (hv.trans hw.symm) hne
  | _ :: _ :: l, _, _ => show 2 ≤ l.length + 2; exact Nat.le_add_left 2 _
  | [], hv, _ => simp at hv

/-- The read never gets stuck with head `S`: an `S`-headed reached term keeps its `R`-item and `k0`-item before
`k1` (head persistence), so it has at least three items. -/
theorem rd_steps {x : Tm} (px : ps x = true) : ∀ m u, trun m (rd0 x) = some u → thdS u = true →
    ∃ u', tstep u = some u' := by
  intro m u h hs
  apply steps3 hs
  rcases TagAfter.shape_rd px h with ⟨t', rfl, _⟩ | ⟨a, b, k, _, rfl, _, _, hab⟩
  · have hd : thd (t' ⋆ .x 1) = .S := FirstArrival.thd_S hs
    have hR := persist_var 7 h ⟨.x 7, by simp [rd, targs], rfl⟩
    have hK := persist_var 0 h ⟨.x 0, by simp [rd, targs], rfl⟩
    rw [hd] at hR hK
    rcases hR with hR | ⟨v, hv, hv7⟩
    · cases hR
    rcases hK with hK | ⟨w, hw, hw0⟩
    · cases hK
    have mem : ∀ {z : Tm} {j : Nat}, j ≠ 1 → z ∈ targs (t' ⋆ .x 1) → thd z = .x j → z ∈ targs t' := by
      intro z j hj hz hzj
      rcases List.mem_append.1 hz with hz | hz
      · exact hz
      · rw [List.mem_singleton] at hz; subst hz; cases hzj; exact absurd rfl hj
    have hne : v ≠ w := fun e => by subst e; rw [hv7] at hw0; cases hw0
    have h2 := two_le (mem (by decide) hv hv7) (mem (by decide) hw hw0) hne
    show 3 ≤ (targs t' ++ [Tm.x 1]).length
    rw [List.length_append]; exact Nat.succ_le_succ h2
  · exfalso
    have h0 : thdS a = true := hs
    rcases hab with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [TapeHead.thdS_thd, e] at h0 <;> cases h0

/-- **Later reads.**  Every term reached from the read `rd0 x` followed by ANY rest `r` (older tags, `k1`-free or
not) is `u r…` with `u` reached by the first read in the same number of steps. -/
theorem rest_read {x : Tm} (px : ps x = true) (r : List Tm) {n : Nat} {w : Tm}
    (h : trun n (ton (rd0 x) r) = some w) : ∃ u, trun n (rd0 x) = some u ∧ w = ton u r :=
  run_lift r (rd_steps px) h

/-- At most one `k1`-headed item beyond those of the rest. -/
theorem one_k1_rest {x : Tm} (px : ps x = true) (r : List Tm) {n : Nat} {w : Tm}
    (h : trun n (ton (rd0 x) r) = some w) : nV 1 (targs w) ≤ 1 + nV 1 r := by
  obtain ⟨u, hu, rfl⟩ := rest_read px r h
  rw [targs_ton, nV_append, ← HeadPersist.nK1_eq]
  exact Nat.add_le_add_right (TagAfter.one_k1_arg px hu) _

/-- **Tag `k1` after `k1`, later reads** (rest with no `k1`-headed item): slots 3 and 4 are not both `k1`-headed. -/
theorem tag1_after_rest {x : Tm} (px : ps x = true) {r : List Tm} (hr : nV 1 r = 0) {n : Nat} {w : Tm}
    (h : trun n (ton (rd0 x) r) = some w) {a0 a1 a2 Y T : Tm} {rest : List Tm}
    (hargs : targs w = a0 :: a1 :: a2 :: Y :: T :: rest) (hY : thd Y = .x 1) : thd T ≠ .x 1 := by
  intro hT
  have hY' : isV 1 Y = true := decide_eq_true hY
  have hT' : isV 1 T = true := decide_eq_true hT
  have := one_k1_rest px r h
  rw [hr, hargs] at this
  simp only [nV, hY', hT', cond_true] at this
  omega

/-- **Slot 2 loose, later reads.**  If a reached term of `rd0 x r…` has arguments `(a0, a1, s, Y, T, …)` with `s`
`S`-headed and `Y` `k1`-headed, then the first read's part has at most 4 items: `T` (and all behind
it) is an OLD item of the rest; no new tag was written at slot 4. -/
theorem tag_after_rest {x : Tm} (px : ps x = true) (r : List Tm) {n : Nat} {w : Tm}
    (h : trun n (ton (rd0 x) r) = some w) {s : Tm} (hs2 : thd s = .S)
    {a0 a1 Y T : Tm} {rest : List Tm} (hargs : targs w = a0 :: a1 :: s :: Y :: T :: rest) (hY : thd Y = .x 1) :
    ∃ u, trun n (rd0 x) = some u ∧ w = ton u r ∧ (targs u).length ≤ 4 := by
  obtain ⟨u, hu, rfl⟩ := rest_read px r h
  refine ⟨u, hu, rfl, ?_⟩
  rw [targs_ton] at hargs
  match hl : targs u, hargs with
  | p0 :: p1 :: p2 :: p3 :: p4 :: l, hargs =>
    simp only [List.cons_append, List.cons.injEq] at hargs
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hargs
    exact absurd hY (tag_after_loose px hu hs2 hl)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => simp

/-- The bound 4 is attained, so `tag_after_rest` cannot say "unreachable": with one older tag `T`, the letter `S`
passes at time 3 through `(R c K0, K0 (R c K0), c, K1, T)` (an `S`-headed term in mid-run; `T` is old). -/
theorem rest_mid (R K0 K1 T : Tm) :
    trun 3 (rd .S R K0 K1 ⋆ T) = some (.S ⋆ (R ⋆ c ⋆ K0) ⋆ (K0 ⋆ (R ⋆ c ⋆ K0)) ⋆ c ⋆ K1 ⋆ T) := rfl

end LaterRead
