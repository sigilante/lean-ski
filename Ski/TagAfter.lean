import Ski.Interleave

/-!
# TagAfter: tags after `k1` in the interleaved layout `(c, k0, c, k1)` (Goal O, part 3)

S-only head run `StallLaw.trun`, `c = S S`.  The read of a closed pure-`S` letter `x` (`ps x = true`) is the generic
term `rd0 x = S x R c K0 c K1` with variables `R = x 7`, `K0 = x 0`, `K1 = x 1` and nothing behind `K1`.

THE INVARIANT (items keep their heads).  A head step `S a b c' r ↦ a c' (b c') r` opens the item `a` and keeps
every other item with its head (`b` becomes `b c'`, `c'` and `r` stay): `hasArg_step`.  Before `K1` is touched,
`K1` is the last item and occurs nowhere else (`Pre`).  It is touched only as the third argument of `S a b K1`, and
then the items are exactly `a, b, K1`; since an `R`-item and a `K0`-item survive at every `S`-headed time, `{a, b}`
are those two items, so the run stops at once at `a K1 (b K1)` (`Contact`).
PROVED (all closed pure-`S` letters `x`; `R, K0, K1` generic variables).
* `run_shape` / `shape_rd`: every reached term is `t' K1` with `K1 ∉ t'`, or `a K1 (b K1)` right after the contact
  with `K1 ∉ a, b` and `{thd a, thd b} = {R, K0}`.
* `one_k1_arg`: every reached term (any head) has at most one `K1`-headed argument.
* `tag1_after_k1_obstructed` (value `a = 1`): no reached term has `K1`-headed arguments at slots 3 and 4.
* `tag_after_k1_obstructed`: no reached term has arguments `(a0, a1, c, Y, T, …)` with `Y` headed by `K1`, for any
  `T`.  So the `K0`-tag after `K1` (value `a = 0`) cannot be read with the chain `c` at slot 2.  Proof: by
  `shape_rd` the term is `a K1 (b K1)` with `a = f c`; the contact `S (f c) b K1` (`b` not `S`-headed) lies in the
  set `Bad`, which is closed under predecessors (`bad_back`) and does not contain the start (`not_bad_rd`).
NOT PROVED / SCOPE.
* Only the first read (nothing behind `K1`); words with older tags behind `K1` are not treated.
* `tag_after_k1_obstructed` needs slot 2 to be exactly `c`; a loose read with another `S`-headed item at slot 2
  is not excluded for `a = 0` (for `a = 1` no slot condition is needed).
* Only this layout and this chain; nothing about other layouts or universality.
-/

namespace TagAfter

open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ occ_tstep)
open ChainGate (ps)
open Interleave (c rd)

local infixl:100 " ⋆ " => Tm.app

/-! ## `k1 = x 1`-free terms -/

/-- `k1 = x 1` does not occur in `t`. -/
abbrev nk (t : Tm) : Prop := occ 1 t = false

theorem nk_app {f a : Tm} : nk (f ⋆ a) ↔ nk f ∧ nk a := by
  simp [nk, occ, Bool.or_eq_false_iff]

theorem nk_ps : ∀ {t : Tm}, ps t = true → nk t
  | .S, _ => rfl
  | .app f a, h => by
    simp only [ps, Bool.and_eq_true] at h
    exact nk_app.2 ⟨nk_ps h.1, nk_ps h.2⟩
  | .K, h | .I, h | .x _, h => by cases h

theorem nk_thd : ∀ {t : Tm}, nk t → thd t ≠ .x 1
  | .x j, h => by intro e; cases e; simp [nk, occ] at h
  | .app f _, h => nk_thd (t := f) (nk_app.1 h).1
  | .S, _ => by intro e; cases e
  | .K, _ => by intro e; cases e
  | .I, _ => by intro e; cases e

theorem nk_targs : ∀ {t : Tm}, nk t → ∀ v ∈ targs t, nk v
  | .app f a, h, v, hv => by
    simp only [targs, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact nk_targs (nk_app.1 h).1 v hv
    · exact (nk_app.1 h).2
  | .S, _, v, hv | .K, _, v, hv | .I, _, v, hv | .x _, _, v, hv => by simp [targs] at hv

theorem nk_step {t t' : Tm} (h : tstep t = some t') (hn : nk t) : nk t' := by
  cases e : occ 1 t' with
  | false => exact e
  | true => have := occ_tstep 1 h e; rw [hn] at this; cases this

/-! ## Items keep their heads -/

/-- Some argument of the spine of `t` is headed by `h`. -/
def hasArg (h t : Tm) : Prop := ∃ v ∈ targs t, thd v = h

/-- An item headed by `h` survives a head step (as itself or extended), unless it becomes the head. -/
theorem hasArg_step {h t t₁ : Tm} (hs : thdS t = true) (e : tstep t = some t₁) (hh : hasArg h t) :
    thd t₁ = h ∨ hasArg h t₁ := by
  obtain ⟨a, b, c', r, ht⟩ := UnitLaw.three_items hs e
  obtain ⟨hd, ha⟩ := TwinLaw.step_items hs ht e
  obtain ⟨v, hv, hvh⟩ := hh
  rw [ht] at hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl | rfl | rfl | hv
  · exact Or.inl (hd.trans hvh)
  · exact Or.inr ⟨v ⋆ c', by rw [ha]; simp, hvh⟩
  · exact Or.inr ⟨v, by rw [ha]; simp, hvh⟩
  · exact Or.inr ⟨v, by rw [ha]; simp [hv], hvh⟩

/-- A head step on `f q`: inside `f`, or `f = S y z` fires with `q` as third argument. -/
theorem tstep_last {f q t₁ : Tm} (h : tstep (f ⋆ q) = some t₁) :
    (∃ f', tstep f = some f' ∧ t₁ = f' ⋆ q) ∨ (∃ y z, f = .S ⋆ y ⋆ z ∧ t₁ = y ⋆ q ⋆ (z ⋆ q)) := by
  rw [MultiCounter.tstep_app] at h
  cases hf : tstep f with
  | some f' => rw [hf] at h; simp only [Option.some.injEq] at h; exact Or.inl ⟨f', rfl, h.symm⟩
  | none =>
    rw [hf] at h
    match f, h with
    | .app (.app .S y) z, h => simp only [Option.some.injEq] at h; exact Or.inr ⟨y, z, rfl, h.symm⟩
    | .S, h | .K, h | .I, h | .x _, h => simp at h
    | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
    | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
    | .app (.app (.app _ _) _) _, h => simp at h

/-! ## The shape of every reached term -/

/-- Before `k1` is touched: `k1` is the last item and occurs nowhere else. -/
def Pre (t : Tm) : Prop := ∃ t', t = t' ⋆ .x 1 ∧ nk t'

/-- The contact: `S a b k1` is reached and fires; then `a` is the `R`-item or the `k0`-item. -/
def Contact (t u : Tm) : Prop := ∃ a b m, trun m t = some (.S ⋆ a ⋆ b ⋆ .x 1) ∧ u = a ⋆ .x 1 ⋆ (b ⋆ .x 1) ∧
  nk a ∧ nk b ∧ ((thd a = .x 7 ∧ thd b = .x 0) ∨ (thd a = .x 0 ∧ thd b = .x 7))

theorem trun_stop {n : Nat} {t u : Tm} (hs : thdS t = false) (h : trun n t = some u) : u = t := by
  cases n with
  | zero => simp only [trun, Option.some.injEq] at h; exact h.symm
  | succ n => simp [trun, hs] at h

/-- **Run shape.**  From a `Pre` term with an `R`-item and a `k0`-item, every reached term is `Pre`, or is the
term right after the contact (and the run stops there). -/
theorem run_shape : ∀ {n : Nat} {t u : Tm}, trun n t = some u → Pre t → hasArg (.x 7) t → hasArg (.x 0) t →
    Pre u ∨ Contact t u
  | 0, t, u, h, hp, _, _ => by simp only [trun, Option.some.injEq] at h; subst h; exact Or.inl hp
  | n + 1, t, u, h, hp, hR, hK => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        obtain ⟨t', rfl, hn⟩ := hp
        rcases tstep_last h1 with ⟨t'', h2, rfl⟩ | ⟨y, z, rfl, rfl⟩
        · have hp1 : Pre (t'' ⋆ .x 1) := ⟨t'', rfl, nk_step h2 hn⟩
          cases hs1 : thdS (t'' ⋆ .x 1) with
          | false => rw [trun_stop hs1 h]; exact Or.inl hp1
          | true =>
            have hd : thd (t'' ⋆ .x 1) = .S := FirstArrival.thd_S hs1
            have k7 := hasArg_step hs h1 hR
            have k0 := hasArg_step hs h1 hK
            rw [hd] at k7 k0
            rcases run_shape h hp1 (k7.resolve_left (by intro e; cases e))
              (k0.resolve_left (by intro e; cases e)) with hu | ⟨a, b, m, hm, hu⟩
            · exact Or.inl hu
            · refine Or.inr ⟨a, b, m + 1, ?_, hu⟩
              simp only [trun, hs, h1, if_true, Option.bind_some]; exact hm
        · obtain ⟨hy, hz⟩ := nk_app.1 hn
          have hy := (nk_app.1 hy).2
          obtain ⟨v, hv, hv7⟩ := hR
          obtain ⟨w, hw, hw0⟩ := hK
          simp only [targs, List.nil_append, List.cons_append, List.mem_cons] at hv hw
          have key : (thd y = .x 7 ∧ thd z = .x 0) ∨ (thd y = .x 0 ∧ thd z = .x 7) := by
            rcases hv with rfl | rfl | rfl | hv <;> rcases hw with rfl | rfl | rfl | hw <;>
              first
              | exact Or.inl ⟨hv7, hw0⟩
              | exact Or.inr ⟨hw0, hv7⟩
              | (rw [hv7] at hw0; cases hw0)
              | (cases hv7)
              | (cases hw0)
              | (simp at hv)
              | (simp at hw)
          have hs1 : thdS (y ⋆ .x 1 ⋆ (z ⋆ .x 1)) = false := by
            rw [TapeHead.thdS_thd]
            show thdS (thd y) = false
            rcases key with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
          rw [trun_stop hs1 h]
          exact Or.inr ⟨y, z, 0, rfl, rfl, hy, hz, key⟩

/-! ## The read: at most one `k1`-headed argument (tag `k1` after `k1` obstructed) -/

/-- The generic read term: `R = x 7`, `k0 = x 0`, `k1 = x 1`. -/
abbrev rd0 (x : Tm) : Tm := rd x (.x 7) (.x 0) (.x 1)

theorem pre_rd {x : Tm} (px : ps x = true) : Pre (rd0 x) :=
  ⟨_, rfl, by show occ 1 (.S ⋆ x ⋆ .x 7 ⋆ (.S ⋆ .S) ⋆ .x 0 ⋆ (.S ⋆ .S)) = false; simp [occ, nk_ps px]⟩

theorem shape_rd {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u) :
    Pre u ∨ Contact (rd0 x) u :=
  run_shape h (pre_rd px) ⟨.x 7, by simp [rd, targs], rfl⟩ ⟨.x 0, by simp [rd, targs], rfl⟩

/-- `v` is `k1`-headed. -/
def isK1 (v : Tm) : Bool := match thd v with | .x 1 => true | _ => false

theorem isK1_false {v : Tm} (h : thd v ≠ .x 1) : isK1 v = false := by
  unfold isK1; split
  · rename_i e; exact absurd e h
  · rfl

theorem isK1_true {v : Tm} (h : thd v = .x 1) : isK1 v = true := by unfold isK1; rw [h]; rfl

/-- Number of `k1`-headed arguments. -/
def nK1 : List Tm → Nat
  | [] => 0
  | v :: l => cond (isK1 v) 1 0 + nK1 l

theorem nK1_append : ∀ (l₁ l₂ : List Tm), nK1 (l₁ ++ l₂) = nK1 l₁ + nK1 l₂
  | [], l₂ => (Nat.zero_add _).symm
  | v :: l₁, l₂ => by
    show cond (isK1 v) 1 0 + nK1 (l₁ ++ l₂) = cond (isK1 v) 1 0 + nK1 l₁ + nK1 l₂
    rw [nK1_append l₁ l₂, Nat.add_assoc]

theorem nK1_nk : ∀ {l : List Tm}, (∀ v ∈ l, nk v) → nK1 l = 0
  | [], _ => rfl
  | v :: l, h => by
    show cond (isK1 v) 1 0 + nK1 l = 0
    rw [isK1_false (nk_thd (h v (List.mem_cons_self ..))),
      nK1_nk (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    rfl

/-- **At most one `k1`-headed argument**, at every time of the read of every closed pure-`S` letter. -/
theorem one_k1_arg {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u) :
    nK1 (targs u) ≤ 1 := by
  rcases shape_rd px h with ⟨t', rfl, hn⟩ | ⟨a, b, m, _, rfl, ha, _, hab⟩
  · show nK1 (targs t' ++ [.x 1]) ≤ 1
    rw [nK1_append, nK1_nk (nk_targs hn)]; decide
  · show nK1 (targs a ++ [.x 1] ++ [b ⋆ .x 1]) ≤ 1
    have hb : thd (b ⋆ .x 1) ≠ .x 1 := by
      show thd b ≠ .x 1
      rcases hab with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro e' <;> cases e'
    have e2 : nK1 [b ⋆ .x 1] = 0 := by
      show cond (isK1 (b ⋆ .x 1)) 1 0 + 0 = 0
      rw [isK1_false hb]; rfl
    rw [nK1_append, nK1_append, nK1_nk (nk_targs ha), e2]; decide

/-- **Tag `k1` after `k1` is obstructed** (value `a = 1`): no reached term of the read of any closed pure-`S`
letter has `k1`-headed arguments at slots 3 and 4 (whatever its head and its other arguments). -/
theorem tag1_after_k1_obstructed {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u)
    {a0 a1 a2 Y T : Tm} {rest : List Tm} (hargs : targs u = a0 :: a1 :: a2 :: Y :: T :: rest)
    (hY : thd Y = .x 1) : thd T ≠ .x 1 := by
  intro hT
  have := one_k1_arg px h
  rw [hargs] at this
  simp only [nK1, isK1_true hY, isK1_true hT, cond_true] at this
  omega

/-! ## Slot 2 = `c`, slot 3 `k1`-headed, then any slot 4: obstructed (covers the `k0`-tag after `k1`) -/

/-- The terms whose run can only lead to the contact `S (Y c) B k1` (`B` not `S`-headed): that contact itself and
`S S B S … S (Y c) k1`.  The set is closed under predecessors (`bad_back`). -/
def Bad (t : Tm) : Prop := thd t = .S ∧ ∃ Y B, thd B ≠ .S ∧
  (targs t = [Y ⋆ c, B, .x 1] ∨ ∃ n, targs t = .S :: B :: (List.replicate n .S ++ [Y ⋆ c, .x 1]))

theorem no_app_tail {c' b Y : Tm} {r : List Tm} : ∀ (n : Nat) (l : List Tm),
    l ++ c' :: (b ⋆ c') :: r = List.replicate n .S ++ [Y ⋆ c, .x 1] → False
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, _ :: _ :: l, h => by simp at h
  | n + 1, [], h => by
    simp only [List.replicate_succ, List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases n with
    | zero => simp [c] at h
    | succ n => simp [List.replicate_succ] at h
  | n + 1, _ :: l, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact no_app_tail n l h.2

theorem eq_S {a : Tm} (hd : thd a = .S) (hl : targs a = []) : a = .S := by
  rw [TwinLaw.eq_ton a, hd, hl]; rfl

/-- **`Bad` is closed under predecessors.** -/
theorem bad_back {t t₁ : Tm} (hs : thdS t = true) (e : tstep t = some t₁) (hb : Bad t₁) : Bad t := by
  obtain ⟨a, b, c', r, ht⟩ := UnitLaw.three_items hs e
  obtain ⟨hd, ha⟩ := TwinLaw.step_items hs ht e
  obtain ⟨h1, Y, B, hB, hl⟩ := hb
  rw [hd] at h1
  rw [ha] at hl
  refine ⟨FirstArrival.thd_S hs, ?_⟩
  rw [ht]
  match hta : targs a, hl with
  | [], Or.inl hl =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl, rfl, -⟩ := hl
    rw [eq_S h1 hta]
    exact ⟨Y, b, hB, Or.inr ⟨0, rfl⟩⟩
  | _ :: l, Or.inl hl =>
    match l, hl with
    | [], hl => simp at hl
    | [_], hl => simp at hl
    | _ :: _ :: _, hl => simp at hl
  | [], Or.inr ⟨n, hl⟩ =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    rw [eq_S h1 hta]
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
        exact absurd rfl hB
      | succ n => simp [List.replicate_succ] at hl2
    | _ :: l', hl2 =>
      simp only [List.cons_append, List.cons.injEq] at hl2
      exact (no_app_tail n l' hl2.2).elim

theorem bad_run : ∀ {n : Nat} {t u : Tm}, trun n t = some u → Bad u → Bad t
  | 0, t, u, h, hb => by simp only [trun, Option.some.injEq] at h; subst h; exact hb
  | n + 1, t, u, h, hb => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact bad_back hs h1 (bad_run h hb)

theorem not_bad_rd (x : Tm) : ¬ Bad (rd0 x) := by
  rintro ⟨-, Y, B, -, hl | ⟨n, hl⟩⟩
  · simp [rd, targs] at hl
  · cases n <;> simp [rd, targs, c, List.replicate_succ] at hl

theorem targs_snoc {t z : Tm} {l : List Tm} (h : targs t = l ++ [z]) : ∃ f, t = f ⋆ z := by
  cases t with
  | app f z' =>
    refine ⟨f, ?_⟩
    have := congrArg List.getLast? h
    simp only [targs, List.getLast?_concat, Option.some.injEq] at this
    rw [this]
  | _ => simp [targs] at h

/-- **Slot 2 `c`, slot 3 `k1`-headed, and a slot 4: obstructed.**  No reached term of the read of any closed
pure-`S` letter has arguments `(a0, a1, c, Y, T, …)` with `Y` headed by `k1`, whatever `T` is.  In particular the
`k0`-tag after `k1` (value `a = 0`) cannot be read with the state's chain `c` restored at slot 2. -/
theorem tag_after_k1_obstructed {x : Tm} (px : ps x = true) {n : Nat} {u : Tm} (h : trun n (rd0 x) = some u)
    {a0 a1 Y T : Tm} {rest : List Tm} (hargs : targs u = a0 :: a1 :: c :: Y :: T :: rest) : thd Y ≠ .x 1 := by
  intro hY
  rcases shape_rd px h with ⟨t', rfl, hn⟩ | ⟨a, b, m, hm, rfl, ha, _, hab⟩
  · have hmem : Y ∈ (targs t' ++ [Tm.x 1]).dropLast := by
      have e : targs t' ++ [Tm.x 1] = a0 :: a1 :: c :: Y :: T :: rest := hargs
      rw [e]; simp
    rw [List.dropLast_concat] at hmem
    exact nk_thd (nk_targs hn Y hmem) hY
  · have e : targs a ++ [.x 1, b ⋆ .x 1] = a0 :: a1 :: c :: Y :: T :: rest := by
      rw [← hargs]; simp [targs]
    have hbS : thd b ≠ .S := by
      rcases hab with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro e' <;> cases e'
    match hta : targs a, e with
    | [], e => simp at e
    | [_], e => simp at e
    | [_, _], e => simp at e
    | [p, q, s], e =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨-, -, rfl, -⟩ := e
      obtain ⟨f, rfl⟩ := targs_snoc (l := [p, q]) hta
      exact not_bad_rd x (bad_run hm ⟨rfl, f, b, hbS, Or.inl rfl⟩)
    | _ :: _ :: _ :: w :: l, e =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      exact nk_thd (nk_targs ha w (by rw [hta]; simp)) hY

end TagAfter
