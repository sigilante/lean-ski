import Ski.TagAfter

/-!
# HeadPersist: items keep their heads, for every pure-`S` head run (Goal O, closing gaps, part 1)

S-only head run `StallLaw.trun`; items = `targs` (the spine arguments).  A step `S a b c' r ↦ a c' (b c') r` opens
the front item `a` only.  General laws, for EVERY start term and every run (no letter, no layout).
PROVED.
* `persist` (HEAD PERSISTENCE; any atom `h` with `thdS h = false`, e.g. a variable `x j`): an `h`-headed item stays
  an `h`-headed item at every later time, unless it is opened, and then the run has stopped with head `h`.
* `count_step`, `count_step_le`, `count_run` (MULTIPLICITY, `nV j` = number of `x j`-headed items): one step gives
  `nV' + [a is x j-headed] = nV + nV (targs a)`; so the count rises only when the opened item `a` carries `x j`-headed
  items in its spine, and over a run it never drops except by the item opened at the stopping step.
* FRESH LAST DATUM (`x j ∉ t'`, start `t' (x j)`): `fresh_shape` — every reached term still has `x j` only as its
  last item, or the run passed a contact `S a b (x j) ↦ a (x j) (b (x j))` (`x j ∉ a, b`) and went on from there;
  `nV_pre`, `nV_contact`: both have exactly one `x j`-headed item; `fresh_one`: if every contact reached has a
  non-`S`-headed front item `a`, every reached term has at most one `x j`-headed item.
* `fresh_two` (kernel-checked datum): the hypothesis of `fresh_one` cannot be dropped.  `S (S (S S) S) S k` reaches
  `S k (S k) (k (S k) (S k))` in 4 steps: two `k`-headed items.  So "a fresh last datum has at most one item" is
  FALSE as a general law; it holds up to the first contact, and after it when the contact stops the run (`fresh_one`; only this direction is proved, and the bound can also hold after contacts that do not stop the run).
COROLLARIES.  `one_k1_arg_of_laws` re-derives `TagAfter.one_k1_arg` from `fresh_one` + `rd_contact` (head
persistence of the `R`-item and the `k0`-item forces a non-`S` front item at the contact), without `run_shape`.
`TagAfter.hasArg_step` is the one-step case of `persist`.
TAPECELL (decided: NOT corollaries).  `TapeCell.Arg` constrains the FUNCTION PART of every node `f (x r)` at any
depth (`f` variable-free), and `no_store_first` concerns the FIRST argument a continuation `C_a` receives when it
becomes the head.  Head persistence only tracks the heads of top-level items: it keeps a `C_a`-item `C_a`-headed but
says nothing about which arguments the item has collected (they are the `c'` appended when it plays `b`) nor about
nodes inside items, so neither `Arg` nor `no_store_first` follows.  `no_wrapped_first` is S19's ordering law under
ANY reduct (`VSteps`): it is stated for the head run, but its proof goes through the any-reduct law (`Routing.no_T`).
NOT CLAIMED.  Nothing about `K`, `I` heads (they stall in `trun`), full reduction, or universality.
-/

namespace HeadPersist

open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ occ_tstep)
open TagAfter (hasArg hasArg_step tstep_last trun_stop)

local infixl:100 " ⋆ " => Tm.app

/-! ## The head-persistence law -/

/-- **Head persistence** (any start term, any run, any non-`S` atom `h`, e.g. a variable): an item headed by `h`
stays an item headed by `h`, unless it is opened, and then the run has stopped with head `h`. -/
theorem persist {h : Tm} (hh : thdS h = false) : ∀ {n : Nat} {t u : Tm}, trun n t = some u → hasArg h t →
    thd u = h ∨ hasArg h u
  | 0, t, u, e, ha => by simp only [trun, Option.some.injEq] at e; subst e; exact Or.inr ha
  | n + 1, t, u, e, ha => by
    cases hs : thdS t with
    | false => simp [trun, hs] at e
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at e
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at e
        rcases hasArg_step hs h1 ha with hd | ha1
        · have h0 : thdS t₁ = false := by rw [TapeHead.thdS_thd, hd]; exact hh
          rw [trun_stop h0 e]; exact Or.inl hd
        · exact persist hh e ha1

theorem persist_var (j : Nat) {n : Nat} {t u : Tm} (e : trun n t = some u) (ha : hasArg (.x j) t) :
    thd u = .x j ∨ hasArg (.x j) u := persist rfl e ha

/-! ## The multiplicity law -/

/-- `v` is headed by the variable `x j`. -/
def isV (j : Nat) (v : Tm) : Bool := decide (thd v = .x j)

/-- The number of `x j`-headed items. -/
def nV (j : Nat) : List Tm → Nat
  | [] => 0
  | v :: l => cond (isV j v) 1 0 + nV j l

theorem nV_append (j : Nat) : ∀ (l₁ l₂ : List Tm), nV j (l₁ ++ l₂) = nV j l₁ + nV j l₂
  | [], l₂ => (Nat.zero_add _).symm
  | v :: l₁, l₂ => by
    show cond (isV j v) 1 0 + nV j (l₁ ++ l₂) = cond (isV j v) 1 0 + nV j l₁ + nV j l₂
    rw [nV_append j l₁ l₂, Nat.add_assoc]

/-- **Multiplicity, one step.**  `S a b c' r ↦ a c' (b c') r`: the count loses the opened front item `a` (if it is
`x j`-headed) and gains the `x j`-headed items of its spine; `b c'` keeps the head of `b`. -/
theorem count_step {j : Nat} {t t₁ a b c' : Tm} {r : List Tm} (hs : thdS t = true)
    (ht : targs t = a :: b :: c' :: r) (e : tstep t = some t₁) :
    nV j (targs t₁) + cond (isV j a) 1 0 = nV j (targs t) + nV j (targs a) := by
  rw [(TwinLaw.step_items hs ht e).2, ht, nV_append]
  show nV j (targs a) + (cond (isV j c') 1 0 + (cond (isV j b) 1 0 + nV j r)) + cond (isV j a) 1 0
    = cond (isV j a) 1 0 + (cond (isV j b) 1 0 + (cond (isV j c') 1 0 + nV j r)) + nV j (targs a)
  omega

/-- The count rises only when the opened front item carries `x j`-headed items in its spine. -/
theorem count_step_le {j : Nat} {t t₁ a b c' : Tm} {r : List Tm} (hs : thdS t = true)
    (ht : targs t = a :: b :: c' :: r) (e : tstep t = some t₁) (ha : nV j (targs a) = 0) :
    nV j (targs t₁) ≤ nV j (targs t) := by
  have := count_step (j := j) hs ht e; omega

/-- **Multiplicity over a run**: the count never drops, except by the one item opened at the last step (then the
run has stopped with head `x j`). -/
theorem count_run {j : Nat} : ∀ {n : Nat} {t u : Tm}, trun n t = some u →
    nV j (targs t) ≤ nV j (targs u) + cond (isV j u) 1 0
  | 0, t, u, e => by simp only [trun, Option.some.injEq] at e; subst e; exact Nat.le_add_right _ _
  | n + 1, t, u, e => by
    cases hs : thdS t with
    | false => simp [trun, hs] at e
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at e
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at e
        obtain ⟨a, b, c', r, ht⟩ := UnitLaw.three_items hs h1
        have hc := count_step (j := j) hs ht h1
        have hd : thd t₁ = thd a := (TwinLaw.step_items hs ht h1).1
        cases ha : isV j a with
        | true =>
          have hx : thd t₁ = .x j := hd.trans (of_decide_eq_true ha)
          have h0 : thdS t₁ = false := by rw [TapeHead.thdS_thd, hx]; rfl
          rw [trun_stop h0 e]
          have hu : isV j t₁ = true := decide_eq_true hx
          rw [ha] at hc; rw [hu]
          show _ ≤ _ + 1
          have : nV j (targs t) ≤ nV j (targs t₁) + 1 := by
            have := Nat.le_add_right (nV j (targs t)) (nV j (targs a))
            simp only [cond_true] at hc; omega
          exact this
        | false =>
          rw [ha] at hc
          have ih := count_run (j := j) e
          simp only [cond_false] at hc; omega

/-! ## A fresh last datum -/

/-- `x j` does not occur in `t`. -/
abbrev fr (j : Nat) (t : Tm) : Prop := occ j t = false

theorem fr_app {j : Nat} {f a : Tm} : fr j (f ⋆ a) ↔ fr j f ∧ fr j a := by
  simp [fr, occ, Bool.or_eq_false_iff]

theorem fr_thd {j : Nat} : ∀ {t : Tm}, fr j t → thd t ≠ .x j
  | .x i, h => by intro e; cases e; simp [fr, occ] at h
  | .app f _, h => fr_thd (t := f) (fr_app.1 h).1
  | .S, _ => by intro e; cases e
  | .K, _ => by intro e; cases e
  | .I, _ => by intro e; cases e

theorem fr_targs {j : Nat} : ∀ {t : Tm}, fr j t → ∀ v ∈ targs t, fr j v
  | .app f a, h, v, hv => by
    simp only [targs, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact fr_targs (fr_app.1 h).1 v hv
    · exact (fr_app.1 h).2
  | .S, _, v, hv | .K, _, v, hv | .I, _, v, hv | .x _, _, v, hv => by simp [targs] at hv

theorem nV_fr {j : Nat} : ∀ {l : List Tm}, (∀ v ∈ l, fr j v) → nV j l = 0
  | [], _ => rfl
  | v :: l, h => by
    show cond (isV j v) 1 0 + nV j l = 0
    rw [show isV j v = false from decide_eq_false (fr_thd (h v (List.mem_cons_self ..))),
      nV_fr (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    rfl

/-- `x j` is the last item and occurs nowhere else. -/
def PreV (j : Nat) (t : Tm) : Prop := ∃ t', t = t' ⋆ .x j ∧ fr j t'

/-- **Fresh last datum, shape** (any start `t' (x j)`, `x j ∉ t'`): every reached term still has `x j` as its only
occurrence, last; or the run passed a contact `S a b (x j) ↦ a (x j) (b (x j))` (`x j ∉ a, b`) and went on from
there. -/
theorem fresh_shape {j : Nat} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → PreV j t →
    PreV j u ∨ ∃ a b m k, trun m t = some (.S ⋆ a ⋆ b ⋆ .x j) ∧ fr j a ∧ fr j b ∧
      trun k (a ⋆ .x j ⋆ (b ⋆ .x j)) = some u
  | 0, t, u, e, hp => by simp only [trun, Option.some.injEq] at e; subst e; exact Or.inl hp
  | n + 1, t, u, e, hp => by
    cases hs : thdS t with
    | false => simp [trun, hs] at e
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at e
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at e
        obtain ⟨t', rfl, hn⟩ := hp
        rcases tstep_last h1 with ⟨t'', h2, rfl⟩ | ⟨y, z, rfl, rfl⟩
        · have hn' : fr j t'' := by
            cases e' : occ j t'' with
            | false => exact e'
            | true => have := occ_tstep j h2 e'; rw [hn] at this; cases this
          rcases fresh_shape e ⟨t'', rfl, hn'⟩ with hu | ⟨a, b, m, k, hm, ha, hb, hk⟩
          · exact Or.inl hu
          · refine Or.inr ⟨a, b, m + 1, k, ?_, ha, hb, hk⟩
            simp only [trun, hs, h1, if_true, Option.bind_some]; exact hm
        · obtain ⟨hy, hz⟩ := fr_app.1 hn
          exact Or.inr ⟨y, z, 0, n, rfl, (fr_app.1 hy).2, hz, e⟩

theorem isV_self (j : Nat) : isV j (.x j) = true := decide_eq_true rfl

theorem nV_pre {j : Nat} {u : Tm} (h : PreV j u) : nV j (targs u) = 1 := by
  obtain ⟨t', rfl, hn⟩ := h
  show nV j (targs t' ++ [.x j]) = 1
  rw [nV_append, nV_fr (fr_targs hn)]
  show 0 + (cond (isV j (.x j)) 1 0 + 0) = 1
  rw [isV_self]; rfl

theorem nV_contact {j : Nat} {a b : Tm} (ha : fr j a) (hb : fr j b) :
    nV j (targs (a ⋆ .x j ⋆ (b ⋆ .x j))) = 1 := by
  show nV j (targs a ++ [.x j] ++ [b ⋆ .x j]) = 1
  rw [nV_append, nV_append, nV_fr (fr_targs ha)]
  have hb' : isV j (b ⋆ .x j) = false := decide_eq_false (show thd (b ⋆ .x j) ≠ .x j from fr_thd (t := b) hb)
  show 0 + (cond (isV j (.x j)) 1 0 + 0) + (cond (isV j (b ⋆ .x j)) 1 0 + 0) = 1
  rw [isV_self, hb']; rfl

/-- **Fresh last datum, one item.**  If every contact `S a b (x j)` reached has a front item `a` that is not
`S`-headed (so the run stops at the contact), every reached term has at most one `x j`-headed item. -/
theorem fresh_one {j : Nat} {t u : Tm} {n : Nat} (hp : PreV j t) (e : trun n t = some u)
    (H : ∀ a b m, trun m t = some (.S ⋆ a ⋆ b ⋆ .x j) → thdS a = false) : nV j (targs u) ≤ 1 := by
  rcases fresh_shape e hp with hu | ⟨a, b, m, k, hm, ha, hb, hk⟩
  · rw [nV_pre hu]; exact Nat.le_refl 1
  · have h0 : thdS (a ⋆ .x j ⋆ (b ⋆ .x j)) = false := H a b m hm
    rw [trun_stop h0 hk, nV_contact ha hb]; exact Nat.le_refl 1

/-- The hypothesis of `fresh_one` cannot be dropped: from `S (S (S S) S) S k` (`k = x 1` fresh, last) the run
reaches, in 4 steps, a term with TWO `k`-headed items (`k` and `k (S k) (S k)`).  The contact's front item
`S (S S) S` is `S`-headed; opening `S k` later releases a second `k`. -/
theorem fresh_two : trun 4 (.S ⋆ (.S ⋆ (.S ⋆ .S) ⋆ .S) ⋆ .S ⋆ .x 1) =
    some (.S ⋆ .x 1 ⋆ (.S ⋆ .x 1) ⋆ (.x 1 ⋆ (.S ⋆ .x 1) ⋆ (.S ⋆ .x 1))) := rfl

theorem fresh_two_count : nV 1 (targs (.S ⋆ .x 1 ⋆ (.S ⋆ .x 1) ⋆ (.x 1 ⋆ (.S ⋆ .x 1) ⋆ (.S ⋆ .x 1)))) = 2 := by
  decide

/-! ## `TagAfter.one_k1_arg` as a corollary -/

/-- In the read `rd0 x`, every contact `S a b k1` has a front item `a` headed by `R` or `k0` (head persistence of
the `R`-item and the `k0`-item). -/
theorem rd_contact {x a b : Tm} {m : Nat} (hm : trun m (TagAfter.rd0 x) = some (.S ⋆ a ⋆ b ⋆ .x 1)) :
    thdS a = false := by
  have hR := persist_var 7 hm ⟨.x 7, by simp [Interleave.rd, targs], rfl⟩
  have hK := persist_var 0 hm ⟨.x 0, by simp [Interleave.rd, targs], rfl⟩
  rcases hR with hR | ⟨v, hv, hv7⟩
  · cases hR
  rcases hK with hK | ⟨w, hw, hw0⟩
  · cases hK
  simp only [targs, List.nil_append, List.cons_append, List.mem_cons] at hv hw
  rcases hv with rfl | rfl | rfl | hv
  · rw [TapeHead.thdS_thd, hv7]; rfl
  · rcases hw with rfl | rfl | rfl | hw
    · rw [TapeHead.thdS_thd, hw0]; rfl
    · rw [hv7] at hw0; cases hw0
    · cases hw0
    · simp at hw
  · cases hv7
  · simp at hv

theorem isK1_eq (v : Tm) : TagAfter.isK1 v = isV 1 v := by
  unfold TagAfter.isK1 isV
  split
  · next e => simp [e]
  · next hne => simp_all

theorem nK1_eq : ∀ l : List Tm, TagAfter.nK1 l = nV 1 l
  | [] => rfl
  | v :: l => by
    show cond (TagAfter.isK1 v) 1 0 + TagAfter.nK1 l = cond (isV 1 v) 1 0 + nV 1 l
    rw [isK1_eq, nK1_eq l]

/-- **`TagAfter.one_k1_arg` from the general laws**: `fresh_one` (fresh last datum `k1`) with `rd_contact` (head
persistence).  No use of `TagAfter.run_shape`. -/
theorem one_k1_arg_of_laws {x : Tm} (px : ChainGate.ps x = true) {n : Nat} {u : Tm}
    (h : trun n (TagAfter.rd0 x) = some u) : TagAfter.nK1 (targs u) ≤ 1 := by
  rw [nK1_eq]
  exact fresh_one (TagAfter.pre_rd px) h (fun _ _ _ hm => rd_contact hm)

end HeadPersist
