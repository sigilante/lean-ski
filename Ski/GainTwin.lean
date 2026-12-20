import Ski.Conserve
import Ski.CrossItem
import Ski.Dilemma
import Ski.GainDup
open Term

/-!
# GainTwin: a gained layer is born next to its residue, and every gain needs a sink on the stack

GOAL J, the lemma between `Conserve` and the theorem.  `Conserve.conserve_iff` reduces the degree theorem (and, via `ClassTwoK`, single-orbit class two) for every
checked `Visible` `KCert` to LAYER CONSERVATION: every checked block writes each non-driver slot back with as many
layers as it read (`wrAt j = rdAt j`).  This module attacks one block of one phase with the driver variable at the
head of the template, for a non-driver slot `j` whose context acts as `u ↦ L ⋆ u` (an ARGUMENT-POSITION
SINGLE-HOLE context; the theorems need only `L` free of `x j`, and `L` is closed in every instance) and whose variable
occurs in the template only as BARE items (`BareOnly`).

WHAT IS PROVED (axioms `propext`, `Quot.sound` only; `check` imposes no pure-S restriction and none is used).
* `wrap_birth` (sharpening `SelfCall.item_origin`): an item of a reduct of `t`, or an argument subterm of one,
  that is not an argument subterm of `t` is a wrap `b ⋆ c` BORN at a definite step `m`: the state at time `m` is
  `S`-headed with items `a :: b :: c :: R` and steps.  So by `GainDup.dup_adjacent` the bare copy `c` (the
  RESIDUE) stands at index `|targs a|` of the next state and the wrap at `|targs a| + 1`, immediately behind it.
* `nv j t`: the number of ITEMS (spine arguments) of `t` that carry `x j`.  `nv_step`: a step whose new head does
  not carry `x j` never lowers `nv`, and raises it by at least one when `c` carries `x j` and `b` does not
  (`b1_le_nvl_targs`: a carrier `a` with a non-carrying head carries through an item).  `nv_run`: along a run
  ending with a head free of `x j` (every intermediate head is `S`), `nv` never falls; `nv_run_gain`: one such
  step inside the run adds one.  `nv_layers`: if `lay L Y (d + 1)` (`L` applied `d + 1` times to `Y`, `Y`
  carrying `x j`, `L` not) is an item of the end, the end's head is free of `x j`, and no `lay L Y (e + 1)` is an argument subterm of the start,
  then `nv` grows by at least `d + 1` along the run (each layer is born at its own step, with its residue
  `lay L Y e` an item at that time; induction on `d` along the chain of births).
* THE BLOCK.  `not_argSub_lay`: under `BareOnly`, no `lay L (sr j) (d + 1)` is an argument subterm of the block
  start (the only items carrying `x j` are copies of the read form `sr j`, smaller than any extra layer).
  `gain_born`: if the block test passes and `wr j > rd j`, the written form `sw j = lay L (sr j) (wr − rd)` is
  born as the wrap `L ⋆ lay L (sr j) (wr − rd − 1)` at a step `S a L c R → a c (L c) R` of the block run, the
  residue `c = lay L (sr j) (wr − rd − 1)` at index `|targs a|` and the new layer right behind it.
  `gain_le_sink` (THE BOUND): `wr j − rd j ≤ sinkl j k zn (targs top) + nvl j push`: the gain of slot `j` is at
  most the number of SINK positions, the template positions of `Z` whose written `zn` brings `x j` in
  (`sinkl`, counting template ITEMS (not occurrences) that carry `x k` but not `x j`, when `zn` carries `x j`) plus the
  push items carrying `x j`.  Proof: `nv` of the block start is the number of template items carrying `x j`
  (`nv_blockStart`), `nv` of the block end is at most that plus the sinks (`nv_blockEnd_le`), and `nv_layers`
  puts `wr − rd` between them.
  `wr_eq_rd_of_no_sink`, `conserveAt_of_bare_arg`: with no sink (`zn` free of `x j` or no `Z` position off `j`,
  and `push` free of `x j`) a passing block conserves slot `j`; for a checked certificate whose phase `i` has the
  driver at the head, every non-driver slot of argument-position single-hole context, bare-only, with no sink,
  gives `ConserveAt c i`.
* INSTANCES (`decide` and the theorems).  `OrbitImage.CBlock.cb`: the gain `wr 1 − rd 1 = 1`, the sink is `Z`
  (`zn = Y (S Y)`, one `Z` position; `cb_sink`), `gain_le_sink` holds with equality (`cb_gain_le_sink`), and the
  birth is step 0 with residue `Y` at index 1 and the layer `S Y` at index 2 (`Dilemma.cb_birth`; `cb_born`).
  The three instance certificates `Ex15.c15`, `Ex39.c39`, `ofMulti Ex21.c21` each push, at phase 0, items
  carrying slot 1 (`Y`), so the no-sink hypothesis fails for slot 1 at phase 0: `c15_sink` (four push items carry
  `Y`; no `Z` sink), `c39_sink` (four push items carry `Y`), `c21_sink` (one push item carries `Y`; other phases
  are not checked here).  The constructed `OrbitCouple.c3` (`Breed3`, not one of the three and not `HeadSy`) pushes
  one item carrying its third slot at phase 0 (`c3_sink`).  So none of these four certificates is a member of the
  no-sink corollary; nothing is proved about other certificates.  c15, c39, c21 are `HeadSy` and `Visible`, so `Conserve.conserve_of_headSy` applies to them (the
  theorems on record, `Conserve.conserve15/39/21`, are by `decide`); slot 2 of phase 0 of c3 is conserved (`c3_sink`).

THE OBSTACLE (what remains for Goal J, stated precisely).  The block-local argument ends at `gain_le_sink`.  A
gain's residue is a copy of the slot at the read depth (`lay L (sr j) 0 = sr j` when `wr = rd + 1`), and it must
reach the stack through `zn` or `push`; but a CONSERVING block may push such copies too (`c15` pushes four items
carrying `Y`; `c3` pushes one carrying its constant third slot), so nothing block-local separates a gain's residue
from legitimate junk, and the occurrence count of `x j` (`GainDup.cnt`) cannot see `wr − rd` at all.  No checked
`Visible` certificate with a gain is known (`CoupledDesign`), and this module does not exclude one: a block that
gains on a bare slot and pushes the residue, with the twin conserved, passes every block-level test proved here;
whether the frame (the twin's refill, `OrbitLaw.twin`, `VarLaw.src_ne_drv`) and cycle closure forbid it is the
open core.  Also not covered: holes in function position (`[·] ⋆ c0`: the residue is the closed `c0`, which does
not carry `x j`, so `nv` does not move — `CoupledDesign` d1–d3); slots mentioned inside compound items; contexts
with several holes; templates whose head is not the driver variable.

NOT CLAIMED.  Nothing about universality, census classes, decidability, or certificates outside the hypotheses.
`Conserve c` for every checked `Visible` `KCert` remains open.
-/

namespace GainTwin
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open MultiCounter
open MultiCert (itrT)
open OrbitImage (hasVar NonDeg)
open OrbitImage.VarLaw (occ occ_app occ_itrT occ_itrT_inv occ_subst occ_subst_of)
open OrbitImage.OrbitCouple (sr sw b1 trun_add occ_ton_inv targs_free hasVar_of_occ)
open RoundCert (subst fill)
open SelfCall (ArgSub Desc argSub_of_targs argSub_app_inv)
open CrossItem (sw_lt sr_lt sw_k occ_sw_inv occ_sr_inv occ_sw_self targs_subst)
open TwinLaw (step_items eq_ton)

local infixl:100 " ⋆ " => Tm.app

/-! ## Items carrying a variable -/

/-- The number of items of a list that carry `x j`. -/
def nvl (j : Nat) : List Tm → Nat
  | [] => 0
  | a :: l => b1 (occ j a) + nvl j l

/-- The number of items (spine arguments) of `t` that carry `x j`. -/
def nv (j : Nat) (t : Tm) : Nat := nvl j (targs t)

theorem b1_true : b1 true = 1 := rfl
theorem b1_false : b1 false = 0 := rfl
theorem b1_or_le (x y : Bool) : b1 x ≤ b1 (x || y) := by cases x <;> cases y <;> decide

theorem nvl_append (j : Nat) : ∀ (l m : List Tm), nvl j (l ++ m) = nvl j l + nvl j m
  | [], m => by show nvl j m = 0 + nvl j m; omega
  | a :: l, m => by
    show b1 (occ j a) + nvl j (l ++ m) = b1 (occ j a) + nvl j l + nvl j m
    rw [nvl_append j l m]; omega

theorem nvl_pos_of_mem {j : Nat} : ∀ {l : List Tm} {a : Tm}, a ∈ l → occ j a = true → 1 ≤ nvl j l
  | _ :: l, a, .head _, h => by
    show 1 ≤ b1 (occ j a) + nvl j l
    rw [h]; have := b1_true; omega
  | b :: l, a, .tail _ hl, h => by
    show 1 ≤ b1 (occ j b) + nvl j l
    have := nvl_pos_of_mem hl h; omega

theorem exists_of_nvl_pos {j : Nat} : ∀ {l : List Tm}, 1 ≤ nvl j l → ∃ a ∈ l, occ j a = true
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | a :: l, h => by
    cases ha : occ j a with
    | true => exact ⟨a, .head _, ha⟩
    | false =>
      have e : nvl j (a :: l) = b1 (occ j a) + nvl j l := rfl
      rw [e, ha] at h
      have h' : 1 ≤ nvl j l := by have := b1_false; omega
      obtain ⟨b, hb, hb'⟩ := exists_of_nvl_pos h'
      exact ⟨b, .tail _ hb, hb'⟩

theorem nvl_map_eq {j : Nat} (f : Tm → Tm) : ∀ (l : List Tm), (∀ a ∈ l, occ j (f a) = occ j a) →
    nvl j (l.map f) = nvl j l
  | [], _ => rfl
  | a :: l, h => by
    show b1 (occ j (f a)) + nvl j (l.map f) = b1 (occ j a) + nvl j l
    rw [h a (.head _), nvl_map_eq f l (fun b hb => h b (.tail _ hb))]

theorem nvl_zero {j : Nat} : ∀ (l : List Tm), (∀ a ∈ l, occ j a = false) → nvl j l = 0
  | [], _ => rfl
  | a :: l, h => by
    show b1 (occ j a) + nvl j l = 0
    rw [h a (.head _), nvl_zero l (fun b hb => h b (.tail _ hb))]; rfl

/-- A term whose head does not carry `x j` carries `x j` only through one of its items. -/
theorem b1_le_nvl_targs (j : Nat) (a : Tm) (h : occ j (thd a) = false) : b1 (occ j a) ≤ nvl j (targs a) := by
  cases ha : occ j a with
  | false => exact Nat.zero_le _
  | true =>
    have ha' : occ j (ton (thd a) (targs a)) = true := by rw [← eq_ton a]; exact ha
    rcases occ_ton_inv j (targs a) (thd a) ha' with h1 | ⟨y, hy, h2⟩
    · rw [h] at h1; cases h1
    · exact nvl_pos_of_mem hy h2

/-! ## The count along the run -/

/-- **One step.**  With items `a b c R` and a new head free of `x j`: `nv` does not fall, and rises by at least one
when `c` carries `x j` and `b` does not. -/
theorem nv_step {j : Nat} {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (hh : occ j (thd t₁) = false) :
    nv j t ≤ nv j t₁ ∧ (occ j c = true → occ j b = false → nv j t + 1 ≤ nv j t₁) := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  have ha : b1 (occ j a) ≤ nvl j (targs a) := b1_le_nvl_targs j a (by rw [← h1]; exact hh)
  have e1 : nv j t = b1 (occ j a) + (b1 (occ j b) + (b1 (occ j c) + nvl j R)) := by
    show nvl j (targs t) = _; rw [ht]; rfl
  have e2 : nv j t₁ = nvl j (targs a) + (b1 (occ j c) + (b1 (occ j b || occ j c) + nvl j R)) := by
    show nvl j (targs t₁) = _; rw [h2, nvl_append]; rfl
  refine ⟨?_, fun hc hb => ?_⟩
  · have := b1_or_le (occ j b) (occ j c); omega
  · rw [hc, hb] at e1 e2
    have e3 : b1 (false || true) = 1 := rfl
    have := b1_true; have := b1_false
    omega

theorem thd_free_of_run {j : Nat} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → occ j (thd u) = false →
    occ j (thd t) = false
  | 0, t, u, h, hu => by simp only [trun, Option.some.injEq] at h; subst h; exact hu
  | n + 1, t, u, h, _ => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true => rw [GainDup.thd_of_thdS t hs]; rfl

/-- **Along a run** that ends with a head free of `x j`, `nv j` never falls. -/
theorem nv_run {j : Nat} : ∀ (n : Nat) {t u : Tm}, trun n t = some u → occ j (thd u) = false → nv j t ≤ nv j u
  | 0, t, u, h, _ => by simp only [trun, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | n + 1, t, u, h, hu => by
    rw [FrontHeight.trun_succ'] at h
    cases e : trun 1 t with
    | none => rw [e] at h; exact nomatch h
    | some t₁ =>
      rw [e] at h
      have e' := e
      rw [FrontHeight.trun_one] at e'
      have hs : thdS t = true := by
        cases hs : thdS t
        · rw [hs] at e'; exact nomatch e'
        · rfl
      rw [hs, if_pos rfl] at e'
      obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs e'
      have h1 : occ j (thd t₁) = false := thd_free_of_run h hu
      exact Nat.le_trans (nv_step hs ht e' h1).1 (nv_run n h hu)

theorem trun_step_succ {m : Nat} {t u' u'' : Tm} (hm : trun m t = some u') (hs : thdS u' = true)
    (hst : tstep u' = some u'') : trun (m + 1) t = some u'' := by
  rw [trun_add 1 m t, hm]
  show trun 1 u' = some u''
  rw [FrontHeight.trun_one, hs, if_pos rfl]; exact hst

/-- **A gaining step inside a run adds one** (from the stepped state to the end). -/
theorem nv_run_gain {j : Nat} {t u' u'' u a b c : Tm} {R : List Tm} {m n : Nat} (hm : trun m t = some u')
    (hs : thdS u' = true) (ht : targs u' = a :: b :: c :: R) (hst : tstep u' = some u'') (hn : trun n t = some u)
    (hmn : m + 1 ≤ n) (hh : occ j (thd u) = false) (hc : occ j c = true) (hb : occ j b = false) :
    nv j u' + 1 ≤ nv j u := by
  have h1 : trun (m + 1) t = some u'' := trun_step_succ hm hs hst
  have h2 : trun (n - (m + 1)) u'' = some u := by
    rw [show n = (m + 1) + (n - (m + 1)) by omega, trun_add, h1] at hn
    exact hn
  have s2 := (nv_step hs ht hst (thd_free_of_run h2 hh)).2 hc hb
  have s3 : nv j u'' ≤ nv j u := nv_run _ h2 hh
  omega

/-! ## Birth of a wrap, with positions -/

/-- `x` is born as the wrap of the step at time `m` of the run from `t`: the state at time `m` is `S`-headed with
items `a :: b :: c :: R`, `x = b ⋆ c`, and the step is taken. -/
def BornAt (t : Tm) (m : Nat) (x : Tm) : Prop :=
  ∃ u' a b c R, trun m t = some u' ∧ thdS u' = true ∧ targs u' = a :: b :: c :: R ∧ x = b ⋆ c ∧
    ∃ u'', tstep u' = some u'' ∧ trun (m + 1) t = some u''

/-- **Birth of a wrap** (`SelfCall.item_origin` with the step recorded).  Every item of a reduct of `t`, and every
argument subterm of one, is an argument subterm of `t` or is born as the wrap of some earlier step. -/
theorem wrap_birth (t : Tm) : ∀ (n : Nat) (u : Tm), trun n t = some u → ∀ x, Desc x u →
    ArgSub x t ∨ ∃ m, m < n ∧ BornAt t m x
  | 0, u, h, x, hx => by
    simp only [trun, Option.some.injEq] at h; subst h
    rcases hx with h1 | ⟨y, hy, h1⟩
    · exact Or.inl (argSub_of_targs _ _ h1)
    · exact Or.inl (h1.trans (argSub_of_targs _ _ hy))
  | n + 1, u, h, x, hx => by
    obtain ⟨u', hu', hs, hst⟩ := TwinLaw.trun_last n h
    obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs hst
    obtain ⟨_, hitems⟩ := step_items hs ht hst
    have ha : a ∈ targs u' := by rw [ht]; exact .head _
    have hb : b ∈ targs u' := by rw [ht]; exact .tail _ (.head _)
    have hc : c ∈ targs u' := by rw [ht]; exact .tail _ (.tail _ (.head _))
    have hR : ∀ y ∈ R, y ∈ targs u' := fun y hy => by rw [ht]; exact .tail _ (.tail _ (.tail _ hy))
    have lift : ∀ y, Desc y u' → ArgSub y t ∨ ∃ m, m < n + 1 ∧ BornAt t m y := fun y hy =>
      Or.elim (wrap_birth t n u' hu' y hy) Or.inl
        (fun ⟨m, hm, rest⟩ => Or.inr ⟨m, Nat.lt_succ_of_lt hm, rest⟩)
    rcases hx with h1 | ⟨y, hy, h1⟩
    · rw [hitems] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · exact lift x (Or.inr ⟨a, ha, argSub_of_targs a x h1⟩)
      · rcases List.mem_cons.1 h1 with e1 | h1
        · rw [e1]; exact lift c (Or.inl hc)
        · rcases List.mem_cons.1 h1 with e2 | h1
          · exact Or.inr ⟨n, Nat.lt_succ_self n, u', a, b, c, R, hu', hs, ht, e2, u, hst, h⟩
          · exact lift x (Or.inl (hR x h1))
    · rw [hitems] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact lift x (Or.inr ⟨a, ha, h1.trans (argSub_of_targs a y hy)⟩)
      · rcases List.mem_cons.1 hy with e1 | hy
        · rw [e1] at h1; exact lift x (Or.inr ⟨c, hc, h1⟩)
        · rcases List.mem_cons.1 hy with e2 | hy
          · rw [e2] at h1
            rcases argSub_app_inv h1 with h3 | h3 | h3
            · rw [h3]; exact lift c (Or.inl hc)
            · exact lift x (Or.inr ⟨b, hb, h3⟩)
            · exact lift x (Or.inr ⟨c, hc, h3⟩)
          · exact lift x (Or.inr ⟨y, hR y hy, h1⟩)

/-! ## Layers -/

/-- `L` wrapped `d` times around `Y`. -/
def lay (L Y : Tm) : Nat → Tm
  | 0 => Y
  | d + 1 => L ⋆ lay L Y d

theorem occ_lay {j : Nat} {L Y : Tm} (hY : occ j Y = true) : ∀ d, occ j (lay L Y d) = true
  | 0 => hY
  | d + 1 => occ_app.2 (Or.inr (occ_lay hY d))

theorem sz_lay_le (L Y : Tm) : ∀ d, SelfCall.sz Y ≤ SelfCall.sz (lay L Y d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show SelfCall.sz Y ≤ SelfCall.sz L + SelfCall.sz (lay L Y d) + 1
    have := sz_lay_le L Y d; omega

/-- **Layers along the run.**  If `lay L Y (d + 1)` is an item of the end (`Y` carrying `x j`, `L` not), no extra
layer is an argument subterm of the start, and the end's head is free of `x j`, then `nv j` grows by at least
`d + 1` along the run: every layer is born at its own step, and the residue `lay L Y e` is an item at that time. -/
theorem nv_layers {j : Nat} {L Y t : Tm} (hL : occ j L = false) (hY : occ j Y = true)
    (hnot : ∀ d, ¬ ArgSub (lay L Y (d + 1)) t) :
    ∀ (d n : Nat) {u : Tm}, trun n t = some u → occ j (thd u) = false → Desc (lay L Y d) u →
      nv j t + d ≤ nv j u
  | 0, n, u, hn, hu, _ => by have := nv_run n hn hu; omega
  | d + 1, n, u, hn, hu, hx => by
    rcases wrap_birth t n u hn _ hx with h1 | ⟨m, hm, u', a, bb, cc, R, hm', hs, ht, e, u'', hst, _⟩
    · exact absurd h1 (hnot d)
    · have e' : L ⋆ lay L Y d = bb ⋆ cc := e
      injection e' with eb ec
      have hc : cc ∈ targs u' := by rw [ht]; exact .tail _ (.tail _ (.head _))
      have hcj : occ j cc = true := by rw [← ec]; exact occ_lay hY d
      have hbj : occ j bb = false := by rw [← eb]; exact hL
      have ih := nv_layers hL hY hnot d m hm' (by rw [GainDup.thd_of_thdS u' hs]; rfl) (by rw [ec]; exact Or.inl hc)
      have g := nv_run_gain hm' hs ht hst hn hm hu hcj hbj
      omega

/-! ## Argument subterms -/

theorem argSub_ton_inv {x h : Tm} : ∀ (l : List Tm), ArgSub x (ton h l) → ArgSub x h ∨ ∃ y ∈ l, x = y ∨ ArgSub x y
  | [], hx => Or.inl hx
  | a :: l, hx => by
    rcases argSub_ton_inv l hx with h1 | ⟨y, hy, h2⟩
    · rcases argSub_app_inv h1 with h3 | h3 | h3
      · exact Or.inr ⟨a, .head _, Or.inl h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨a, .head _, Or.inr h3⟩
    · exact Or.inr ⟨y, .tail _ hy, h2⟩

theorem argSub_is_app {x y : Tm} (h : ArgSub x y) : ∃ f a, y = f ⋆ a := by
  cases h with
  | arg _ _ => exact ⟨_, _, rfl⟩
  | left _ _ => exact ⟨_, _, rfl⟩
  | right _ _ => exact ⟨_, _, rfl⟩

theorem thd_ne_app : ∀ (t f a : Tm), thd t ≠ f ⋆ a
  | .app g b, f, a, h => thd_ne_app g f a h
  | .S, _, _, h | .K, _, _, h | .I, _, _, h | .x _, _, _, h => by cases h

/-- An argument subterm of `t` is an item of `t` or an argument subterm of an item. -/
theorem argSub_inv {x t : Tm} (h : ArgSub x t) : ∃ y ∈ targs t, x = y ∨ ArgSub x y := by
  have h' : ArgSub x (ton (thd t) (targs t)) := by rw [← eq_ton t]; exact h
  rcases argSub_ton_inv _ h' with h1 | h1
  · obtain ⟨f, a, e⟩ := argSub_is_app h1
    exact absurd e (thd_ne_app t f a)
  · exact h1

/-! ## The block -/

section Block
variable (c : KCert) (p : Phase)

theorem thd_subst (σ : Nat → Tm) : ∀ t : Tm, thd (subst σ t) = thd (subst σ (thd t))
  | .app f _ => by show thd (subst σ f) = _; exact thd_subst σ f
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl

/-- A context acting as `u ↦ L ⋆ u` keeps its hole. -/
theorem hasVar_of_action {j : Nat} {L : Tm} (hcx : ∀ u, fill (c.cx j) u = L ⋆ u) : hasVar (c.cx j) = true := by
  have h : occ j (fill (c.cx j) (.x j)) = true := by
    rw [hcx]; exact occ_app.2 (Or.inr (by show decide (j = j) = true; exact decide_eq_true rfl))
  obtain ⟨l, hl, _⟩ := occ_subst j _ _ h
  exact hasVar_of_occ l hl

/-- Iterating an argument-position single-hole context is wrapping `L`. -/
theorem itrT_lay {j : Nat} {L : Tm} (hcx : ∀ u, fill (c.cx j) u = L ⋆ u) (r : Nat) :
    ∀ d, itrT (c.cx j) (.x j) (r + d) = lay L (itrT (c.cx j) (.x j) r) d
  | 0 => rfl
  | d + 1 => by
    show fill (c.cx j) (itrT (c.cx j) (.x j) (r + d)) = L ⋆ lay L (itrT (c.cx j) (.x j) r) d
    rw [hcx, itrT_lay hcx r d]

theorem occ_x_self (j : Nat) : occ j (.x j) = true := by
  show decide (j = j) = true; exact decide_eq_true rfl

/-- The read substitution preserves "carries `x j`" (hole-keeping context). -/
theorem occ_sr_eq {j : Nat} (hj : j < c.k) (hv : hasVar (c.cx j) = true) (u : Tm) :
    occ j (subst (sr c p) u) = occ j u := by
  cases hu : occ j u with
  | true =>
    exact occ_subst_of j _ u j hu (by rw [sr_lt c p hj]; exact occ_itrT j _ _ hv (occ_x_self j) _)
  | false =>
    cases h : occ j (subst (sr c p) u) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l, hl, h2⟩ := occ_subst j _ u h
      have e := occ_sr_inv c p hj h2
      subst e
      rw [hu] at hl; cases hl

/-- A written item carries `x j` only from `x j` itself or from `Z` with `zn` carrying `x j`. -/
theorem occ_sw_of {j : Nat} (u : Tm) (h : occ j (subst (sw c p) u) = true) :
    occ j u = true ∨ (occ c.k u = true ∧ occ j p.zn = true) := by
  obtain ⟨l, hl, h2⟩ := occ_subst j _ u h
  by_cases hlk : l = c.k
  · subst hlk; rw [sw_k] at h2; exact Or.inr ⟨hl, h2⟩
  · have e := occ_sw_inv c p hlk h2
    subst e; exact Or.inl hl

/-- The SINK count: the template positions where the written `zn` brings `x j` in — items that carry `x k` and not
`x j`, counted when `zn` carries `x j`. -/
def sinkl (j k : Nat) (zn : Tm) : List Tm → Nat
  | [] => 0
  | u :: l => b1 (!occ j u && occ k u && occ j zn) + sinkl j k zn l

theorem nvl_map_sw_le {j : Nat} : ∀ (l : List Tm),
    nvl j (l.map (subst (sw c p))) ≤ nvl j l + sinkl j c.k p.zn l
  | [] => Nat.le_refl _
  | u :: l => by
    show b1 (occ j (subst (sw c p) u)) + nvl j (l.map (subst (sw c p))) ≤
      b1 (occ j u) + nvl j l + (b1 (!occ j u && occ c.k u && occ j p.zn) + sinkl j c.k p.zn l)
    have ih := nvl_map_sw_le (j := j) l
    have hu : b1 (occ j (subst (sw c p) u)) ≤ b1 (occ j u) + b1 (!occ j u && occ c.k u && occ j p.zn) := by
      cases h : occ j (subst (sw c p) u) with
      | false => exact Nat.zero_le _
      | true =>
        rcases occ_sw_of c p u h with h1 | ⟨h1, h2⟩
        · rw [h1]; exact Nat.le_add_right _ _
        · cases hu' : occ j u with
          | true => exact Nat.le_add_right _ _
          | false => rw [h1, h2]; show b1 true ≤ b1 false + b1 true; exact Nat.le_add_left _ _
    omega

theorem targs_blockStart_head (hhd : thd p.top = .x p.drv) :
    targs (c.blockStart p) = targs (sr c p p.drv) ++ (targs p.top).map (subst (sr c p)) := by
  show targs (subst (sr c p) p.top) = _
  rw [targs_subst, hhd]; rfl

/-- `nv` at the block start: the template items carrying `x j` (the driver's layer carries none). -/
theorem nv_blockStart {j : Nat} (hj : j < c.k) (hjd : j ≠ p.drv) (hhd : thd p.top = .x p.drv)
    (hv : hasVar (c.cx j) = true) : nv j (c.blockStart p) = nvl j (targs p.top) := by
  show nvl j (targs (c.blockStart p)) = _
  rw [targs_blockStart_head c p hhd, nvl_append, nvl_map_eq _ _ (fun u _ => occ_sr_eq c p hj hv u)]
  have h0 : nvl j (targs (sr c p p.drv)) = 0 := by
    apply nvl_zero
    apply targs_free
    cases h : occ j (sr c p p.drv) with
    | false => rfl
    | true => exact absurd (occ_sr_inv c p hj h) hjd
  rw [h0]; omega

/-- `nv` at the block end: at most the template items carrying `x j`, plus the sinks. -/
theorem nv_blockEnd_le {j : Nat} (hd : p.drv < c.k) (hw0 : p.wrAt p.drv = 0) (hhd : thd p.top = .x p.drv) :
    nv j (c.blockEnd p) ≤ nvl j (targs p.top) + sinkl j c.k p.zn (targs p.top) + nvl j p.push := by
  show nvl j (targs (c.blockEnd p)) ≤ _
  rw [CrossItem.targs_blockEnd_head c p hd hw0 hhd, nvl_append]
  have := nvl_map_sw_le c p (j := j) (targs p.top)
  omega

theorem thd_blockEnd (hd : p.drv < c.k) (hw0 : p.wrAt p.drv = 0) (hhd : thd p.top = .x p.drv) :
    thd (c.blockEnd p) = .x p.drv := by
  show thd (ton (subst (sw c p) p.top) p.push) = _
  rw [StallLaw.thd_ton, thd_subst, hhd]
  show thd (sw c p p.drv) = _
  rw [sw_lt c p hd, hw0]; rfl

/-- **No extra layer in the block start.**  Under `BareOnly`, no `lay L (sr j) (d + 1)` is an argument subterm of
the block start: the items carrying `x j` are the copies of `sr j`, which are smaller. -/
theorem not_argSub_lay {j : Nat} {L : Tm} (hj : j < c.k) (hjd : j ≠ p.drv)
    (hhd : thd p.top = .x p.drv) (hcx : ∀ u, fill (c.cx j) u = L ⋆ u)
    (hbare : ∀ u ∈ targs p.top, occ j u = true → u = .x j) (d : Nat) :
    ¬ ArgSub (lay L (sr c p j) (d + 1)) (c.blockStart p) := by
  intro hx
  have hv := hasVar_of_action c hcx
  have hY : occ j (sr c p j) = true := by rw [sr_lt c p hj]; exact occ_itrT j _ _ hv (occ_x_self j) _
  have hX : occ j (lay L (sr c p j) (d + 1)) = true := occ_lay hY _
  obtain ⟨y, hy, h1⟩ := argSub_inv hx
  rw [targs_blockStart_head c p hhd] at hy
  have hXy : occ j y = true := by
    rcases h1 with e | h1
    · rw [← e]; exact hX
    · exact Dilemma.occ_of_argSub h1 hX
  rcases List.mem_append.1 hy with hy | hy
  · have hfree : occ j (sr c p p.drv) = false := by
      cases h : occ j (sr c p p.drv) with
      | false => rfl
      | true => exact absurd (occ_sr_inv c p hj h) hjd
    rw [targs_free j _ hfree y hy] at hXy; cases hXy
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    have hju : occ j u = true := by rw [← occ_sr_eq c p hj hv u]; exact hXy
    have e := hbare u hu hju
    subst e
    have hsz := sz_lay_le L (sr c p j) (d + 1)
    have e1 : SelfCall.sz (lay L (sr c p j) (d + 1)) = SelfCall.sz L + SelfCall.sz (lay L (sr c p j) d) + 1 := rfl
    have h2 := sz_lay_le L (sr c p j) d
    rcases h1 with h1 | h1
    · have h3 : SelfCall.sz (lay L (sr c p j) (d + 1)) = SelfCall.sz (sr c p j) := by rw [h1]; rfl
      omega
    · have h3 : SelfCall.sz (lay L (sr c p j) (d + 1)) < SelfCall.sz (sr c p j) := SelfCall.ArgSub.sz_lt h1
      omega

/-- **A gained layer is born as a wrap, next to its residue.**  If the block test passes and `wr j > rd j` for a
bare-only slot `j` of context `u ↦ L ⋆ u`, then `wr j = rd j + (d + 1)` and the written form
`sw j = lay L (sr j) (d + 1)` is born at a step `m < blockLen` of the block run, `S a L c R → a c (L c) R` with
`c = lay L (sr j) d` (the RESIDUE, carrying `x j`), which stands at index `|targs a|` of the next state with the
new layer `sw j` at index `|targs a| + 1`. -/
theorem gain_born {j : Nat} {L : Tm} (hj : j < c.k) (hjd : j ≠ p.drv) (hd : p.drv < c.k)
    (hw0 : p.wrAt p.drv = 0) (hhd : thd p.top = .x p.drv)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (hcx : ∀ u, fill (c.cx j) u = L ⋆ u) (hbare : ∀ u ∈ targs p.top, occ j u = true → u = .x j)
    (hmem : Tm.x j ∈ targs p.top) (hw : p.rdAt j < p.wrAt j) :
    ∃ d m, p.wrAt j = p.rdAt j + (d + 1) ∧ m < p.blockLen ∧ ∃ u' a R, trun m (c.blockStart p) = some u' ∧
      thdS u' = true ∧ targs u' = a :: L :: lay L (sr c p j) d :: R ∧
      ∃ u'', tstep u' = some u'' ∧ trun (m + 1) (c.blockStart p) = some u'' ∧
        (targs u'')[(targs a).length]? = some (lay L (sr c p j) d) ∧
        (targs u'')[(targs a).length + 1]? = some (sw c p j) := by
  obtain ⟨d, hd'⟩ : ∃ d, p.wrAt j = p.rdAt j + (d + 1) := ⟨p.wrAt j - p.rdAt j - 1, by omega⟩
  have hsw : sw c p j = lay L (sr c p j) (d + 1) := by
    rw [sw_lt c p hj, sr_lt c p hj, hd', itrT_lay c hcx]
  have hdesc : Desc (lay L (sr c p j) (d + 1)) (c.blockEnd p) := by
    left
    rw [← hsw, CrossItem.targs_blockEnd_head c p hd hw0 hhd]
    exact List.mem_append_left _ (List.mem_map.2 ⟨.x j, hmem, rfl⟩)
  rcases wrap_birth _ _ _ hb _ hdesc with h1 | ⟨m, hm, u', a, bb, cc, R, hm', hs, ht, e, u'', hst, hm1⟩
  · exact absurd h1 (not_argSub_lay c p hj hjd hhd hcx hbare d)
  · have e' : L ⋆ lay L (sr c p j) d = bb ⋆ cc := e
    injection e' with eb ec
    subst bb; subst cc
    obtain ⟨_, h2, h3, _⟩ := GainDup.dup_adjacent hs ht hst
    exact ⟨d, m, hd', hm, u', a, R, hm', hs, ht, u'', hst, hm1, h2, by rw [hsw]; exact h3⟩

/-- **The gain is bounded by the sinks.**  For a passing block with the driver at the head and a bare-only slot `j`
of context `u ↦ L ⋆ u` (`L` free of `x j`): `wr j − rd j ≤ sinkl j k zn (targs top) + nvl j push`. -/
theorem gain_le_sink {j : Nat} {L : Tm} (hj : j < c.k) (hjd : j ≠ p.drv) (hd : p.drv < c.k)
    (hw0 : p.wrAt p.drv = 0) (hhd : thd p.top = .x p.drv)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p))
    (hcx : ∀ u, fill (c.cx j) u = L ⋆ u) (hL : occ j L = false)
    (hbare : ∀ u ∈ targs p.top, occ j u = true → u = .x j) (hmem : Tm.x j ∈ targs p.top) :
    p.wrAt j - p.rdAt j ≤ sinkl j c.k p.zn (targs p.top) + nvl j p.push := by
  by_cases hrw : p.rdAt j ≤ p.wrAt j
  · have hv := hasVar_of_action c hcx
    have hY : occ j (sr c p j) = true := by rw [sr_lt c p hj]; exact occ_itrT j _ _ hv (occ_x_self j) _
    have hsw : sw c p j = lay L (sr c p j) (p.wrAt j - p.rdAt j) := by
      rw [sw_lt c p hj, sr_lt c p hj, ← itrT_lay c hcx, Nat.add_sub_cancel' hrw]
    have hdesc : Desc (lay L (sr c p j) (p.wrAt j - p.rdAt j)) (c.blockEnd p) := by
      left
      rw [← hsw, CrossItem.targs_blockEnd_head c p hd hw0 hhd]
      exact List.mem_append_left _ (List.mem_map.2 ⟨.x j, hmem, rfl⟩)
    have hE : occ j (thd (c.blockEnd p)) = false := by
      rw [thd_blockEnd c p hd hw0 hhd]
      show decide (p.drv = j) = false
      exact decide_eq_false (fun e => hjd e.symm)
    have h1 := nv_layers hL hY (not_argSub_lay c p hj hjd hhd hcx hbare) (p.wrAt j - p.rdAt j) p.blockLen hb
      hE hdesc
    rw [nv_blockStart c p hj hjd hhd hv] at h1
    have h2 := nv_blockEnd_le c p (j := j) hd hw0 hhd
    omega
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hrw)]; exact Nat.zero_le _

/-- **Conservation without a sink.**  A passing block (`rd j ≤ wr j` off the driver, as the phase test demands) with
no sink for slot `j` conserves it. -/
theorem wr_eq_rd_of_no_sink {j : Nat} {L : Tm} (hj : j < c.k) (hjd : j ≠ p.drv) (hd : p.drv < c.k)
    (hw0 : p.wrAt p.drv = 0) (hhd : thd p.top = .x p.drv)
    (hb : trun p.blockLen (c.blockStart p) = some (c.blockEnd p)) (hrw : p.rdAt j ≤ p.wrAt j)
    (hcx : ∀ u, fill (c.cx j) u = L ⋆ u) (hL : occ j L = false)
    (hbare : ∀ u ∈ targs p.top, occ j u = true → u = .x j) (hmem : Tm.x j ∈ targs p.top)
    (hsink : sinkl j c.k p.zn (targs p.top) = 0) (hpush : nvl j p.push = 0) : p.wrAt j = p.rdAt j := by
  have h := gain_le_sink c p hj hjd hd hw0 hhd hb hcx hL hbare hmem
  rw [hsink, hpush] at h
  omega

end Block

/-! ## The certificate level -/

/-- A bare item `x j` exists when `x j` occurs in a template headed by another variable and occurs only bare. -/
theorem mem_of_bare {j d : Nat} {top : Tm} (hhd : thd top = .x d) (hjd : j ≠ d) (hocc : occ j top = true)
    (hbare : ∀ u ∈ targs top, occ j u = true → u = .x j) : Tm.x j ∈ targs top := by
  have h : occ j (ton (thd top) (targs top)) = true := by rw [← eq_ton top]; exact hocc
  rcases occ_ton_inv j _ _ h with h1 | ⟨u, hu, h2⟩
  · rw [hhd] at h1
    have : decide (d = j) = true := h1
    exact absurd (of_decide_eq_true this) (fun e => hjd e.symm)
  · have e := hbare u hu h2
    rw [e] at hu; exact hu

/-- **Layer conservation at a phase with no sinks.**  In a checked certificate whose phase `i` has the driver
variable at the head of its template, if every non-driver slot has an argument-position single-hole context
(`u ↦ L ⋆ u`, `L` free of the slot variable), occurs in the template (as `Visible` demands) and only as bare items,
and has no sink (`zn` brings it to no `Z` position, `push` does not carry it), then phase `i` conserves. -/
theorem conserveAt_of_bare_arg (c : KCert) {t : Term} (hc : check c t = true) (i : Nat)
    (hhd : thd (c.ph i).top = .x (c.ph i).drv)
    (hcx : ∀ j, j < c.k → j ≠ (c.ph i).drv → ∃ L, (∀ u, fill (c.cx j) u = L ⋆ u) ∧ occ j L = false)
    (hocc : ∀ j, j < c.k → occ j (c.ph i).top = true)
    (hbare : ∀ j, j < c.k → j ≠ (c.ph i).drv → ∀ u ∈ targs (c.ph i).top, occ j u = true → u = .x j)
    (hsink : ∀ j, j < c.k → j ≠ (c.ph i).drv →
      sinkl j c.k (c.ph i).zn (targs (c.ph i).top) = 0 ∧ nvl j (c.ph i).push = 0) :
    Conserve.ConserveAt c i := by
  intro j hj hjd
  obtain ⟨hd, hb, _, hw0, hrw, _⟩ := c.phaseOk_all hc i
  obtain ⟨L, hcxL, hL⟩ := hcx j hj hjd
  exact wr_eq_rd_of_no_sink c (c.ph i) hj hjd hd hw0 hhd hb (hrw j hj hjd) hcxL hL (hbare j hj hjd)
    (mem_of_bare hhd hjd (hocc j hj) (hbare j hj hjd)) (hsink j hj hjd).1 (hsink j hj hjd).2

/-- The same with `Visible` supplying the occurrences. -/
theorem conserveAt_of_bare_arg_visible (c : KCert) {t : Term} (hc : check c t = true) (hv : c.Visible) (i : Nat)
    (hhd : thd (c.ph i).top = .x (c.ph i).drv)
    (hcx : ∀ j, j < c.k → j ≠ (c.ph i).drv → ∃ L, (∀ u, fill (c.cx j) u = L ⋆ u) ∧ occ j L = false)
    (hbare : ∀ j, j < c.k → j ≠ (c.ph i).drv → ∀ u ∈ targs (c.ph i).top, occ j u = true → u = .x j)
    (hsink : ∀ j, j < c.k → j ≠ (c.ph i).drv →
      sinkl j c.k (c.ph i).zn (targs (c.ph i).top) = 0 ∧ nvl j (c.ph i).push = 0) :
    Conserve.ConserveAt c i :=
  conserveAt_of_bare_arg c hc i hhd hcx (fun j hj => (hv i j hj).1) hbare hsink

/-! ## Instances -/

section Inst
open OrbitImage.CBlock (cb phA block_ok)

/-- `cb`: the gain is one layer, the sink is the one `Z` position (`zn = Y (S Y)` carries `Y`), no push carries `Y`. -/
theorem cb_sink : phA.wrAt 1 - phA.rdAt 1 = 1 ∧ sinkl 1 cb.k phA.zn (targs phA.top) = 1 ∧ nvl 1 phA.push = 0 := by
  decide

/-- `gain_le_sink` on `cb`, by the theorem: `1 ≤ 1 + 0`. -/
theorem cb_gain_le_sink : phA.wrAt 1 - phA.rdAt 1 ≤ sinkl 1 cb.k phA.zn (targs phA.top) + nvl 1 phA.push :=
  gain_le_sink cb phA (by decide) (by decide) (by decide) rfl rfl block_ok (fun _ => rfl) rfl (by decide) (by decide)

/-- `gain_born` on `cb`: the layer `S Y` is born (some step, some residue position); concretely it is step 0,
`S (S g') S Y Z → S g' Y (S Y) Z`, residue `Y` at index 1, layer at index 2 (`Dilemma.cb_birth`). -/
theorem cb_born : ∃ d m, phA.wrAt 1 = phA.rdAt 1 + (d + 1) ∧ m < phA.blockLen ∧
    ∃ u' a R, trun m (cb.blockStart phA) = some u' ∧ thdS u' = true ∧
      targs u' = a :: Tm.S :: lay .S (sr cb phA 1) d :: R ∧
      ∃ u'', tstep u' = some u'' ∧ trun (m + 1) (cb.blockStart phA) = some u'' ∧
        (targs u'')[(targs a).length]? = some (lay .S (sr cb phA 1) d) ∧
        (targs u'')[(targs a).length + 1]? = some (sw cb phA 1) :=
  gain_born cb phA (by decide) (by decide) (by decide) rfl rfl block_ok (fun _ => rfl) (by decide) (by decide)
    (by decide)

theorem cb_birth_concrete : (trun 1 (cb.blockStart phA)).map targs = some [.x 0, .x 1, .S ⋆ .x 1, .x 2] ∧
    sw cb phA 1 = .S ⋆ .x 1 ∧ lay .S (sr cb phA 1) 0 = .x 1 := by decide

/-- At phase 0, slot 1 has push items carrying it: four in `c15` (which has no `Z` sink for slot 1), four in `c39`,
one in `ofMulti c21`; the constructed `c3` (not `HeadSy`) pushes one item carrying slot 2 and conserves slot 2 at
phase 0 (`c3_sink`).  Other phases and other certificates are not checked here.  `conserve_of_headSy` applies to
c15, c39, c21. -/
theorem c15_sink : nvl 1 (Ex15.c15.ph 0).push = 4 ∧ sinkl 1 Ex15.c15.k (Ex15.c15.ph 0).zn (targs (Ex15.c15.ph 0).top) = 0 := by
  decide
theorem c39_sink : nvl 1 (Ex39.c39.ph 0).push = 4 := by decide
theorem c21_sink : nvl 1 ((ofMulti Ex21.c21).ph 0).push = 1 := by decide
theorem c3_sink : nvl 2 (OrbitImage.OrbitCouple.c3.ph 0).push = 1 ∧ (OrbitImage.OrbitCouple.c3.ph 0).wrAt 2 = (OrbitImage.OrbitCouple.c3.ph 0).rdAt 2 := by
  decide

end Inst

end GainTwin
