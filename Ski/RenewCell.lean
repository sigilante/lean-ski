import Ski.ChainGate

/-!
# RenewCell: the fold cell `X_a R = S x_a R` reads one letter; renewal in the layout `(k0, k1)` is obstructed

S-only head run `StallLaw.trun`.  Variables: `k0 = x 0`, `k1 = x 1`, `R = x 7`; for the traces `R`, `K0`, `K1`
are ARBITRARY terms (the run never inspects them before `R` reaches the head).  Behavioural criterion: the read of
letter `a` SEES `a` when the run reaches a term headed by `R` whose SECOND argument is headed by `k_a`.

PROVED.
* `first_arg_fixed`: in every run from a term satisfying `fa` (every `R` leaf occurs as `R k0`, or as
  `S y R k0` about to fire), every term reached that is headed by `R` has FIRST argument `k0`.  Instances: the
  single read `X R k0 k1` and the double read after one step.  So a letter acts only on `R`'s later arguments.
* One-step branch, for ALL `R`, `K0`, `K1`: `x1 = S S`: `X1 R K0 K1 ↠ R K0 K1 (K0 (R K0) K1)` (3 steps);
  `x0 = S (S S) (S S)`: `X0 R K0 K1 ↠ R K0 (K0 (S S K0) (R K0)) (K0 (R K0) (K0 (S S K0) (R K0))) K1` (6 steps).
  Second argument headed by `K1`, resp. `K0`.  Also the chain `x0' = S (S (S S))` reads 0 (`branch0_chain`).
* `no_renew`: RENEWAL OBSTRUCTION in this layout.  For every closed pure-`S` NON-chain letter `y0` and EVERY closed
  pure-`S` letter `y1`, no term reached by the head run from the word `S y0 (S y1 R) k0 k1` (variables `k0`, `k1`, `R`) is headed by `R` with second argument headed by
  `k1`: the second read cannot see 1.  Proof: `k1` is dead after the first step (`FifthArg.last_kept`, front items
  `y0`, `k0`, `S y1 R k0`), so it is only ever the bare LAST argument; with `first_arg_fixed` the only candidate is
  `R k0 k1`, which has 3 leaves, fewer than the start (leaf count never decreases).
* The four words (`word00`, `word01`, `word10`, `word11`, all `R`, `K0`, `K1`; 12, 9, 9, 6 steps): the second
  argument of `R` is headed by `K0`, `K0`, `K0`, `K1`.  By the criterion (head of `R`'s second argument in the stopping term) `00`, `10`, `11` show the second letter and `01`
  does not; `no_renew_01` says no `R`-headed term of the head run of `01` does (the run stops at the first one). For `00` and `10` the head is `K0` for both letters, so those words do not show the second letter doing work; only the 1-first words branch on the second letter.
* `one_live_letter`: in the chain-prefixed layout `(c, k0, k1)` (`c` closed), `k1` is dead for every letter `x`
  with `x c` not a chain, i.e. every letter except `x = S` with `c` a chain (`ChainGate.locality`).  `renew_S`:
  with `c = S S` the letter `S` renews the state and tags `k0`: `S S R c K0 K1 ↠ R c K0 K1 (K0 (R c K0) K1)`.
NOT PROVED / NOT CLAIMED.  The obstruction covers non-chain `x0` only; chain letters that read 0 (`S (S (S S))`)
are not covered.  No layout with a second chain in the state (where both continuations can stay live) is
decided.  Nothing about universality.
-/

namespace RenewCell

open StallLaw (Tm trun tstep thdS ton thd targs)
open FifthArg (chain lf Start last_kept)
open ChainGate (ps lf_ps)

local infixl:100 " ⋆ " => Tm.app

/-- The cell `X_a R = S x_a R`. -/
def cell (x R : Tm) : Tm := .S ⋆ x ⋆ R

/-- Letter 1: `x1 = S S` (self-pop). -/
def x1 : Tm := .S ⋆ .S
/-- Letter 0: `x0 = S (S S) (S S)`. -/
def x0 : Tm := .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .S)
/-- A chain that also reads 0: `S (S (S S))`. -/
def x0c : Tm := .S ⋆ (.S ⋆ (.S ⋆ .S))

/-! ## The one-step branch (all `R`, `K0`, `K1`) -/

theorem branch1 (R K0 K1 : Tm) :
    trun 3 (cell x1 R ⋆ K0 ⋆ K1) = some (R ⋆ K0 ⋆ K1 ⋆ (K0 ⋆ (R ⋆ K0) ⋆ K1)) := rfl

theorem branch0 (R K0 K1 : Tm) :
    trun 6 (cell x0 R ⋆ K0 ⋆ K1) = some (R ⋆ K0 ⋆ (K0 ⋆ (.S ⋆ .S ⋆ K0) ⋆ (R ⋆ K0))
      ⋆ (K0 ⋆ (R ⋆ K0) ⋆ (K0 ⋆ (.S ⋆ .S ⋆ K0) ⋆ (R ⋆ K0))) ⋆ K1) := rfl

theorem branch0_chain (R K0 K1 : Tm) :
    trun 5 (cell x0c R ⋆ K0 ⋆ K1) = some (R ⋆ K0 ⋆ (K0 ⋆ (R ⋆ K0)) ⋆ K1
      ⋆ (K0 ⋆ (R ⋆ K0) ⋆ (R ⋆ K0 ⋆ (K0 ⋆ (R ⋆ K0))) ⋆ K1)) := rfl

/-- With `R` a variable each run stops at the `R`-headed term. -/
theorem branch_stop : trun 4 (cell x1 (.x 7) ⋆ .x 0 ⋆ .x 1) = none ∧
    trun 7 (cell x0 (.x 7) ⋆ .x 0 ⋆ .x 1) = none ∧ trun 6 (cell x0c (.x 7) ⋆ .x 0 ⋆ .x 1) = none :=
  ⟨rfl, rfl, rfl⟩

/-- `x0 ≠ x1`, and the two letters are distinguished by the head of `R`'s second argument. -/
theorem letters_differ : x0 ≠ x1 := by decide

/-- The chain-prefixed layout: `c = S S`, letter `S` renews the state `(c, K0, K1)` and tags `K0`. -/
theorem renew_S (R K0 K1 : Tm) :
    trun 4 (cell .S R ⋆ (.S ⋆ .S) ⋆ K0 ⋆ K1) =
      some (R ⋆ (.S ⋆ .S) ⋆ K0 ⋆ K1 ⋆ (K0 ⋆ (R ⋆ (.S ⋆ .S) ⋆ K0) ⋆ K1)) := rfl

/-! ## `first_arg_fixed`: `R` only ever occurs as `R k0` -/

/-- `R = x 7` occurs only as `R k0`, or as `S y R k0` (a cell about to fire); `k0 = x 0`. -/
def fa : Tm → Bool
  | .app (.x 7) a => decide (a = .x 0)
  | .app (.app (.app .S y) (.x 7)) a => decide (a = .x 0) && fa y
  | .app f a => fa f && fa a
  | .x i => decide (i ≠ 7)
  | _ => true

theorem fa_cellR (y : Tm) : fa (.S ⋆ y ⋆ .x 7) = false := by simp [fa]

theorem fa_app {f a : Tm} (hf : fa f = true) (ha : fa a = true) : fa (f ⋆ a) = true := by
  match f with
  | .x i =>
    have hi : i ≠ 7 := by simpa [fa] using hf
    rw [fa.eq_def]; split <;> simp_all
  | .app (.app .S y) (.x 7) => rw [fa_cellR] at hf; cases hf
  | .S | .K | .I => simp [fa, ha]
  | .app g b => rw [fa.eq_def]; split <;> simp_all [fa_cellR]

theorem fa_ps : ∀ {t : Tm}, ps t = true → fa t = true
  | .S, _ => rfl
  | .app f a, h => by
    simp only [ps, Bool.and_eq_true] at h
    exact fa_app (fa_ps h.1) (fa_ps h.2)
  | .K, h | .I, h | .x _, h => by cases h

theorem fa_inv {f a : Tm} (h : fa (f ⋆ a) = true) (h1 : f ≠ .x 7) (h2 : ∀ y, f ≠ .S ⋆ y ⋆ .x 7) :
    fa f = true ∧ fa a = true := by
  rw [fa.eq_def] at h; split at h <;> simp_all

theorem fa_cell_inv {y a : Tm} (h : fa (.S ⋆ y ⋆ .x 7 ⋆ a) = true) : a = .x 0 ∧ fa y = true := by
  simpa [fa] using h

theorem fa_redex (y z c : Tm) (h : fa (.S ⋆ y ⋆ z ⋆ c) = true) : fa (y ⋆ c ⋆ (z ⋆ c)) = true := by
  by_cases hz : z = .x 7
  · subst hz
    obtain ⟨rfl, hy⟩ := fa_cell_inv h
    exact fa_app (fa_app hy rfl) rfl
  · have hn : ∀ y', (.S ⋆ y ⋆ z : Tm) ≠ .S ⋆ y' ⋆ .x 7 := by
      intro y' e; cases e; exact hz rfl
    obtain ⟨h1, hc⟩ := fa_inv h (by intro e; cases e) hn
    obtain ⟨h2, hz'⟩ := fa_inv h1 (by intro e; cases e) (by intro y' e; cases e)
    obtain ⟨_, hy⟩ := fa_inv h2 (by intro e; cases e) (by intro y' e; cases e)
    exact fa_app (fa_app hy hc) (fa_app hz' hc)

theorem fa_step : ∀ {t t' : Tm}, tstep t = some t' → fa t = true → fa t' = true
  | .app f a, t', h, hc => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      have h1 : f ≠ .x 7 := by intro e; subst e; simp [tstep] at hf
      have h2 : ∀ y, f ≠ .S ⋆ y ⋆ .x 7 := by
        intro y e; subst e; simp [tstep] at hf
      obtain ⟨hf1, ha⟩ := fa_inv hc h1 h2
      exact fa_app (fa_step hf hf1) ha
    | none =>
      rw [hf] at h
      match f, h, hc with
      | .app (.app .S y) z, h, hc =>
        simp only [Option.some.injEq] at h; subst h
        exact fa_redex y z a hc
      | .S, h, _ | .K, h, _ | .I, h, _ | .x _, h, _ => simp at h
      | .app .S _, h, _ | .app .K _, h, _ | .app .I _, h, _ | .app (.x _) _, h, _ => simp at h
      | .app (.app .K _) _, h, _ | .app (.app .I _) _, h, _ | .app (.app (.x _) _) _, h, _ => simp at h
      | .app (.app (.app _ _) _) _, h, _ => simp at h
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

theorem fa_run : ∀ (n : Nat) {t w : Tm}, trun n t = some w → fa t = true → fa w = true
  | 0, t, w, h, hf => by simp only [trun, Option.some.injEq] at h; subst h; exact hf
  | n + 1, t, w, h, hf => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact fa_run n h (fa_step h1 hf)

/-- An `fa` term headed by `R` has first argument `k0`. -/
theorem fa_head : ∀ {t : Tm}, fa t = true → thd t = .x 7 → ∃ rest, targs t = .x 0 :: rest
  | .x i, h, _ => by
    have : i ≠ 7 := by simpa [fa] using h
    simp_all [thd]
  | .app f a, h, hd => by
    by_cases e : f = .x 7
    · subst e
      have : a = .x 0 := by simpa [fa] using h
      exact ⟨[], by simp [targs, this]⟩
    · have h2 : ∀ y, f ≠ .S ⋆ y ⋆ .x 7 := by
        intro y e'; subst e'; simp [thd] at hd
      obtain ⟨hf, _⟩ := fa_inv h e h2
      obtain ⟨rest, hr⟩ := fa_head hf hd
      exact ⟨rest ++ [a], by simp [targs, hr]⟩
  | .S, _, hd | .K, _, hd | .I, _, hd => by simp [thd] at hd

/-- **First argument fixed.**  From any `fa` term (e.g. `X R k0 k1 …` with `X` closed), every term reached
that is headed by `R` has first argument `k0`: the letter never changes `R`'s first argument. -/
theorem first_arg_fixed {n : Nat} {t w : Tm} (ht : fa t = true) (h : trun n t = some w)
    (hw : thd w = .x 7) : ∃ rest, targs w = .x 0 :: rest :=
  fa_head (fa_run n h ht) hw

/-- The single read `X R k0 k1 …` (`x` closed pure-`S`, rest `fa`) satisfies `fa`. -/
theorem fa_single {x : Tm} (hx : ps x = true) : fa (cell x (.x 7) ⋆ .x 0 ⋆ .x 1) = true :=
  fa_app (by simpa [fa, cell] using fa_ps hx) rfl

/-! ## Leaf count never decreases -/

/-- Number of leaves. -/
def lv : Tm → Nat
  | .app f a => lv f + lv a
  | _ => 1

theorem lv_pos : ∀ t : Tm, 1 ≤ lv t
  | .app f _ => Nat.le_trans (lv_pos f) (Nat.le_add_right _ _)
  | .S | .K | .I | .x _ => Nat.le_refl 1

theorem lv_step : ∀ {t t' : Tm}, tstep t = some t' → lv t ≤ lv t'
  | .app f a, t', h => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      have := lv_step hf
      show lv f + lv a ≤ lv f' + lv a
      omega
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, h =>
        simp only [Option.some.injEq] at h; subst h
        show 1 + lv y + lv z + lv a ≤ lv y + lv a + (lv z + lv a)
        have := lv_pos a
        omega
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h | .K, _, h | .I, _, h | .x _, _, h => by simp [tstep] at h

theorem lv_run : ∀ (n : Nat) {t w : Tm}, trun n t = some w → lv t ≤ lv w
  | 0, t, w, h => by simp only [trun, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | n + 1, t, w, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact Nat.le_trans (lv_step h1) (lv_run n h)

theorem lf_of_thd (m : Tm) : ∀ {t : Tm}, thd t = m → lf m t = true
  | .app f _, h => by
    show (lf m f || _) = true
    rw [lf_of_thd m (t := f) h]; rfl
  | .S, h | .K, h | .I, h | .x _, h => by subst h; simp [lf, thd]

/-! ## The renewal obstruction in the layout `(k0, k1)` -/

/-- The word `X0 (X1 R) k0 k1`. -/
def word (y0 y1 : Tm) : Tm := cell y0 (cell y1 (.x 7)) ⋆ .x 0 ⋆ .x 1

theorem word_step (y0 y1 : Tm) (n : Nat) :
    trun (n + 1) (word y0 y1) = trun n (y0 ⋆ .x 0 ⋆ (cell y1 (.x 7) ⋆ .x 0) ⋆ .x 1) := rfl

theorem x1_ne_S : (Tm.x 1) ≠ .S := by decide

/-- **Renewal obstruction.**  `y0` closed pure-`S`, not a chain; `y1` ANY closed pure-`S` term.  No term reached
from the word `X0 (X1 R) k0 k1` is headed by `R` with second argument headed by `k1`. -/
theorem no_renew {y0 y1 : Tm} (p0 : ps y0 = true) (c0 : chain y0 = false) (p1 : ps y1 = true)
    {n : Nat} {w : Tm} (h : trun n (word y0 y1) = some w) (hw : thd w = .x 7) :
    ∀ a b rest, targs w = a :: b :: rest → thd b ≠ .x 1 := by
  intro a b rest he hb
  cases n with
  | zero =>
    simp only [trun, Option.some.injEq] at h; subst h; simp [word, cell, thd] at hw
  | succ n =>
    rw [word_step] at h
    have hst : Start y0 (.x 0) (cell y1 (.x 7) ⋆ .x 0) (.x 1) :=
      ⟨lf_ps x1_ne_S p0, by decide, by simp [lf, cell, lf_ps x1_ne_S p1], c0, rfl, rfl⟩
    obtain ⟨F, N, e, hF, hN⟩ := last_kept hst h
    have hfa : fa (y0 ⋆ .x 0 ⋆ (cell y1 (.x 7) ⋆ .x 0) ⋆ .x 1) = true :=
      fa_app (fa_app (fa_app (fa_ps p0) rfl) (by simp [fa, cell, fa_ps p1])) rfl
    obtain ⟨rest', hr⟩ := first_arg_fixed hfa h hw
    have hl := lf_of_thd (.x 1) hb
    rw [e] at he
    match F, he, hF with
    | [], he, _ =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [e] at hr
      simp only [List.nil_append, List.cons.injEq] at hr
      have hw' : w = .x 7 ⋆ .x 0 ⋆ .x 1 := by
        rw [TwinLaw.eq_ton w, hw, e, hr.1]; rfl
      have hlv := lv_run n h
      rw [hw'] at hlv
      have := lv_pos y0
      have := lv_pos y1
      simp only [lv, cell] at hlv
      omega
    | [f1], he, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      rw [← he.2.1] at hl; rw [hl] at hN; cases hN
    | f1 :: f2 :: F', he, hF =>
      simp only [List.cons_append, List.cons.injEq] at he
      have := hF f2 (by simp)
      rw [he.2.1, hl] at this; cases this

/-- Corollary for the letters above: the word `X0 (X1 R) k0 k1` never shows `k1` second. -/
theorem no_renew_01 {n : Nat} {w : Tm} (h : trun n (word x0 x1) = some w) (hw : thd w = .x 7) :
    ∀ a b rest, targs w = a :: b :: rest → thd b ≠ .x 1 :=
  no_renew rfl rfl rfl h hw

/-! ## The four words (kernel traces, all `R`, `K0`, `K1`): three see the second letter, `01` does not -/

/-- `x0`'s tag: `K0 (S S K0) (R K0)`. -/
def A0 (R K0 : Tm) : Tm := K0 ⋆ (.S ⋆ .S ⋆ K0) ⋆ (R ⋆ K0)

theorem word00 (R K0 K1 : Tm) : trun 12 (cell x0 (cell x0 R) ⋆ K0 ⋆ K1) =
    some (R ⋆ K0 ⋆ A0 R K0 ⋆ (K0 ⋆ (R ⋆ K0) ⋆ A0 R K0) ⋆ A0 (cell x0 R) K0
      ⋆ (K0 ⋆ (cell x0 R ⋆ K0) ⋆ A0 (cell x0 R) K0) ⋆ K1) := rfl

theorem word01 (R K0 K1 : Tm) : trun 9 (cell x0 (cell x1 R) ⋆ K0 ⋆ K1) =
    some (R ⋆ K0 ⋆ A0 (cell x1 R) K0 ⋆ (K0 ⋆ (R ⋆ K0) ⋆ A0 (cell x1 R) K0)
      ⋆ (K0 ⋆ (cell x1 R ⋆ K0) ⋆ A0 (cell x1 R) K0) ⋆ K1) := rfl

theorem word10 (R K0 K1 : Tm) : trun 9 (cell x1 (cell x0 R) ⋆ K0 ⋆ K1) =
    some (R ⋆ K0 ⋆ A0 R K0 ⋆ (K0 ⋆ (R ⋆ K0) ⋆ A0 R K0) ⋆ K1 ⋆ (K0 ⋆ (cell x0 R ⋆ K0) ⋆ K1)) := rfl

theorem word11 (R K0 K1 : Tm) : trun 6 (cell x1 (cell x1 R) ⋆ K0 ⋆ K1) =
    some (R ⋆ K0 ⋆ K1 ⋆ (K0 ⋆ (R ⋆ K0) ⋆ K1) ⋆ (K0 ⋆ (cell x1 R ⋆ K0) ⋆ K1)) := rfl

/-! ## The chain-prefixed layout `(c, k0, k1)`: at most one letter keeps `k1` live -/

theorem chain_app {x c : Tm} (h : chain (x ⋆ c) = true) : x = .S := by
  match x, h with
  | .S, _ => rfl
  | .K, h | .I, h | .x _, h | .app _ _, h => cases h

/-- `c`, `x` closed pure-`S` with `x c` not a chain (every `x ≠ S`, by `chain_app`): in the cell run
`X R c k0 k1` the continuation `k1` is dead, only ever the bare last argument. -/
theorem one_live_letter {x c : Tm} (px : ps x = true) (pc : ps c = true) (hc : chain (x ⋆ c) = false)
    {n : Nat} {w : Tm} (h : trun (n + 1) (cell x (.x 7) ⋆ c ⋆ .x 0 ⋆ .x 1) = some w) :
    ∃ F N, targs w = F ++ [N, .x 1] ∧ (∀ y ∈ F, lf (.x 1) y = false) ∧ lf (.x 1) N = false := by
  have e : trun (n + 1) (cell x (.x 7) ⋆ c ⋆ .x 0 ⋆ .x 1) = trun n (x ⋆ c ⋆ (.x 7 ⋆ c) ⋆ .x 0 ⋆ .x 1) := rfl
  rw [e] at h
  have pxc : ps (x ⋆ c) = true := by simp [ps, px, pc]
  exact last_kept ⟨lf_ps x1_ne_S pxc, by simp [lf, lf_ps x1_ne_S pc], by decide, hc, rfl, rfl⟩ h

end RenewCell
