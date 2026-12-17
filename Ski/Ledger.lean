import Ski.GainDup
import Ski.UnitLaw
import Ski.OrbitHeis
import Ski.MultiCounter
import Ski.RaceForget
open Term

/-!
# Ledger: the occurrence ledger of the head run with the rules of `S`, `K`, `I`, and three kill tests (direction 5)

Setting: `KControl.kstep`/`krun`, the head run with `S a b c → a c (b c)`, `K a b → a`, `I a → a` (leftmost redex,
arguments never reduced); `GainDup.cnt j t`, the number of occurrences of `x j` in `t`.

PROVED (the ledger).
* `dupl j t`: the occurrences of `x j` the step of `t` duplicates (`cnt j c` when the redex is `S a b c`, else `0`);
  `disc j t`: the occurrences it discards (`cnt j b` when the redex is `K a b`, else `0`).  Both follow the
  recursion of `kstep`; `dupl_items`, `disc_items`, `dupl_of_thd`, `disc_of_thd` give them in the head/items form.
* `kcnt_step`: for every head step `kstep t = some t'`, `cnt j t' + disc j t = cnt j t + dupl j t`
  (subtraction-free form of `cnt t' = cnt t + dupl − disc`).
* `kcnt_run`: along `krun n t = some u`, `cnt j u + kloss j n t = cnt j t + kgain j n t`, with `kgain`/`kloss`
  the sums of `dupl`/`disc` over the steps.
* By rule: `kcnt_S` (an `S` step gains exactly `cnt j c`; `GainDup.cnt_step` for `kstep`), `kcnt_I` (an `I` step
  changes no count), `kcnt_K` (a `K` step loses exactly `cnt j b`), `kcnt_K_le`.  `S`-only runs: `kloss_trun`
  (no loss), `kcnt_trun`, `kgain_eq_gain` (the gain is `GainDup.gain`).  `K`-free runs: `kstep_noK`
  (`I`-control: a head step on a `K`-free term is an `S` step or `I a R → a R`), `noK_kstep`, `noK_krun`,
  `kloss_noK` (no loss), `kcnt_noK`.  Instances by `decide`: `inst_S`, `inst_K`, `inst_I`, `inst_run`, `inst_SI`.

KILL TEST 1 (the twin pair under `I`): FAILS UNDER `I`, NOTHING DELETED.  `tg_step_I`: `I T_g →1 T_g`
(`UnitLaw.Tg`, the same term as in `UnitLaw.tg_step_K`); `tg_no_twin`: `T_g` has no twin pair (`hasTwin`, the
decidable form of `UnitLaw.twin_pair`, `twin_pair_S`); `twin_pair_fails_I`: the twin-pair law restated for `kstep`
(`TwinPairK`) is false; `tg_I_ledger`: the witness has no `K`, `disc = dupl = 0`, every count unchanged
(against `tg_K_ledger`: the `K` witness discards `y`).  The twin-pair law is about the FORMAT of the `S` step's
output, not about what a run keeps — and the refutation is cheap: ANY non-`S` step to a term without a twin pair refutes `TwinPairK` (even `I x0 → x0`).

KILL TEST 2 (S41's five failing laws, `K` replaced by `I` in each witness, same head rules; `krun`, except law 4 which runs on `Fuel.iter` over `Term`):
| law (S41 Thm "failures") | `K` witness | `I` analogue |
| 1 no decrement (`NoDec.no_dec`) | fails (`KControl.dec_run_K`) | does not break it: `dec_run_I`, first argument
  `I`-headed, stuck after 6 steps; the law for all of `S + I` is OPEN |
| 2 last occurrences (`OrbitNestS.lastOcc_trun`) | fails (`lastOcc_fails_K`) | SURVIVES for all of `S + I`:
  `lastOcc_noK`; witness `lastOcc_I_witness` |
| 3 twin pair (`UnitLaw.twin_pair`) | fails (`tg_step_K`) | FAILS: `twin_pair_fails_I` |
| 4 run after a race (`Forget.exit_heads`) | fails (`RaceForget.exit_parallel_fails_K`) | does not break it:
  `exit_I`, `exit_I_head`, `exit_I_parallel` (same head for every `X`, `β`); the law for all of `S + I` is OPEN |
| 5 baton (`OrbitNestS.baton_law`) | fails (`KControl.baton_law_fails_K`) | does not break it: `batonI_run`, the
  frame end is never reached (stuck at `g' Y (Y (g' Y)) P`); the law for all of `S + I` is OPEN |
Three-way split, as far as decided: law 2 survives `I` and not `K`; law 3 fails under `I`
(the refutation is cheap and cannot classify the law: any non-`S` step to a twin-free term does it; the K witness is equally cheap); laws 1, 4, 5 undecided for `S + I` beyond their witnesses.

KILL TEST 3 (counters against occurrence counts; `occ15`, `occ39`, `occ21`, `phi_counters`): "counters are
occurrence counts" is FALSE.  The counters of `c15`, `c39`, `ofMulti c21` grow by one LAYER per cycle
(`nAt`, drift `Φ.x = 1`), while the occurrence count of the counter variable over one frame goes `1 → 2` (`c15`),
`1 → 10` (`c39`), `1 → 19` and `2 → 38` (`c21`), and over one block `1 → 15`, `1 → 7`, `1 → 6` / `2 → 12`: the
copies go to the second slot and to the pushed (never read) entries.  The ledger counts copies; the counter counts
nesting depth.

FRAMING (not a theorem): "`S` has no weakening and contracts exactly one argument per step" — read off `kcnt_step`:
`dupl` is the one copy of `c`, `disc = 0`.  Nothing here is about universality.  S41 is not modified.
-/

namespace Ledger
open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.KControl (kstep krun kstep_app kstep_cases kstep_ton kstep_of_tstep krun_of_trun)
open OrbitImage.OrbitCouple (ton_append)
open GainDup (cnt)
open TwinLaw (eq_ton)

local infixl:100 " ⋆ " => Tm.app

/-! ## The two sides of the ledger: what a head step duplicates and what it discards -/

/-- The occurrences of `x j` DUPLICATED by the head step of `t`: `cnt j c` when the redex is `S a b c`
(the step `S a b c → a c (b c)` uses `c` twice), else `0`.  Defined by the recursion of `kstep` itself. -/
def dupl (j : Nat) : Tm → Nat
  | .app f a =>
    match kstep f with
    | some _ => dupl j f
    | none =>
      match f with
      | .app (.app .S _) _ => cnt j a
      | _ => 0
  | _ => 0

/-- The occurrences of `x j` DISCARDED by the head step of `t`: `cnt j b` when the redex is `K a b`
(the step `K a b → a` uses `b` zero times), else `0`. -/
def disc (j : Nat) : Tm → Nat
  | .app f a =>
    match kstep f with
    | some _ => disc j f
    | none =>
      match f with
      | .app .K _ => cnt j a
      | _ => 0
  | _ => 0

theorem dupl_app_some {j : Nat} {f f' : Tm} (a : Tm) (h : kstep f = some f') : dupl j (f ⋆ a) = dupl j f := by
  simp only [dupl, h]
theorem disc_app_some {j : Nat} {f f' : Tm} (a : Tm) (h : kstep f = some f') : disc j (f ⋆ a) = disc j f := by
  simp only [disc, h]

/-! The three redexes. -/
theorem kstep_Sabc (a b c : Tm) : kstep (.S ⋆ a ⋆ b ⋆ c) = some (a ⋆ c ⋆ (b ⋆ c)) := rfl
theorem kstep_Kab (a b : Tm) : kstep (.K ⋆ a ⋆ b) = some a := rfl
theorem kstep_Ia (a : Tm) : kstep (.I ⋆ a) = some a := rfl
theorem dupl_S (j : Nat) (a b c : Tm) : dupl j (.S ⋆ a ⋆ b ⋆ c) = cnt j c := rfl
theorem disc_S (j : Nat) (a b c : Tm) : disc j (.S ⋆ a ⋆ b ⋆ c) = 0 := rfl
theorem dupl_K (j : Nat) (a b : Tm) : dupl j (.K ⋆ a ⋆ b) = 0 := rfl
theorem disc_K (j : Nat) (a b : Tm) : disc j (.K ⋆ a ⋆ b) = cnt j b := rfl
theorem dupl_I (j : Nat) (a : Tm) : dupl j (.I ⋆ a) = 0 := rfl
theorem disc_I (j : Nat) (a : Tm) : disc j (.I ⋆ a) = 0 := rfl

/-! ## The ledger, one step -/

/-- **THE LEDGER (one step).**  For a head step `t → t'` with the rules of `S`, `K`, `I`:
`cnt j t' + disc j t = cnt j t + dupl j t`.  An `S` step adds a copy of `c` and discards nothing; a `K` step
discards `b` and copies nothing; an `I` step does neither.  Subtraction-free form of
`cnt j t' = cnt j t + dupl j t − disc j t`. -/
theorem kcnt_step {j : Nat} : ∀ {t t' : Tm}, kstep t = some t' → cnt j t' + disc j t = cnt j t + dupl j t
  | .app f a, t', h => by
    rcases kstep_cases h with ⟨f', hf, rfl⟩ | ⟨y, z, rfl, rfl⟩ | ⟨y, rfl, hy⟩ | ⟨rfl, ha⟩
    · have ih := kcnt_step (j := j) hf
      rw [dupl_app_some a hf, disc_app_some a hf]
      show cnt j f' + cnt j a + disc j f = cnt j f + cnt j a + dupl j f
      omega
    · rw [dupl_S, disc_S]
      show cnt j y + cnt j a + (cnt j z + cnt j a) + 0 = 0 + cnt j y + cnt j z + cnt j a + cnt j a
      omega
    · rw [hy, dupl_K, disc_K]
      show cnt j y + cnt j a = 0 + cnt j y + cnt j a + 0
      omega
    · rw [ha, dupl_I, disc_I]
      show cnt j a + 0 = 0 + cnt j a + 0
      omega
  | .S, _, h => by simp [kstep] at h
  | .K, _, h => by simp [kstep] at h
  | .I, _, h => by simp [kstep] at h
  | .x _, _, h => by simp [kstep] at h

/-! ## The ledger along a run -/

/-- The sum of `dupl` over the `n` steps of the head run from `t` (`0` once the run stops). -/
def kgain (j : Nat) : Nat → Tm → Nat
  | 0, _ => 0
  | n + 1, t => match kstep t with | some t₁ => dupl j t + kgain j n t₁ | none => 0

/-- The sum of `disc` over the `n` steps of the head run from `t`. -/
def kloss (j : Nat) : Nat → Tm → Nat
  | 0, _ => 0
  | n + 1, t => match kstep t with | some t₁ => disc j t + kloss j n t₁ | none => 0

theorem kgain_succ {j n : Nat} {t t₁ : Tm} (e : kstep t = some t₁) : kgain j (n + 1) t = dupl j t + kgain j n t₁ := by
  simp only [kgain, e]
theorem kloss_succ {j n : Nat} {t t₁ : Tm} (e : kstep t = some t₁) : kloss j (n + 1) t = disc j t + kloss j n t₁ := by
  simp only [kloss, e]
theorem krun_succ (n : Nat) (t : Tm) : krun (n + 1) t = (kstep t).bind (krun n) := rfl

/-- **THE LEDGER (a run).**  `krun n t = some u → cnt j u + kloss j n t = cnt j t + kgain j n t`: every occurrence
of `x j` at the end is an occurrence at the start or a copy made by an `S` step, less what `K` steps discarded. -/
theorem kcnt_run {j : Nat} : ∀ (n : Nat) {t u : Tm}, krun n t = some u → cnt j u + kloss j n t = cnt j t + kgain j n t
  | 0, t, u, h => by
    have e : t = u := Option.some.inj h
    subst e; rfl
  | n + 1, t, u, h => by
    cases e : kstep t with
    | none => rw [krun_succ, e] at h; exact nomatch h
    | some t₁ =>
      rw [krun_succ, e] at h
      have h' : krun n t₁ = some u := h
      have ih := kcnt_run (j := j) n h'
      have hs := kcnt_step (j := j) e
      rw [kgain_succ e, kloss_succ e]
      omega

/-! ## Corollaries: the three rules one by one -/

theorem dupl_ton {j : Nat} {t t' : Tm} (h : kstep t = some t') : ∀ R : List Tm, dupl j (ton t R) = dupl j t
  | [] => rfl
  | a :: R => by
    have ih := dupl_ton (j := j) (t := t ⋆ a) (t' := t' ⋆ a) (by rw [kstep_app, h]) R
    show dupl j (ton (t ⋆ a) R) = dupl j t
    rw [ih, dupl_app_some a h]

theorem disc_ton {j : Nat} {t t' : Tm} (h : kstep t = some t') : ∀ R : List Tm, disc j (ton t R) = disc j t
  | [] => rfl
  | a :: R => by
    have ih := disc_ton (j := j) (t := t ⋆ a) (t' := t' ⋆ a) (by rw [kstep_app, h]) R
    show disc j (ton (t ⋆ a) R) = disc j t
    rw [ih, disc_app_some a h]

/-- With `S` at the head and items `a b c R`, the duplicated occurrences are those of `c`. -/
theorem dupl_items {j : Nat} {t a b c : Tm} {R : List Tm} (hS : thd t = .S) (ht : targs t = a :: b :: c :: R) :
    dupl j t = cnt j c := by
  have e := eq_ton t
  rw [hS, ht] at e
  rw [e]
  exact (dupl_ton (kstep_Sabc a b c) R).trans (dupl_S j a b c)

/-- With `K` at the head and items `a b R`, the discarded occurrences are those of `b`. -/
theorem disc_items {j : Nat} {t a b : Tm} {R : List Tm} (hK : thd t = .K) (ht : targs t = a :: b :: R) :
    disc j t = cnt j b := by
  have e := eq_ton t
  rw [hK, ht] at e
  rw [e]
  exact (disc_ton (kstep_Kab a b) R).trans (disc_K j a b)

/-- Nothing is duplicated unless `S` is at the head. -/
theorem dupl_of_thd {j : Nat} : ∀ {t : Tm}, thd t ≠ .S → dupl j t = 0
  | .app f a, h => by
    have hf : thd f ≠ .S := h
    cases e : kstep f with
    | some f' => rw [dupl_app_some a e]; exact dupl_of_thd hf
    | none =>
      simp only [dupl, e]
      match f, hf with
      | .app (.app .S y) z, hf => exact absurd rfl hf
      | .S, _ | .K, _ | .I, _ | .x _, _ => rfl
      | .app .S _, _ | .app .K _, _ | .app .I _, _ | .app (.x _) _, _ => rfl
      | .app (.app .K _) _, _ | .app (.app .I _) _, _ | .app (.app (.x _) _) _, _ => rfl
      | .app (.app (.app _ _) _) _, _ => rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, _ => rfl

/-- Nothing is discarded unless `K` is at the head. -/
theorem disc_of_thd {j : Nat} : ∀ {t : Tm}, thd t ≠ .K → disc j t = 0
  | .app f a, h => by
    have hf : thd f ≠ .K := h
    cases e : kstep f with
    | some f' => rw [disc_app_some a e]; exact disc_of_thd hf
    | none =>
      simp only [disc, e]
      match f, hf with
      | .app .K y, hf => exact absurd rfl hf
      | .S, _ | .K, _ | .I, _ | .x _, _ => rfl
      | .app .S _, _ | .app .I _, _ | .app (.x _) _, _ => rfl
      | .app (.app _ _) _, _ => rfl
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .x _, _ => rfl

/-- **`S` step**: the count grows by exactly `cnt j c` (`GainDup.cnt_step` again, now for `kstep`). -/
theorem kcnt_S {j : Nat} {t t' a b c : Tm} {R : List Tm} (hS : thd t = .S) (ht : targs t = a :: b :: c :: R)
    (h : kstep t = some t') : cnt j t' = cnt j t + cnt j c := by
  have := kcnt_step (j := j) h
  rw [dupl_items hS ht, disc_of_thd (by intro e; rw [hS] at e; cases e)] at this
  omega

/-- **`I` step**: the count does not change. -/
theorem kcnt_I {j : Nat} {t t' : Tm} (hI : thd t = .I) (h : kstep t = some t') : cnt j t' = cnt j t := by
  have := kcnt_step (j := j) h
  rw [dupl_of_thd (by intro e; rw [hI] at e; cases e), disc_of_thd (by intro e; rw [hI] at e; cases e)] at this
  omega

/-- **`K` step**: the count falls by exactly `cnt j b`. -/
theorem kcnt_K {j : Nat} {t t' a b : Tm} {R : List Tm} (hK : thd t = .K) (ht : targs t = a :: b :: R)
    (h : kstep t = some t') : cnt j t' + cnt j b = cnt j t := by
  have := kcnt_step (j := j) h
  rw [disc_items hK ht, dupl_of_thd (by intro e; rw [hK] at e; cases e)] at this
  omega

/-- A `K` step never increases the count. -/
theorem kcnt_K_le {j : Nat} {t t' : Tm} (hK : thd t = .K) (h : kstep t = some t') : cnt j t' ≤ cnt j t := by
  have := kcnt_step (j := j) h
  rw [dupl_of_thd (by intro e; rw [hK] at e; cases e)] at this
  omega

/-! ### `S`-only runs: no loss; the ledger is `GainDup.cnt_run` -/

theorem disc_of_thdS {j : Nat} {t : Tm} (hs : thdS t = true) : disc j t = 0 :=
  disc_of_thd (by intro e; rw [GainDup.thd_of_thdS t hs] at e; cases e)

theorem kloss_trun {j : Nat} : ∀ (n : Nat) {t u : Tm}, trun n t = some u → kloss j n t = 0
  | 0, _, _, _ => rfl
  | n + 1, t, u, h => by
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
      rw [kloss_succ (kstep_of_tstep e'), kloss_trun n h, disc_of_thdS hs]

/-- **`S`-only runs**: `cnt j u = cnt j t + kgain j n t`. -/
theorem kcnt_trun {j : Nat} {n : Nat} {t u : Tm} (h : trun n t = some u) : cnt j u = cnt j t + kgain j n t := by
  have := kcnt_run (j := j) n (krun_of_trun h)
  rw [kloss_trun n h] at this
  omega

/-- On an `S`-only run the two gains agree. -/
theorem kgain_eq_gain {j : Nat} {n : Nat} {t u : Tm} (h : trun n t = some u) : kgain j n t = GainDup.gain j n t := by
  have h1 := kcnt_trun (j := j) h
  have h2 := GainDup.cnt_run (j := j) n h
  omega

/-! ### Instances (kernel-checked) -/

/-- One `S` step `S x0 x1 x2 → x0 x2 (x1 x2)`: `x2` is counted `1 → 2`, `dupl = 1`, `disc = 0`. -/
theorem inst_S : kstep (.S ⋆ .x 0 ⋆ .x 1 ⋆ .x 2) = some (.x 0 ⋆ .x 2 ⋆ (.x 1 ⋆ .x 2)) ∧
    cnt 2 (.S ⋆ .x 0 ⋆ .x 1 ⋆ .x 2) = 1 ∧ cnt 2 (.x 0 ⋆ .x 2 ⋆ (.x 1 ⋆ .x 2)) = 2 ∧
    dupl 2 (.S ⋆ .x 0 ⋆ .x 1 ⋆ .x 2) = 1 ∧ disc 2 (.S ⋆ .x 0 ⋆ .x 1 ⋆ .x 2) = 0 := by decide
/-- One `K` step `K x0 x1 → x0`: `x1` is counted `1 → 0`, `dupl = 0`, `disc = 1`. -/
theorem inst_K : kstep (.K ⋆ .x 0 ⋆ .x 1) = some (.x 0) ∧ cnt 1 (.K ⋆ .x 0 ⋆ .x 1) = 1 ∧ cnt 1 (.x 0) = 0 ∧
    dupl 1 (.K ⋆ .x 0 ⋆ .x 1) = 0 ∧ disc 1 (.K ⋆ .x 0 ⋆ .x 1) = 1 := by decide
/-- One `I` step `I x0 → x0`: `x0` is counted `1 → 1`, `dupl = disc = 0`. -/
theorem inst_I : kstep (.I ⋆ .x 0) = some (.x 0) ∧ cnt 0 (.I ⋆ .x 0) = 1 ∧ cnt 0 (.x 0) = 1 ∧
    dupl 0 (.I ⋆ .x 0) = 0 ∧ disc 0 (.I ⋆ .x 0) = 0 := by decide
/-- A mixed run `S (K x0) I x1 → K x0 x1 (I x1) → x0 (I x1)`: `x1` is counted `1, 2, 1`; gain `1` (the `S` step),
loss `1` (the `K` step). -/
theorem inst_run : krun 2 (.S ⋆ (.K ⋆ .x 0) ⋆ .I ⋆ .x 1) = some (.x 0 ⋆ (.I ⋆ .x 1)) ∧
    cnt 1 (.S ⋆ (.K ⋆ .x 0) ⋆ .I ⋆ .x 1) = 1 ∧ cnt 1 (.x 0 ⋆ (.I ⋆ .x 1)) = 1 ∧
    kgain 1 2 (.S ⋆ (.K ⋆ .x 0) ⋆ .I ⋆ .x 1) = 1 ∧ kloss 1 2 (.S ⋆ (.K ⋆ .x 0) ⋆ .I ⋆ .x 1) = 1 := by decide
/-- `S I x0 x1 → I x1 (x0 x1) → x1 (x0 x1)`: `x1` is counted `1, 2, 2`; gain `1`, loss `0`. -/
theorem inst_SI : krun 2 (.S ⋆ .I ⋆ .x 0 ⋆ .x 1) = some (.x 1 ⋆ (.x 0 ⋆ .x 1)) ∧
    cnt 1 (.S ⋆ .I ⋆ .x 0 ⋆ .x 1) = 1 ∧ cnt 1 (.x 1 ⋆ (.x 0 ⋆ .x 1)) = 2 ∧
    kgain 1 2 (.S ⋆ .I ⋆ .x 0 ⋆ .x 1) = 1 ∧ kloss 1 2 (.S ⋆ .I ⋆ .x 0 ⋆ .x 1) = 0 := by decide

/-! ## `K`-free terms: a head step is an `S` step or an `I` step -/

/-- No `K` occurs. -/
def noK : Tm → Bool
  | .K => false
  | .app f a => noK f && noK a
  | _ => true

theorem noK_app {f a : Tm} : noK (f ⋆ a) = true ↔ noK f = true ∧ noK a = true := by simp [noK]

/-- **`I`-control.**  On a `K`-free term a head step is an `S` step or the `I` step `I a R → a R`. -/
theorem kstep_noK : ∀ {t t' : Tm}, noK t = true → kstep t = some t' →
    tstep t = some t' ∨ ∃ a R, t = ton (.I ⋆ a) R ∧ t' = ton a R
  | .app f a, t', hn, h => by
    have hf : noK f = true := (noK_app.1 hn).1
    rcases kstep_cases h with ⟨f', hf', rfl⟩ | ⟨y, z, rfl, rfl⟩ | ⟨y, rfl, hy⟩ | ⟨rfl, ha⟩
    · rcases kstep_noK hf hf' with hs | ⟨b, R, rfl, rfl⟩
      · left; rw [MultiCounter.tstep_app, hs]
      · right; exact ⟨b, R ++ [a], ton_append _ R [a], ton_append _ R [a]⟩
    · left; rfl
    · simp [noK] at hf
    · right; exact ⟨a, [], rfl, ha⟩
  | .S, _, _, h => by simp [kstep] at h
  | .K, _, _, h => by simp [kstep] at h
  | .I, _, _, h => by simp [kstep] at h
  | .x _, _, _, h => by simp [kstep] at h

/-- A head step keeps a term `K`-free. -/
theorem noK_kstep : ∀ {t t' : Tm}, noK t = true → kstep t = some t' → noK t' = true
  | .app f a, t', hn, h => by
    obtain ⟨hf, ha⟩ := noK_app.1 hn
    rcases kstep_cases h with ⟨f', hf', rfl⟩ | ⟨y, z, rfl, rfl⟩ | ⟨y, rfl, hy⟩ | ⟨rfl, ha'⟩
    · exact noK_app.2 ⟨noK_kstep hf hf', ha⟩
    · have hy := (noK_app.1 (noK_app.1 hf).1).2
      have hz := (noK_app.1 hf).2
      exact noK_app.2 ⟨noK_app.2 ⟨hy, ha⟩, noK_app.2 ⟨hz, ha⟩⟩
    · simp [noK] at hf
    · rw [ha']; exact ha
  | .S, _, _, h => by simp [kstep] at h
  | .K, _, _, h => by simp [kstep] at h
  | .I, _, _, h => by simp [kstep] at h
  | .x _, _, _, h => by simp [kstep] at h

theorem noK_krun : ∀ (n : Nat) {t u : Tm}, noK t = true → krun n t = some u → noK u = true
  | 0, t, u, hn, h => by have e : t = u := Option.some.inj h; subst e; exact hn
  | n + 1, t, u, hn, h => by
    cases e : kstep t with
    | none => rw [krun_succ, e] at h; exact nomatch h
    | some t₁ => rw [krun_succ, e] at h; exact noK_krun n (noK_kstep hn e) h

/-- A term that takes an `S` step has `S` at the head. -/
theorem thdS_of_tstep : ∀ {t t' : Tm}, tstep t = some t' → thdS t = true
  | .app f a, t', h => by
    rw [MultiCounter.tstep_app] at h
    cases hf : tstep f with
    | some f' => exact thdS_of_tstep (t := f) hf
    | none =>
      rw [hf] at h
      match f, h with
      | .app (.app .S y) z, _ => rfl
      | .S, h | .K, h | .I, h | .x _, h => simp at h
      | .app .S _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => simp at h
      | .app (.app .K _) _, h | .app (.app .I _) _, h | .app (.app (.x _) _) _, h => simp at h
      | .app (.app (.app _ _) _) _, h => simp at h
  | .S, _, h => by simp [tstep] at h
  | .K, _, h => by simp [tstep] at h
  | .I, _, h => by simp [tstep] at h
  | .x _, _, h => by simp [tstep] at h

/-- On a `K`-free run nothing is ever discarded: `kloss = 0`. -/
theorem kloss_noK {j : Nat} : ∀ (n : Nat) {t u : Tm}, noK t = true → krun n t = some u → kloss j n t = 0
  | 0, _, _, _, _ => rfl
  | n + 1, t, u, hn, h => by
    cases e : kstep t with
    | none => rw [krun_succ, e] at h; exact nomatch h
    | some t₁ =>
      rw [krun_succ, e] at h
      rw [kloss_succ e, kloss_noK n (noK_kstep hn e) h]
      rcases kstep_noK hn e with hs | ⟨a, R, rfl, -⟩
      · rw [disc_of_thdS (thdS_of_tstep hs)]
      · rw [disc_ton (kstep_Ia a) R, disc_I]

/-- **`S + I` runs never lose an occurrence**: `cnt j u = cnt j t + kgain j n t`. -/
theorem kcnt_noK {j : Nat} {n : Nat} {t u : Tm} (hn : noK t = true) (h : krun n t = some u) :
    cnt j u = cnt j t + kgain j n t := by
  have := kcnt_run (j := j) n h
  rw [kloss_noK n hn h] at this
  omega

/-! ## Kill test 1: the twin-pair law under `I` -/

/-- Some two adjacent items of a list are a twin pair `c`, `b c`. -/
def hasTwin : List Tm → Bool
  | c :: b :: l => (match b with | .app _ c' => c == c' | _ => false) || hasTwin (b :: l)
  | _ => false

theorem hasTwin_cons (a : Tm) : ∀ {l : List Tm}, hasTwin l = true → hasTwin (a :: l) = true
  | [], h => nomatch h
  | b :: l, h => by simp [hasTwin, h]

theorem hasTwin_of_pair (c b : Tm) (R : List Tm) : ∀ pre : List Tm, hasTwin (pre ++ c :: (b ⋆ c) :: R) = true
  | [] => by simp [hasTwin]
  | p :: pre => hasTwin_cons p (hasTwin_of_pair c b R pre)

/-- The twin-pair law (`UnitLaw.twin_pair`) in a Bool form implied by it (`hasTwin_of_pair`; the converse is not proved): after an `S` step some two adjacent items are
`c`, `b c`. -/
theorem twin_pair_S {t u : Tm} (hs : thdS t = true) (h : tstep t = some u) : hasTwin (targs u) = true := by
  obtain ⟨pre, c, b, R, e⟩ := UnitLaw.twin_pair hs h
  rw [e]; exact hasTwin_of_pair c b R pre

/-- The twin-pair law restated for the head step with the rules of `S`, `K`, `I`. -/
def TwinPairK : Prop := ∀ {t u : Tm}, kstep t = some u → hasTwin (targs u) = true

/-- `T_g` (`UnitLaw.Tg`) has no twin pair. -/
theorem tg_no_twin : hasTwin (targs UnitLaw.Tg) = false := by decide

/-- **The `I` analogue of `UnitLaw.tg_step_K`**: `I T_g →1 T_g`. -/
theorem tg_step_I : krun 1 (.I ⋆ UnitLaw.Tg) = some UnitLaw.Tg := rfl

/-- **Kill test 1: the twin-pair law FAILS under `I` with nothing deleted.**  The step `I T_g → T_g` is a head step
with the rules of `S`, `K`, `I`, its source has no `K`, it discards no occurrence of any variable
(`disc = 0`, every count unchanged), and its result has no twin pair. -/
theorem twin_pair_fails_I : ¬ TwinPairK := fun h => by
  have := h (t := .I ⋆ UnitLaw.Tg) (u := UnitLaw.Tg) rfl
  rw [tg_no_twin] at this; exact nomatch this

theorem tg_I_ledger (j : Nat) : noK (.I ⋆ UnitLaw.Tg) = true ∧ disc j (.I ⋆ UnitLaw.Tg) = 0 ∧
    dupl j (.I ⋆ UnitLaw.Tg) = 0 ∧ cnt j UnitLaw.Tg = cnt j (.I ⋆ UnitLaw.Tg) :=
  ⟨by decide, rfl, rfl, (Nat.zero_add _).symm⟩

/-- For comparison, the `K` witness `K T_g y → T_g` of `UnitLaw.tg_step_K` discards `y`: `disc j = cnt j y`. -/
theorem tg_K_ledger (j : Nat) (y : Tm) : disc j (.K ⋆ UnitLaw.Tg ⋆ y) = cnt j y := rfl

/-! ## Kill test 2: S41's five failing laws under `S + I` (the placebo arm)

For each law: the `K` witness of S41, and the `I` analogue (every `K` of the witness term replaced by `I`, the
same `krun`).  Law 2 (last occurrences) and law 3 (twin pair) are decided for all of `S + I`; laws 1, 4, 5 only
at their witnesses. -/

/-- **Law 2 (last occurrences) SURVIVES `I`**: on a `K`-free term the order of last occurrences is kept by every
head run (`OrbitNestS.lastOcc_tstep` for the `S` steps, `KControl.lastOcc_I` for the `I` steps). -/
theorem lastOcc_noK : ∀ (n : Nat) {t v : Tm}, noK t = true → krun n t = some v →
    OrbitImage.OrbitNestS.lastOcc v = OrbitImage.OrbitNestS.lastOcc t
  | 0, t, v, _, h => by have e : t = v := Option.some.inj h; subst e; rfl
  | n + 1, t, v, hn, h => by
    cases e : kstep t with
    | none => rw [krun_succ, e] at h; exact nomatch h
    | some t₁ =>
      rw [krun_succ, e] at h
      have ih := lastOcc_noK n (noK_kstep hn e) h
      rcases kstep_noK hn e with hs | ⟨a, R, rfl, rfl⟩
      · rw [ih]; exact OrbitImage.OrbitNestS.lastOcc_tstep hs
      · rw [ih]; exact (OrbitImage.KControl.lastOcc_I a R).2

/-- The `I` analogue of `KControl.lastOcc_fails_K`: `I (x0 x1) x0 → x0 x1 x0`, order `[1, 0]` kept. -/
theorem lastOcc_I_witness : krun 1 (.I ⋆ (.x 0 ⋆ .x 1) ⋆ .x 0) = some (.x 0 ⋆ .x 1 ⋆ .x 0) ∧
    OrbitImage.OrbitNestS.lastOcc (.I ⋆ (.x 0 ⋆ .x 1) ⋆ .x 0) = [1, 0] ∧
    OrbitImage.OrbitNestS.lastOcc (.x 0 ⋆ .x 1 ⋆ .x 0) = [1, 0] := by decide

/-- The `I` analogue of `KControl.tDec`: `S (I (S (S I (I S)))) I`. -/
def tDecI : Tm := .S ⋆ (.I ⋆ (.S ⋆ (.S ⋆ .I ⋆ (.I ⋆ .S)))) ⋆ .I

/-- **Law 1 (no decrement), `I` analogue of the witness: does not break the law.**  `tDecI Z e` reaches
`Z (I S (I Z)) (Z (I Z)) e` in 6 steps and stops; the first argument is `I`-headed, not `N`-headed. -/
theorem dec_run_I : krun 6 (ton tDecI [TwinLaw.Z, TwinLaw.e]) =
      some (ton TwinLaw.Z [.I ⋆ .S ⋆ (.I ⋆ TwinLaw.Z), TwinLaw.Z ⋆ (.I ⋆ TwinLaw.Z), TwinLaw.e]) ∧
    krun 7 (ton tDecI [TwinLaw.Z, TwinLaw.e]) = none ∧ noK tDecI = true ∧
    thd (.I ⋆ .S ⋆ (.I ⋆ TwinLaw.Z)) = .I := by decide

/-- The `I` analogue of `RaceForget`'s `u = K (K (K I))`: `u = I (I (I I))`. -/
def uI : Term := I ⬝ (I ⬝ (I ⬝ I))

theorem exit_I_aux (h1 h2 h3 : Term) : iter 4 (uI ⬝ h1 ⬝ h2 ⬝ h3) = some (h1 ⬝ h2 ⬝ h3) := rfl

/-- **Law 4 (the run after a race), `I` analogue of the witness: does not break the law.**  Four `I` steps
remove `u` and leave `H (D H) (c G H) β` with `H = N G`: the head after four steps is the head of `N`, for every
`X` and `β`. -/
theorem exit_I (c N X : Term) (β : List Term) :
    iter 4 (Forget.Exit uI c N X β) = some (SteeredLoop.on
      (N ⬝ (S ⬝ uI ⬝ (Race.L c N ⬝ X)) ⬝ (Race.L c N ⬝ X ⬝ (N ⬝ (S ⬝ uI ⬝ (Race.L c N ⬝ X)))) ⬝
        (c ⬝ (S ⬝ uI ⬝ (Race.L c N ⬝ X)) ⬝ (N ⬝ (S ⬝ uI ⬝ (Race.L c N ⬝ X))))) β) :=
  RaceForget.iter_on β (exit_I_aux _ _ _)

theorem exit_I_head (c N X : Term) (β : List Term) :
    (iter 4 (Forget.Exit uI c N X β)).map Forget.atom = some (Forget.atom N) := by
  rw [exit_I]; exact congrArg Option.some ((Forget.atom_on β _).trans rfl)

/-- The conclusion of the law holds at the `I` witness: the same head for every `X`, `X'`, `β`, `β'`
(compare `RaceForget.exit_parallel_fails_K`). -/
theorem exit_I_parallel (c N X X' : Term) (β β' : List Term) :
    (iter 4 (Forget.Exit uI c N X β)).map Forget.atom = (iter 4 (Forget.Exit uI c N X' β')).map Forget.atom := by
  rw [exit_I_head, exit_I_head]

/-- The `I` analogue of `KControl.cBatonK`: outer context `S (I (S I)) [·]`, everything else the same. -/
def cBatonI : OrbitNest.NCert := { OrbitImage.KControl.cBatonK with octx := .S ⋆ (.I ⋆ (.S ⋆ .I)) ⋆ .x 0 }

/-- **Law 5 (baton), `I` analogue of the witness: does not break the law.**  `I (S y g' Y P) →⁵ g' Y (Y (g' Y)) P`
with `y = I (S I)`, stuck with the unit `g' = x 0` at the head; the frame end `P (g' Y P)` is never reached
(the `K` of `cBatonK` discarded `Y`; `I` keeps it, and it blocks the head). -/
theorem batonI_run : krun 5 cBatonI.ifStart = some (.x 0 ⋆ .x 1 ⋆ (.x 1 ⋆ (.x 0 ⋆ .x 1)) ⋆ .x 3) ∧
    krun 6 cBatonI.ifStart = none ∧ cBatonI.ifEnd = .x 3 ⋆ (.x 0 ⋆ .x 1 ⋆ .x 3) ∧ noK cBatonI.ifStart = true ∧
    (∀ n, n < 7 → krun n cBatonI.ifStart ≠ some cBatonI.ifEnd) := by decide

/-! ## Kill test 3: counters against occurrence counts (`c15`, `c39`, `ofMulti c21`)

Per phase `i` and slot `j` the occurrence count `cnt j` of the slot variable `x j` at the frame start and the
frame end (`KCert.frameStart`, `KCert.frameEnd`; the frame is an `S`-only run, so the increase is
`GainDup.gain`), the same for the block, against the counter increment `nAt` (layers) and `Φ.x` (drift). -/

section counters
open MultiCounter (KCert ofMulti)
open MultiCounter.Ex15 (c15 c15m)
open MultiCounter.Ex39 (c39)
open MultiCounter.Ex21 (c21)

/-- `c15`: over the frame `x 1` (the counter `Y`) is counted `1 → 2` (gain `1`: the frame copies `Y` into both
slots, `src = [1, 1]`); over the block `x 0 : 1 → 14`, `x 1 : 1 → 15` (the four pushed entries carry copies).
The counter itself grows by one LAYER per phase (`nAt`, `nxt15`), drift `1`. -/
theorem occ15 : cnt 1 (c15.frameStart (c15.ph 0)) = 1 ∧ cnt 1 (c15.frameEnd (c15.ph 0) (c15.ph 1)) = 2 ∧
    GainDup.gain 1 (c15.ph 0).frameLen (c15.frameStart (c15.ph 0)) = 1 ∧
    cnt 0 (c15.blockStart (c15.ph 0)) = 1 ∧ cnt 0 (c15.blockEnd (c15.ph 0)) = 14 ∧
    cnt 1 (c15.blockStart (c15.ph 0)) = 1 ∧ cnt 1 (c15.blockEnd (c15.ph 0)) = 15 ∧
    c15.nAt 0 1 = 3 ∧ c15.nAt 1 1 = 4 ∧ c15.nAt 2 1 = 5 ∧ c15m.drift = 1 := by decide

/-- `c39`: over the frame `x 1 : 1 → 10` (gain `9`: the two pushed frame entries hold eight copies of `Y`); over
the block `x 0 : 1 → 6`, `x 1 : 1 → 7`.  The counter grows by one layer per phase. -/
theorem occ39 : cnt 1 (c39.frameStart (c39.ph 0)) = 1 ∧ cnt 1 (c39.frameEnd (c39.ph 0) (c39.ph 1)) = 10 ∧
    GainDup.gain 1 (c39.ph 0).frameLen (c39.frameStart (c39.ph 0)) = 9 ∧
    cnt 0 (c39.blockStart (c39.ph 0)) = 1 ∧ cnt 0 (c39.blockEnd (c39.ph 0)) = 6 ∧
    cnt 1 (c39.blockStart (c39.ph 0)) = 1 ∧ cnt 1 (c39.blockEnd (c39.ph 0)) = 7 ∧
    c39.nAt 0 1 = 4 ∧ c39.nAt 1 1 = 5 ∧ c39.nAt 2 1 = 6 := by decide

/-- `ofMulti c21` (two phases, one cycle): frames `x 1 : 1 → 19` (gain `18`) and `2 → 38` (gain `36`); blocks
`x 0 : 1 → 4`, `x 1 : 1 → 6` and `x 0 : 1 → 4`, `x 1 : 2 → 12`.  The counter grows by one layer per CYCLE
(`nAt r 1 = 2, 2, 3, 3, 4`), drift `1`. -/
theorem occ21 : cnt 1 ((ofMulti c21).frameStart ((ofMulti c21).ph 0)) = 1 ∧
    cnt 1 ((ofMulti c21).frameEnd ((ofMulti c21).ph 0) ((ofMulti c21).ph 1)) = 19 ∧
    GainDup.gain 1 ((ofMulti c21).ph 0).frameLen ((ofMulti c21).frameStart ((ofMulti c21).ph 0)) = 18 ∧
    cnt 1 ((ofMulti c21).frameStart ((ofMulti c21).ph 1)) = 2 ∧
    cnt 1 ((ofMulti c21).frameEnd ((ofMulti c21).ph 1) ((ofMulti c21).ph 2)) = 38 ∧
    GainDup.gain 1 ((ofMulti c21).ph 1).frameLen ((ofMulti c21).frameStart ((ofMulti c21).ph 1)) = 36 ∧
    cnt 0 ((ofMulti c21).blockStart ((ofMulti c21).ph 0)) = 1 ∧ cnt 0 ((ofMulti c21).blockEnd ((ofMulti c21).ph 0)) = 4 ∧
    cnt 1 ((ofMulti c21).blockStart ((ofMulti c21).ph 0)) = 1 ∧ cnt 1 ((ofMulti c21).blockEnd ((ofMulti c21).ph 0)) = 6 ∧
    cnt 0 ((ofMulti c21).blockStart ((ofMulti c21).ph 1)) = 1 ∧ cnt 0 ((ofMulti c21).blockEnd ((ofMulti c21).ph 1)) = 4 ∧
    cnt 1 ((ofMulti c21).blockStart ((ofMulti c21).ph 1)) = 2 ∧ cnt 1 ((ofMulti c21).blockEnd ((ofMulti c21).ph 1)) = 12 ∧
    (ofMulti c21).nAt 0 1 = 2 ∧ (ofMulti c21).nAt 1 1 = 2 ∧ (ofMulti c21).nAt 2 1 = 3 ∧ (ofMulti c21).nAt 3 1 = 3 ∧
    (ofMulti c21).nAt 4 1 = 4 ∧ c21.drift = 1 := by decide

/-- The Heisenberg images: `Φ c15m = (1, 12, 25)`, `Φ c21 = (1, 8, 16)` (`MultiCounter.Ex21.c21`;
`OrbitHeis.phi_c21` gives `(1, 16, 37)` for `MultiCert.c21`).  In each, `x = 1`: one layer per cycle. -/
theorem phi_counters : OrbitHeis.Phi c15m = ⟨1, 12, 25⟩ ∧ OrbitHeis.Phi c21 = ⟨1, 8, 16⟩ := by decide +kernel

end counters
end Ledger
