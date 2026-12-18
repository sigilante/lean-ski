import Ski.RenewCell
import Ski.OrbitCouple

/-!
# Alternation: a slot is consumed only while a chain stands among its three front items (Goal O, part 1)

S-only head run `StallLaw.trun`.  A *chain* is `S`, `S S`, `S (S S)`, … (`FifthArg.chain`).

PROVED.
* `alternation` (spine form).  Let a term have spine `h a1 … an` and let `j ≥ 3`.  If the prefix term
  `h a1 … a_{j−3}`, `a_{j−2}` and `a_{j−1}` are not chains and the leaf condition holds for `T = a_j`
  (`FifthArg.Start`: `T` is an application, or an atom occurring in none of the three), then every term reached
  has arguments `F ++ [N, a_j, a_{j+1}, …, a_n]`: `a_j` and all slots behind it are never used, copied or moved.
  This is NOT a new law: it is `ChainGate.locality` (`FifthArg.run_rest` + `last_kept`) restated on spines.
* `alternation_run`: since every reached term is a start, the same holds from every point of a run;
  `consumed_needs_chain` (contrapositive): if a slot (with its leaf condition) is later used or moved, then at
  EVERY earlier time at which it had three front items, one of them was a chain.
* Corollaries (with the hypotheses each needs):
  - TapeHead (`P x1 x2 x3`, `x 3 ∉ P`, `P` NOT a chain): `tape_untouched'` (an instance) and `tape_never_head'`
    (the instance at the predecessor plus one step: the new head is the head of the first item).  For `P` a chain
    the law is silent; TapeHead uses `chain_head` there.
  - ChainGate (`P C0 C1 T`, closed pure-`S` non-chains): `cont_dead'` for every `T ≠ S`.  The case `T = S` is the
    REPEATED-ATOM case (`S` occurs in `P`): not covered by the law; ChainGate covers it by the substitution lift.
  - RenewCell: `word_k1_dead` (`S y0 (S y1 R) k0 k1`, `y0` a non-chain): `k1` is dead from time 0 (front items
    `S y0`, `S y1 R`, `k0`).  This is the `k1`-dead step inside `no_renew`.  `chain_layout_k1_dead`: in the layout
    `(c, k0, k1)` the law is silent at time 0 (`c` is a front item of `k1`) and applies at time 1 (front items
    `x c`, `R c`, `k0`) when `x c` is not a chain: `one_live_letter` as an instance of `alternation_run`.
  - TapeCell, R-first layout `X R C0 C1` (`X` closed pure-`S`, not a chain): `rfirst_C1_dead`, `C1` is never used.
    TapeCell's own laws are NOT instances: `Arg` (`no_store_first`, `no_store_prog`) constrains how the LIVE
    rest `R` (the slot right after `X`, which has fewer than three front items or a chain prefix) may be used —
    never as the bare first argument of a term with a variable — which says nothing about liveness;
    `no_wrapped_first` is S19's ordering law.  The alternation law neither implies nor is implied by them.
NOT COVERED.  Interleaved layouts (a chain among the three front items of each datum, e.g. `(c, k0, c, k1)`):
the law is silent there by design.  Repeated atoms (`T` an atom occurring in a front item).  Nothing about
universality.
-/

namespace Alternation

open StallLaw (Tm trun tstep thdS ton thd targs)
open FifthArg (chain lf Start)
open ChainGate (ps lf_ps locality Cl3)

local infixl:100 " ⋆ " => Tm.app

theorem spine (h : Tm) (pre : List Tm) (p q T : Tm) (r : List Tm) :
    ton h (pre ++ p :: q :: T :: r) = ton (ton h pre ⋆ p ⋆ q ⋆ T) r := by
  rw [TwinLaw.ton_append]; rfl

/-- **The alternation law, spine form.** -/
theorem alternation (h : Tm) (pre : List Tm) {p q T : Tm} (r : List Tm) (hst : Start (ton h pre) p q T)
    {n : Nat} {w : Tm} (hrun : trun n (ton h (pre ++ p :: q :: T :: r)) = some w) :
    ∃ F N, targs w = F ++ [N, T] ++ r ∧ (∀ y ∈ F, lf T y = false) ∧ lf T N = false := by
  rw [spine] at hrun
  exact locality hst r hrun

/-- Runs compose: the tail of a run is a run from the intermediate term. -/
theorem trun_from {m k : Nat} {t u w : Tm} (hu : trun m t = some u) (hw : trun (m + k) t = some w) :
    trun k u = some w := by
  rw [OrbitImage.OrbitCouple.trun_add k m t, hu] at hw; exact hw

/-- **Along a run.**  If at time `m` the term is `P p q T r…` with `Start P p q T`, then at every later time
`m + k` the arguments are `F ++ [N, T] ++ r`. -/
theorem alternation_run {t u w : Tm} {m k : Nat} (hu : trun m t = some u) (hw : trun (m + k) t = some w)
    {P p q T : Tm} {r : List Tm} (hsh : u = ton (P ⋆ p ⋆ q ⋆ T) r) (hst : Start P p q T) :
    ∃ F N, targs w = F ++ [N, T] ++ r ∧ (∀ y ∈ F, lf T y = false) ∧ lf T N = false := by
  have h := trun_from hu hw
  rw [hsh] at h
  exact locality hst r h

/-- **A consumed slot had a chain in front.**  If the slot `T` (with its leaf condition) does not keep its place
at some later time, then at time `m` one of its three front items was a chain. -/
theorem consumed_needs_chain {t u w : Tm} {m k : Nat} (hu : trun m t = some u) (hw : trun (m + k) t = some w)
    {P p q T : Tm} {r : List Tm} (hsh : u = ton (P ⋆ p ⋆ q ⋆ T) r)
    (hP : lf T P = false) (hp : lf T p = false) (hq : lf T q = false)
    (hmoved : ¬ ∃ F N, targs w = F ++ [N, T] ++ r) :
    chain P = true ∨ chain p = true ∨ chain q = true := by
  cases cP : chain P with
  | true => exact Or.inl rfl
  | false =>
    cases cp : chain p with
    | true => exact Or.inr (Or.inl rfl)
    | false =>
      cases cq : chain q with
      | true => exact Or.inr (Or.inr rfl)
      | false =>
        obtain ⟨F, N, e, -⟩ := alternation_run hu hw hsh ⟨hP, hp, hq, cP, cp, cq⟩
        exact absurd ⟨F, N, e⟩ hmoved

/-! ## Corollaries: the four layouts -/

/-- The last step of a run. -/
theorem trun_last {n : Nat} {t w : Tm} (h : trun (n + 1) t = some w) :
    ∃ u, trun n t = some u ∧ thdS u = true ∧ tstep u = some w := by
  rw [OrbitImage.OrbitCouple.trun_add 1 n t] at h
  cases hu : trun n t with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    cases hs : thdS u with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep u with
      | none => simp [trun, hs, h1] at h
      | some u' =>
        simp only [Option.bind_some, trun, hs, h1, if_true, Option.some.injEq] at h
        subst h
        exact ⟨u, rfl, hs, h1⟩

/-- TapeHead, `P` not a chain: `tape_untouched` as an instance of the law. -/
theorem tape_untouched' {P : Tm} (hP : lf (.x 3) P = false) (hc : chain P = false) {n : Nat} {u : Tm}
    (h : trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = some u) :
    ∃ F N, targs u = F ++ [N, .x 3] ∧ (∀ y ∈ F, lf (.x 3) y = false) ∧ lf (.x 3) N = false := by
  obtain ⟨F, N, e, hF, hN⟩ := alternation P [] (r := []) ⟨hP, by decide, by decide, hc, rfl, rfl⟩ h
  exact ⟨F, N, by rw [e, List.append_nil], hF, hN⟩

/-- TapeHead, `P` not a chain: `tape_never_head` from the law at the predecessor (the new head is the head of
the first item, which holds no `x 3`). -/
theorem tape_never_head' {P : Tm} (hP : lf (.x 3) P = false) (hc : chain P = false) :
    ∀ {n : Nat} {w : Tm}, trun n (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = some w → thd w ≠ .x 3
  | 0, w, h, e => by
    simp only [trun, Option.some.injEq] at h; subst h
    have := TapeHead.lf_thd (.x 3) P hP
    rw [show thd (P ⋆ .x 1 ⋆ .x 2 ⋆ .x 3) = thd P from rfl] at e
    rw [e] at this; simp [lf] at this
  | n + 1, w, h, e => by
    obtain ⟨u, hu, hs, h1⟩ := trun_last h
    obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h1
    obtain ⟨hd, -⟩ := TwinLaw.step_items hs ht h1
    obtain ⟨F, N, eF, hF, -⟩ := tape_untouched' hP hc hu
    rw [ht] at eF
    have ha : lf (.x 3) a = false := by
      match F, eF, hF with
      | [], eF, _ => simp at eF
      | y :: F', eF, hF =>
        simp only [List.cons_append, List.cons.injEq] at eF
        rw [eF.1]; exact hF y (List.mem_cons_self ..)
    have := TapeHead.lf_thd (.x 3) a ha
    rw [← hd, e] at this; simp [lf] at this

/-- ChainGate: `closed_cont_dead`'s "T unused" from the law, for every `T ≠ S`.  (`T = S` occurs in `P`: the
repeated-atom case, outside the law.) -/
theorem cont_dead' {P C0 C1 : Tm} (h : Cl3 P C0 C1) {T : Tm} (hT : T ≠ .S) {n : Nat} {w : Tm}
    (hr : trun n (P ⋆ C0 ⋆ C1 ⋆ T) = some w) :
    ∃ F N, targs w = F ++ [N, T] ∧ (∀ y ∈ F, lf T y = false) ∧ lf T N = false := by
  obtain ⟨F, N, e, hF, hN⟩ :=
    alternation P [] (r := []) ⟨lf_ps hT h.pP, lf_ps hT h.p0, lf_ps hT h.p1, h.cP, h.c0, h.c1⟩ hr
  exact ⟨F, N, by rw [e, List.append_nil], hF, hN⟩

/-- RenewCell: in the word `S y0 (S y1 R) k0 k1` (`y0` not a chain) `k1` is dead FROM TIME 0: its front items
are `S y0`, `S y1 R`, `k0`.  This is the `k1`-dead step inside `no_renew`. -/
theorem word_k1_dead {y0 y1 : Tm} (p0 : ps y0 = true) (c0 : chain y0 = false) (p1 : ps y1 = true)
    {n : Nat} {w : Tm} (h : trun n (RenewCell.word y0 y1) = some w) :
    ∃ F N, targs w = F ++ [N, .x 1] ∧ (∀ y ∈ F, lf (.x 1) y = false) ∧ lf (.x 1) N = false := by
  have l0 : lf (.x 1) (.S ⋆ y0) = false := by
    show (lf (.x 1) .S || lf (.x 1) y0) = false
    rw [lf_ps RenewCell.x1_ne_S p0]; rfl
  have l1 : lf (.x 1) (RenewCell.cell y1 (.x 7)) = false := by
    show ((lf (.x 1) .S || lf (.x 1) y1) || lf (.x 1) (.x 7)) = false
    rw [lf_ps RenewCell.x1_ne_S p1]; rfl
  obtain ⟨F, N, e, hF, hN⟩ := alternation (.S ⋆ y0) [] (r := []) ⟨l0, l1, by decide, c0, rfl, rfl⟩ h
  exact ⟨F, N, by rw [e, List.append_nil], hF, hN⟩

/-- RenewCell, layout `(c, k0, k1)`: at time 0 a front item of `k1` is the chain `c` (the law is silent); at
time 1 the front items are `x c`, `R c`, `k0`, so `k1` is dead whenever `x c` is not a chain
(`one_live_letter`, as an instance of `alternation_run`). -/
theorem chain_layout_k1_dead {x c : Tm} (px : ps x = true) (pc : ps c = true) (hc : chain (x ⋆ c) = false)
    {n : Nat} {w : Tm} (h : trun (1 + n) (RenewCell.cell x (.x 7) ⋆ c ⋆ .x 0 ⋆ .x 1) = some w) :
    ∃ F N, targs w = F ++ [N, .x 1] ∧ (∀ y ∈ F, lf (.x 1) y = false) ∧ lf (.x 1) N = false := by
  have hu : trun 1 (RenewCell.cell x (.x 7) ⋆ c ⋆ .x 0 ⋆ .x 1) =
      some (x ⋆ c ⋆ (.x 7 ⋆ c) ⋆ .x 0 ⋆ .x 1) := rfl
  have pxc : ps (x ⋆ c) = true := by simp [ps, px, pc]
  have l1 : lf (.x 1) (.x 7 ⋆ c) = false := by
    show (lf (.x 1) (.x 7) || lf (.x 1) c) = false
    rw [lf_ps RenewCell.x1_ne_S pc]; rfl
  obtain ⟨F, N, e, hF, hN⟩ := alternation_run (P := x ⋆ c) (p := .x 7 ⋆ c) (q := .x 0) (T := .x 1)
    (r := []) hu h rfl ⟨lf_ps RenewCell.x1_ne_S pxc, l1, by decide, hc, rfl, rfl⟩
  exact ⟨F, N, by rw [e, List.append_nil], hF, hN⟩

/-- TapeCell, R-first layout `X R C0 C1` (`X` closed pure-`S`, not a chain): `C1` is never used. -/
theorem rfirst_C1_dead {X : Tm} (pX : ps X = true) (cX : chain X = false) {n : Nat} {w : Tm}
    (h : trun n (X ⋆ .x 0 ⋆ .x 1 ⋆ .x 2) = some w) :
    ∃ F N, targs w = F ++ [N, .x 2] ∧ (∀ y ∈ F, lf (.x 2) y = false) ∧ lf (.x 2) N = false := by
  obtain ⟨F, N, e, hF, hN⟩ :=
    alternation X [] (r := []) ⟨lf_ps (by decide) pX, by decide, by decide, cX, rfl, rfl⟩ h
  exact ⟨F, N, by rw [e, List.append_nil], hF, hN⟩

end Alternation
