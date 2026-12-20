import Ski.NoQuine
import Ski.ReloadFix
open Term HnfS

/-!
# NoSelfRebuild: on opaque arguments a pure program never builds a pure term around itself

Notes: `notes/P3-ORBIT-ALGEBRA.md` (2026-12-20, after Goal R).  Paper S46, Question 7 (the self-rebuilder),
is answered here in the negative, as a corollary of paper S34's descent invariant (`NoQuine.run`, `NoQuine.Der`)
and Waldmann's no-ground-loop theorem (`HeadRec.no_ground_loop`).

PROVED (S-rule head runs `Hd`; `K` and `I` are inert atoms; "pure" = built from `S` alone; the taint is "contains
`K` or `I`", as in `NoQuine`):
* `only_self`: under two of `NoQuine.never_arg`'s hypotheses on the start `t0` (it is `Good`, and its pure subterms
  are subterms of the pure `w`; `w` may be an argument of `t0`), every PURE subterm `T` of every term of the head run
  that contains `w` IS `w`.
  Proof: by `NoQuine.run`, `T` lies in a weak reduct `v` of a subterm `s` of `w`.  Zero steps: `T ⊑ s ⊑ w ⊑ T`, so
  `T = w` by size.  At least one step: `s ⊑ w ⊑ T ⊑ v` and `s →⁺ v` is a ground loop, against Waldmann.
* `only_self_on`: the same for the start `w x₁ … x_j` with opaque arguments in the sense of `NoQuine.opaqueArgs`
  (each `x` tainted, `Good`, and its pure subterms are subterms of `w`); `inert_ok`: `K` and `I` are such arguments.
* `no_self_rebuilder` (S46 Question 7, answered NO): for pure `Ψ`, pure `e`, opaque arguments (in particular
  inert atoms) and every `k`, no term of the head run of `Ψ x₁ … x_j` contains the store
  `mus (ba e (cb Ψ)) k` (`k` letters `mu` on the base `ba e (cb Ψ)`) as a subterm; in particular none is
  `mus (ba e (cb Ψ)) k ⬝ r₁ ⋯ r_q` (`no_self_rebuilder_on`).
* `no_fix`: about the fixed-point base program of `ReloadFix`, whose header asks for
  `Cz ⬝ n ⬝ R ↠ R ⬝ hl (mus (ba e Cz') m) R ⬝ …` with `Cz'` a base of the same kind.  Proved only in the case
  `Cz' = Cz` and only on the start `Cz ⬝ nn u ⬝ R` with inert atoms `u`, `R` (count `nn u = S ⬝ S ⬝ u`): for pure `Cz`
  containing `S ⬝ S` and pure `e`, no term of that run contains `mus (ba e Cz) m`, for any `m`.  The loop's own
  call (`ReloadBase.zero`, where the count's base is `J (cb Y) ⬝ G` and the reader is not an atom) is NOT of this form.
* `gone` (gone after one step): for pure `w` and inert atoms `x₁ … x_j`, no term of the head run of `w x₁ ⋯ x_j`
  after the first step contains `w` at all.  The first step consumes the occurrence of `w` in the start
  (`gone_one`: every old piece of that step is a proper subterm of `w` or an atom, and a new node equal to `w`
  is excluded by `NoQuine.no_pure_birth`), and a later occurrence would be a new pure node containing `w`
  (`keep`).  `no_return`: so `w x₁ ⋯ x_j ↠⁺ w y₁ ⋯ y_q` never holds; with `w = Φ ⬝ D` (`Φ`, `D` pure), the node
  `Φ ⬝ D` never forms again on inert data (the two terms may still occur separately).

WHAT THIS IS NOT.  The law needs opaque arguments: pure arguments that are not subterms of `w` break the
hypothesis on pure subterms (`S S S S → S S (S S)`, `NoQuine`).  For a start `Φ ⬝ D ⬝ x₁ ⋯` with pure `Φ`, a pure
description `D` and inert `xᵢ`, take `w = Φ ⬝ D`: the laws then exclude pure nodes properly containing `Φ ⬝ D`
(`only_self_on`) and every node containing `Φ ⬝ D` after the first step (`gone`), but NOT a store built around `Φ`
alone or `D` alone, nor a node such as `Φ ⬝ (D ⬝ x)` that holds both without containing `Φ ⬝ D`: `gone` speaks only
of `Φ ⬝ D`, and `Φ` alone does not meet the hypotheses when `D` is not a subterm of it.  `only_self` speaks of PURE
nodes only; a tainted node may contain `w` (e.g. `w ⬝ K` in the start).  `gone` needs inert atoms (an opaque
argument such as `w ⬝ K` carries `w` along).  The inert atoms are `K` and `I` only; other variables would need a
renaming lemma that is not here.  Nothing about universality.
-/

namespace NoSelfRebuild
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)
open Taint (Good tb)
open TransferLoop (sz)
open StackTable (mu fm)
open MuPair (mus)
open SameCopy (ba nn)

/-- A subterm in the sense of `HeadRec.Sub` is one in the sense of `Occ`. -/
theorem occ_of_sub {a b : Term} (h : HeadRec.Sub a b) : Occ a b := by
  induction h with
  | refl => exact .refl
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

/-- A subterm at least as large as the whole is the whole. -/
theorem occ_eq_of_sz {a b : Term} (h : Occ a b) (hs : sz b ≤ sz a) : a = b := by
  cases h with
  | refl => rfl
  | left x h' => have := h'.sz_le; have := TransferLoop.sz_pos x; simp only [sz] at hs; omega
  | right f h' => have := h'.sz_le; have := TransferLoop.sz_pos f; simp only [sz] at hs; omega

/-- **Only `w` itself.**  Under two of `NoQuine.never_arg`'s hypotheses on the start, a pure subterm of a term of the
head run that contains `w` is `w`. -/
theorem only_self {w t0 : Term} (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hw : PureS w)
    {n : Nat} {v : Term} (h : Hd n t0 v) {T : Term} (hT : Occ T v) (hp : tb T = false) (hwT : Occ w T) :
    T = w := by
  have D0 : ∀ T, Occ T t0 → tb T = false → NoQuine.Der w T :=
    fun T hT hc => ⟨T, T, h0 T hT hc, .refl _, .refl⟩
  obtain ⟨-, D⟩ := NoQuine.run h g0 D0
  obtain ⟨s, u, h1, h2, h3⟩ := D T hT hp
  cases h2 with
  | refl =>
    have hTw : Occ T w := (occ_of_sub h3).trans h1
    exact (occ_eq_of_sz hwT hTw.sz_le).symm
  | step st rest =>
    exact (HeadRec.no_ground_loop (NoQuine.pure_of_tb (NoQuine.tb_occ h1 (NoQuine.tb_of_pure hw))) st rest
      (HeadRec.Sub.trans (NoQuine.occ_sub (h1.trans hwT)) h3)).elim

/-- Opaque arguments in the sense of `NoQuine.opaqueArgs`. -/
def Opaque (w x : Term) : Prop :=
  tb x = true ∧ Good (fun t => tb t = true) x ∧ ∀ T, Occ T x → tb T = false → Occ T w

/-- The inert atoms are opaque arguments for every `w`. -/
theorem inert_ok (w x : Term) (hx : x = K ∨ x = I) : Opaque w x := by
  rcases hx with rfl | rfl
  · refine ⟨rfl, trivial, fun T hT hc => ?_⟩
    cases hT; cases hc
  · refine ⟨rfl, trivial, fun T hT hc => ?_⟩
    cases hT; cases hc

/-- The start `w x₁ ⋯ x_j` with opaque arguments meets `only_self`'s hypotheses (as in `NoQuine.opaqueArgs`). -/
theorem start_ok (w : Term) (hw : PureS w) (xs : List Term) (hx : ∀ x ∈ xs, Opaque w x) :
    Good (fun t => tb t = true) (on w xs) ∧ ∀ T, Occ T (on w xs) → tb T = false → Occ T w := by
  have hwp := NoQuine.tb_of_pure hw
  refine ⟨Taint.good_on xs w (Taint.good_clean hwp) (fun x hm => ⟨(hx x hm).2.1, (hx x hm).1⟩), ?_⟩
  intro T hT hc
  rcases Adjacency.occ_on w xs hT with h1 | ⟨z, hz, h1⟩ | ⟨l₁, z, l₂, e, rfl⟩
  · exact h1
  · exact (hx z hz).2.2 T h1 hc
  · have hzt := (hx z (by rw [e]; simp)).1
    have := ((NoQuine.tb_or _ _).1 hc).2
    rw [hzt] at this; cases this

/-- `only_self` for the start `w x₁ ⋯ x_j` with opaque arguments. -/
theorem only_self_on {w : Term} (hw : PureS w) {xs : List Term} (hx : ∀ x ∈ xs, Opaque w x)
    {n : Nat} {v : Term} (h : Hd n (on w xs) v) {T : Term} (hT : Occ T v) (hp : tb T = false)
    (hwT : Occ w T) : T = w :=
  let ⟨g0, h0⟩ := start_ok w hw xs hx
  only_self g0 h0 hw h hT hp hwT

/-! ## The data of the loop are pure, and contain their base program -/

theorem pure_fm {y : Term} (hy : PureS y) : PureS (fm y) := by
  unfold fm Launch.T3; repeat (first | assumption | constructor)

theorem pure_mu {y : Term} (hy : PureS y) : PureS (mu y) := by
  have := pure_fm hy
  unfold mu SteeredLoop.J Launch.F1 RaceRound.U Launch.T3; repeat (first | assumption | constructor)

theorem pure_ba {e C : Term} (he : PureS e) (hC : PureS C) : PureS (ba e C) := by
  unfold ba SteeredLoop.J RaceRound.U; repeat (first | assumption | constructor)

theorem pure_mus {b : Term} (hb : PureS b) : ∀ k, PureS (mus b k)
  | 0 => hb
  | k + 1 => pure_mu (pure_mus hb k)

theorem pure_cb {Y : Term} (hY : PureS Y) : PureS (ReloadBase.cb Y) := by
  unfold ReloadBase.cb Launch.T3; repeat (first | assumption | constructor)

theorem occ_ba (e C : Term) : Occ C (ba e C) := .right _ (.right _ (.right _ .refl))

theorem occ_mu (y : Term) : Occ y (mu y) :=
  .right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ .refl)))))))

theorem occ_mus (b : Term) : ∀ k, Occ b (mus b k)
  | 0 => .refl
  | k + 1 => (occ_mus b k).trans (occ_mu _)

theorem occ_cb (Y : Term) : Occ Y (ReloadBase.cb Y) := .right _ (.right _ (.right _ (.right _ .refl)))

/-- A pure node containing the store `mus (ba e C) k` contains `C` properly. -/
theorem store_big (e C : Term) (k : Nat) : sz C < sz (mus (ba e C) k) := by
  have h1 := (occ_mus (ba e C) k).sz_le
  have : sz C < sz (ba e C) := by
    simp only [ba, SteeredLoop.J, RaceRound.U, sz]; omega
  omega

/-! ## S46 Question 7: no self-rebuilder -/

/-- **No self-rebuilder (S46 Question 7, answered NO).**  For pure `Ψ` and `e`, opaque arguments `xs` (for
example inert atoms, `inert_ok`) and every `k`, no term of the head run of `Ψ x₁ ⋯ x_j` contains the store
`mus (ba e (cb Ψ)) k` as a subterm. -/
theorem no_self_rebuilder {Ψ e : Term} (hΨ : PureS Ψ) (he : PureS e) {xs : List Term}
    (hx : ∀ x ∈ xs, Opaque Ψ x) (k : Nat) {n : Nat} {v : Term} (h : Hd n (on Ψ xs) v) :
    ¬ Occ (mus (ba e (ReloadBase.cb Ψ)) k) v := by
  intro hT
  have hp : tb (mus (ba e (ReloadBase.cb Ψ)) k) = false :=
    NoQuine.tb_of_pure (pure_mus (pure_ba he (pure_cb hΨ)) k)
  have hwT : Occ Ψ (mus (ba e (ReloadBase.cb Ψ)) k) :=
    ((occ_cb Ψ).trans (occ_ba e _)).trans (occ_mus _ k)
  have heq := only_self_on hΨ hx h hT hp hwT
  have h1 := store_big e (ReloadBase.cb Ψ) k
  have h2 := (occ_cb Ψ).sz_le
  rw [heq] at h1; omega

/-- The form of S46 Question 7: the run never reaches the store with items after it. -/
theorem no_self_rebuilder_on {Ψ e : Term} (hΨ : PureS Ψ) (he : PureS e) {xs : List Term}
    (hx : ∀ x ∈ xs, x = K ∨ x = I) (k : Nat) (r : List Term) {n : Nat} :
    ¬ Hd n (on Ψ xs) (on (mus (ba e (ReloadBase.cb Ψ)) k) r) := fun h =>
  no_self_rebuilder hΨ he (fun x hm => inert_ok Ψ x (hx x hm)) k h (Adjacency.occ_self_on _ r)

/-! ## The fixed-point base program of `ReloadFix` -/

/-- **No fixed-point base program on atom arguments (case `Cz' = Cz`).**  For pure `Cz` containing `S ⬝ S`, pure `e`, inert
atoms `u`, `R` and every `m`, no term of the head run of `Cz ⬝ nn u ⬝ R` contains `mus (ba e Cz) m`. -/
theorem no_fix {Cz e u R : Term} (hC : PureS Cz) (hSS : Occ (S ⬝ S) Cz) (he : PureS e)
    (hu : u = K ∨ u = I) (hR : R = K ∨ R = I) (m : Nat) {n : Nat} {v : Term}
    (h : Hd n (Cz ⬝ nn u ⬝ R) v) : ¬ Occ (mus (ba e Cz) m) v := by
  have hnn : Opaque Cz (nn u) := by
    have hut : tb u = true := by rcases hu with rfl | rfl <;> rfl
    refine ⟨?_, ⟨⟨trivial, trivial, id⟩, by rcases hu with rfl | rfl <;> trivial,
      fun _ => hut⟩, ?_⟩
    · show (tb (S ⬝ S) || tb u) = true; rw [hut]; simp
    · intro T hT hc
      rcases WriteCompare.Occ.app_inv hT with rfl | h1 | h1
      · exfalso; have : tb (S ⬝ S ⬝ u) = true := by show (tb (S ⬝ S) || tb u) = true; rw [hut]; simp
        rw [this] at hc; cases hc
      · rcases WriteCompare.Occ.app_inv h1 with rfl | h2 | h2
        · exact hSS
        · cases h2; exact NoQuine.occ_S hC
        · cases h2; exact NoQuine.occ_S hC
      · rcases hu with rfl | rfl <;> (cases h1; cases hc)
  have hx : ∀ x ∈ [nn u, R], Opaque Cz x := by
    intro x hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hnn
    · exact inert_ok Cz x hR
  intro hT
  have hp : tb (mus (ba e Cz) m) = false := NoQuine.tb_of_pure (pure_mus (pure_ba he hC) m)
  have hwT : Occ Cz (mus (ba e Cz) m) := (occ_ba e Cz).trans (occ_mus _ m)
  have heq := only_self_on (xs := [nn u, R]) hC hx h hT hp hwT
  have h1 := store_big e Cz m
  rw [heq] at h1; omega

/-! ## Gone after one step: no round returns to its program on generic data -/

/-- An item of a spine is smaller than the spine. -/
theorem sz_mem_on (Q : Term) {L : List Term} {z : Term} (hz : z ∈ L) : sz z < sz (on Q L) := by
  obtain ⟨f, hf⟩ := Adjacency.aocc_mem Q hz
  have h1 := hf.sz_le; have h2 := TransferLoop.sz_pos f; simp only [sz] at h1; omega

/-- Splitting an `S`-headed spine `on S L` written as `on w xs`. -/
theorem on_split : ∀ (xs : List Term) (w : Term) (L : List Term), on w xs = on S L →
    ∃ L₁, L = L₁ ++ xs ∧ w = on S L₁
  | [], w, L, h => ⟨L, (List.append_nil L).symm, h⟩
  | x :: xs, w, L, h => by
    obtain ⟨L₁, hL, hw⟩ := on_split xs (w ⬝ x) L h
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨L₀, y, rfl⟩
    · cases hw
    · rw [List.concat_eq_append] at hw hL
      have e : on S (L₀ ++ [y]) = on S L₀ ⬝ y := by simp [List.foldl_append]
      rw [e] at hw
      injection hw with h1 h2
      subst h2
      exact ⟨L₀, by rw [hL]; simp, h1⟩

theorem not_occ_inert {w x : Term} (hw : PureS w) (hx : x = K ∨ x = I) : ¬ Occ w x := by
  rcases hx with rfl | rfl <;> intro h <;> cases h <;> cases hw

/-- The first step from `w x₁ ⋯ x_j` (inert atoms) leaves no occurrence of `w`. -/
theorem gone_one {w : Term} (hw : PureS w) {xs : List Term} (hx : ∀ x ∈ xs, x = K ∨ x = I)
    {t1 : Term} (hs : ParityReader.hdS (on w xs) = true) (h : step? (on w xs) = some t1) :
    ¬ Occ w t1 := by
  intro hO
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  obtain ⟨L₁, hL, hwL⟩ := on_split xs w _ ht
  have small : ∀ z ∈ a :: b :: c :: r, ¬ Occ w z := by
    intro z hz hwz
    rw [hL] at hz
    rcases List.mem_append.1 hz with hz | hz
    · have h1 := sz_mem_on S hz; have h2 := hwz.sz_le; rw [← hwL] at h1; omega
    · exact not_occ_inert hw (hx z hz) hwz
  have hs' : Hd 0 (on w xs) (on S (a :: b :: c :: r)) := by rw [ht]; exact .refl _
  obtain ⟨g0, h0⟩ := start_ok w hw xs (fun x hm => inert_ok w x (hx x hm))
  have birth : ∀ N, (N = b ⬝ c ∨ N = a ⬝ c ∨ ∃ r₁ r₂, r = r₁ ++ r₂ ∧ N = on (a ⬝ c ⬝ (b ⬝ c)) r₁) →
      N = w → False := by
    intro N hN e
    subst e
    exact NoQuine.no_pure_birth g0 h0 hw hs' _ hN (NoQuine.tb_of_pure hw) .refl
  have hu2 : t1 = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  rw [hu2] at hO
  have mA : a ∈ a :: b :: c :: r := by simp
  have mB : b ∈ a :: b :: c :: r := by simp
  have mC : c ∈ a :: b :: c :: r := by simp
  rcases Adjacency.occ_on _ r hO with h1 | ⟨z, hz, h1⟩ | ⟨l₁, z, l₂, e, hp⟩
  · rcases WriteCompare.Occ.app_inv h1 with e | h2 | h2
    · exact birth _ (.inr (.inr ⟨[], r, rfl, rfl⟩)) e.symm
    · rcases WriteCompare.Occ.app_inv h2 with e | h3 | h3
      · exact birth _ (.inr (.inl rfl)) e.symm
      · exact small a mA h3
      · exact small c mC h3
    · rcases WriteCompare.Occ.app_inv h2 with e | h3 | h3
      · exact birth _ (.inl rfl) e.symm
      · exact small b mB h3
      · exact small c mC h3
  · exact small z (by simp [hz]) h1
  · refine birth _ (.inr (.inr ⟨l₁ ++ [z], l₂, by rw [e]; simp, rfl⟩)) ?_
    rw [hp]; simp [List.foldl_append]

/-- Once absent (after a step of the run), `w` stays absent. -/
theorem keep {w : Term} (hw : PureS w) {xs : List Term} (hx : ∀ x ∈ xs, x = K ∨ x = I) :
    ∀ {m n : Nat} {t v : Term}, Hd n (on w xs) t → Hd m t v → ¬ Occ w t → ¬ Occ w v := by
  obtain ⟨g0, h0⟩ := start_ok w hw xs (fun x hm => inert_ok w x (hx x hm))
  intro m n t v ht hm
  induction hm generalizing n with
  | refl => exact id
  | step h1 h2 _ ih =>
    intro hn
    refine ih (Hd.trans ht (.step h1 h2 (.refl _))) ?_
    intro hO
    obtain ⟨a, b, c, r, e, hc⟩ := Adjacency.occ_step h2 h1 hO
    rcases hc with hc | hc
    · exact hn hc
    · subst e
      exact NoQuine.no_pure_birth g0 h0 hw ht _ hc (NoQuine.tb_of_pure hw) .refl

/-- **Gone after one step.**  On inert atoms, a pure program occurs nowhere in its head run after the
first step. -/
theorem gone {w : Term} (hw : PureS w) {xs : List Term} (hx : ∀ x ∈ xs, x = K ∨ x = I)
    {n : Nat} {v : Term} (h : Hd (n + 1) (on w xs) v) : ¬ Occ w v := by
  cases h with
  | step h1 h2 rest => exact keep hw hx (.step h1 h2 (.refl _)) rest (gone_one hw hx h2 h1)

/-- **No round returns to its program.**  `w x₁ ⋯ x_j ↠⁺ w y₁ ⋯ y_q` is impossible for pure `w` and
inert atoms `x_i`, whatever the `y`.  With `w = Φ ⬝ D` (both pure): the node `Φ ⬝ D` never forms again on inert
data. -/
theorem no_return {w : Term} (hw : PureS w) {xs : List Term} (hx : ∀ x ∈ xs, x = K ∨ x = I)
    {n : Nat} (ys : List Term) : ¬ Hd (n + 1) (on w xs) (on w ys) := fun h =>
  gone hw hx h (Adjacency.occ_self_on w ys)
end NoSelfRebuild
