import Ski.OrbitImage
open Term

/-!
# OrbitJordan: the degree theorem for uncoupled `KCert` (copy matrices, eventual periodicity, quadratic time)

HEADER TO BE WRITTEN AFTER THE PROOFS.
-/

namespace OrbitJordan
open MultiCounter.KCert (sumTo sumTo_add sumTo_congr sumTo_zero)

/-! ## Copy-plus-constant maps -/

/-- Read through an optional source slot: `none` reads `0`. -/
def rd (o : Option Nat) (n : Nat → Nat) : Nat := match o with | none => 0 | some s => n s

@[simp] theorem rd_none (n : Nat → Nat) : rd none n = 0 := rfl
@[simp] theorem rd_some (s : Nat) (n : Nat → Nat) : rd (some s) n = n s := rfl

theorem rd_add (o : Option Nat) (n d : Nat → Nat) : rd o (fun j => n j + d j) = rd o n + rd o d := by
  cases o <;> rfl

theorem rd_congr {o : Option Nat} {n n' : Nat → Nat} (h : ∀ s, o = some s → n s = n' s) : rd o n = rd o n' := by
  cases o with
  | none => rfl
  | some s => exact h s rfl

/-- A COPY MAP on counter vectors: slot `j` receives one slot `src j` (or `0` when `none`) plus a constant
`cst j`.  Its matrix has at most one `1` per row. -/
structure Cp where
  src : Nat → Option Nat
  cst : Nat → Nat

namespace Cp

/-- The action on counter vectors. -/
def ap (A : Cp) (n : Nat → Nat) (j : Nat) : Nat := rd (A.src j) n + A.cst j

def id : Cp := ⟨fun j => some j, fun _ => 0⟩

/-- `B.comp A` is `A` first, then `B`. -/
def comp (B A : Cp) : Cp := ⟨fun j => (B.src j).bind A.src, fun j => B.cst j + rd (B.src j) A.cst⟩

theorem ext {A B : Cp} (hs : ∀ j, A.src j = B.src j) (hc : ∀ j, A.cst j = B.cst j) : A = B := by
  obtain ⟨As, Ac⟩ := A
  obtain ⟨Bs, Bc⟩ := B
  simp only [Cp.mk.injEq]
  exact ⟨funext hs, funext hc⟩

theorem ap_id (n : Nat → Nat) (j : Nat) : id.ap n j = n j := by
  simp only [ap, id, rd_some, Nat.add_zero]

/-- Reading through a map: `rd o (A.ap n) = rd (o >>= A.src) n + rd o A.cst`. -/
theorem rd_ap (o : Option Nat) (A : Cp) (n : Nat → Nat) : rd o (A.ap n) = rd (o.bind A.src) n + rd o A.cst := by
  cases o with
  | none => rfl
  | some s => rfl

theorem ap_comp (B A : Cp) (n : Nat → Nat) (j : Nat) : (B.comp A).ap n j = B.ap (A.ap n) j := by
  simp only [ap, comp, rd_ap]; omega

theorem comp_id (A : Cp) : A.comp id = A := by
  refine ext (fun j => ?_) (fun j => ?_)
  · show (A.src j).bind (fun j => some j) = A.src j
    cases A.src j <;> rfl
  · show A.cst j + rd (A.src j) (fun _ => 0) = A.cst j
    cases A.src j <;> rfl

theorem id_comp (A : Cp) : id.comp A = A := by
  refine ext (fun j => ?_) (fun j => ?_)
  · rfl
  · show 0 + A.cst j = A.cst j
    exact Nat.zero_add _

theorem comp_assoc (C B A : Cp) : (C.comp B).comp A = C.comp (B.comp A) := by
  refine ext (fun j => ?_) (fun j => ?_)
  · show ((C.src j).bind B.src).bind A.src = (C.src j).bind (fun s => (B.src s).bind A.src)
    cases C.src j <;> rfl
  · show C.cst j + rd (C.src j) B.cst + rd ((C.src j).bind B.src) A.cst =
      C.cst j + rd (C.src j) (fun s => B.cst s + rd (B.src s) A.cst)
    cases C.src j with
    | none => rfl
    | some s => show C.cst j + B.cst s + rd (B.src s) A.cst = C.cst j + (B.cst s + rd (B.src s) A.cst); omega

/-- Powers: `pow (q + 1) = A ∘ pow q`. -/
def pow (A : Cp) : Nat → Cp
  | 0 => id
  | q + 1 => A.comp (pow A q)

theorem pow_succ' (A : Cp) : ∀ q, A.pow (q + 1) = (A.pow q).comp A
  | 0 => by show A.comp id = id.comp A; rw [comp_id, id_comp]
  | q + 1 => by
    show A.comp (A.pow (q + 1)) = (A.comp (A.pow q)).comp A
    rw [pow_succ' A q, comp_assoc]

theorem ap_pow_succ (A : Cp) (q : Nat) (n : Nat → Nat) (j : Nat) :
    (A.pow (q + 1)).ap n j = A.ap ((A.pow q).ap n) j := ap_comp ..

/-- The iterated source: `iter f q j` is the slot that `j` reads after `q` steps (`none` once it reads `0`). -/
def iter (f : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, j => some j
  | q + 1, j => (iter f q j).bind f

theorem pow_src (A : Cp) : ∀ q j, (A.pow q).src j = iter A.src q j
  | 0, _ => rfl
  | q + 1, j => by
    rw [pow_succ']
    show ((A.pow q).src j).bind A.src = (iter A.src q j).bind A.src
    rw [pow_src A q j]

theorem pow_cst (A : Cp) : ∀ q j, (A.pow q).cst j = sumTo q (fun t => rd (iter A.src t j) A.cst)
  | 0, _ => rfl
  | q + 1, j => by
    rw [pow_succ']
    show (A.pow q).cst j + rd ((A.pow q).src j) A.cst = sumTo q _ + rd (iter A.src q j) A.cst
    rw [pow_cst A q j, pow_src]

/-- **Closed form of the iterate**: slot `j` after `q` steps reads `n` at `iter q j` and has accumulated the
constants along its source chain. -/
theorem ap_pow (A : Cp) (q : Nat) (n : Nat → Nat) (j : Nat) :
    (A.pow q).ap n j = rd (iter A.src q j) n + sumTo q (fun t => rd (iter A.src t j) A.cst) := by
  simp only [ap, pow_src, pow_cst]

/-! ### Bounded maps: sources of the first `k` slots stay below `k` -/

/-- Sources of slots below `k` lie below `k`. -/
def Bdd (k : Nat) (A : Cp) : Prop := ∀ j, j < k → ∀ s, A.src j = some s → s < k

theorem bdd_id (k : Nat) : Bdd k id := fun j hj s hs => by
  simp only [id, Option.some.injEq] at hs; omega

theorem bdd_comp {k : Nat} {B A : Cp} (hB : Bdd k B) (hA : Bdd k A) : Bdd k (B.comp A) := by
  intro j hj s hs
  have hs : (B.src j).bind A.src = some s := hs
  cases hb : B.src j with
  | none => rw [hb] at hs; cases hs
  | some s' =>
    rw [hb] at hs
    exact hA s' (hB j hj s' hb) s hs

theorem bdd_pow {k : Nat} {A : Cp} (hA : Bdd k A) : ∀ q, Bdd k (A.pow q)
  | 0 => bdd_id k
  | q + 1 => bdd_comp hA (bdd_pow hA q)

theorem iter_bdd {k : Nat} {A : Cp} (hA : Bdd k A) {j : Nat} (hj : j < k) :
    ∀ q s, iter A.src q j = some s → s < k := by
  intro q s h
  rw [← pow_src] at h
  exact bdd_pow hA q j hj s h

/-- A bounded map only reads slots below `k`. -/
theorem ap_congr {k : Nat} {A : Cp} (hA : Bdd k A) {n n' : Nat → Nat} (h : ∀ s, s < k → n s = n' s)
    {j : Nat} (hj : j < k) : A.ap n j = A.ap n' j := by
  simp only [ap]
  rw [rd_congr (fun s hs => h s (hA j hj s hs))]

end Cp

/-! ## Eventual periodicity of a sequence in a finite set -/

/-- `h` has period `ℓ` from `t0` on. -/
def Per {α : Type} (t0 ℓ : Nat) (h : Nat → α) : Prop := ∀ t, t0 ≤ t → h (t + ℓ) = h t

theorem per_mono {α : Type} {t0 ℓ : Nat} {h : Nat → α} (hp : Per t0 ℓ h) {t1 : Nat} (ht : t0 ≤ t1) :
    Per t1 ℓ h := fun t ht' => hp t (Nat.le_trans ht ht')

theorem per_mul {α : Type} {t0 ℓ : Nat} {h : Nat → α} (hp : Per t0 ℓ h) : ∀ m, Per t0 (ℓ * m) h
  | 0 => fun t _ => by rw [Nat.mul_zero, Nat.add_zero]
  | m + 1 => fun t ht => by
    rw [Nat.mul_succ, ← Nat.add_assoc, hp _ (Nat.le_trans ht (Nat.le_add_right _ _)), per_mul hp m t ht]

theorem per_map {α β : Type} {t0 ℓ : Nat} {h : Nat → α} (hp : Per t0 ℓ h) (g : α → β) :
    Per t0 ℓ (fun t => g (h t)) := fun t ht => by simp only [hp t ht]

/-- Skip the index `t0`. -/
def skip (t0 t : Nat) : Nat := if t < t0 then t else t + 1

/-- Replace the value `k + 1` by `0`. -/
def cap (k : Nat) (f : Nat → Nat) (t : Nat) : Nat := if f t = k + 1 then 0 else f t

theorem cap_le {k : Nat} {f : Nat → Nat} (h : ∀ t, f t ≤ k + 1) (t : Nat) : cap k f t ≤ k := by
  unfold cap; split
  · exact Nat.zero_le _
  · have := h t; omega

theorem cap_eq {k : Nat} {f : Nat → Nat} {t : Nat} (h : f t ≠ k + 1) : cap k f t = f t := by
  unfold cap; rw [if_neg h]

/-- **Pigeonhole**: a sequence with values `≤ k` repeats within its first `k + 2` terms. -/
theorem pigeon : ∀ (k : Nat) (f : Nat → Nat), (∀ t, f t ≤ k) → ∃ i i', i < i' ∧ i' ≤ k + 1 ∧ f i = f i'
  | 0, f, h => ⟨0, 1, Nat.zero_lt_one, Nat.le_refl _, by have := h 0; have := h 1; omega⟩
  | k + 1, f, h => by
    by_cases hx : ∃ t, t ≤ k + 2 ∧ f t = k + 1
    · obtain ⟨t0, ht0, hf0⟩ := hx
      by_cases hy : ∃ t, t ≤ k + 2 ∧ t ≠ t0 ∧ f t = k + 1
      · obtain ⟨t1, ht1, hne, hf1⟩ := hy
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨t1, t0, hlt, ht0, hf1.trans hf0.symm⟩
        · exact ⟨t0, t1, hgt, ht1, hf0.trans hf1.symm⟩
      · have hsk : ∀ t, t ≤ k + 1 → skip t0 t ≤ k + 2 ∧ skip t0 t ≠ t0 := by
          intro t ht; unfold skip; split <;> omega
        have hne : ∀ t, t ≤ k + 1 → f (skip t0 t) ≠ k + 1 := by
          intro t ht hc; exact hy ⟨skip t0 t, (hsk t ht).1, (hsk t ht).2, hc⟩
        obtain ⟨i, i', hii, hi', he⟩ := pigeon k (cap k (fun t => f (skip t0 t))) (cap_le (fun t => h _))
        rw [cap_eq (f := fun t => f (skip t0 t)) (t := i) (hne i (by omega)), cap_eq (f := fun t => f (skip t0 t)) (t := i') (hne i' hi')] at he
        refine ⟨skip t0 i, skip t0 i', ?_, (hsk i' hi').1, he⟩
        unfold skip; split <;> split <;> omega
    · obtain ⟨i, i', hii, hi', he⟩ := pigeon k (cap k f) (cap_le h)
      have h1 : f i ≠ k + 1 := fun hc => hx ⟨i, by omega, hc⟩
      have h2 : f i' ≠ k + 1 := fun hc => hx ⟨i', by omega, hc⟩
      rw [cap_eq h1, cap_eq h2] at he
      exact ⟨i, i', hii, by omega, he⟩

/-- Encode an optional slot below `k` as a number `≤ k` (`none ↦ k`). -/
def enc (k : Nat) : Option Nat → Nat
  | none => k
  | some s => s

theorem enc_inj {k : Nat} {o o' : Option Nat} (ho : ∀ s, o = some s → s < k) (ho' : ∀ s, o' = some s → s < k)
    (h : enc k o = enc k o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some s' => have := ho' s' rfl; simp only [enc] at h; omega
  | some s =>
    cases o' with
    | none => have := ho s rfl; simp only [enc] at h; omega
    | some s' => simp only [enc] at h; rw [h]

/-- A repetition of the iterated source gives a period from the first index of the repetition on. -/
theorem iter_per_of_eq (f : Nat → Option Nat) (j i ℓ : Nat) (h : Cp.iter f (i + ℓ) j = Cp.iter f i j) :
    Per i ℓ (fun t => Cp.iter f t j) := by
  intro t ht
  obtain ⟨d, rfl⟩ : ∃ d, t = i + d := ⟨t - i, by omega⟩
  induction d with
  | zero => rw [Nat.add_zero]; exact h
  | succ d ih =>
    have ih' : Cp.iter f (i + d + ℓ) j = Cp.iter f (i + d) j := ih (by omega)
    show Cp.iter f (i + (d + 1) + ℓ) j = Cp.iter f (i + (d + 1)) j
    rw [show i + (d + 1) + ℓ = (i + d + ℓ) + 1 by omega, show i + (d + 1) = (i + d) + 1 by omega]
    show (Cp.iter f (i + d + ℓ) j).bind f = (Cp.iter f (i + d) j).bind f
    rw [ih']

/-- **Every source chain is eventually periodic**, with preperiod `≤ k + 1` and a positive period. -/
theorem iter_per {k : Nat} {A : Cp} (hA : Cp.Bdd k A) {j : Nat} (hj : j < k) :
    ∃ t0 ℓ, t0 ≤ k + 1 ∧ 0 < ℓ ∧ Per t0 ℓ (fun t => Cp.iter A.src t j) := by
  have hb : ∀ t, enc k (Cp.iter A.src t j) ≤ k := by
    intro t
    cases ho : Cp.iter A.src t j with
    | none => exact Nat.le_refl _
    | some s => exact Nat.le_of_lt (Cp.iter_bdd hA hj t s ho)
  obtain ⟨i, i', hii, hi', he⟩ := pigeon k _ hb
  have e : Cp.iter A.src i' j = Cp.iter A.src i j :=
    enc_inj (Cp.iter_bdd hA hj i') (Cp.iter_bdd hA hj i) he.symm
  refine ⟨i, i' - i, by omega, by omega, iter_per_of_eq A.src j i (i' - i) ?_⟩
  rw [show i + (i' - i) = i' by omega]; exact e

/-- **A common period** for all slots below `k`, from `k + 1` on. -/
theorem iter_per_all {k : Nat} {A : Cp} (hA : Cp.Bdd k A) :
    ∃ ℓ, 0 < ℓ ∧ ∀ j, j < k → Per (k + 1) ℓ (fun t => Cp.iter A.src t j) := by
  suffices H : ∀ m, m ≤ k → ∃ ℓ, 0 < ℓ ∧ ∀ j, j < m → Per (k + 1) ℓ (fun t => Cp.iter A.src t j) from
    H k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; exact ⟨1, Nat.zero_lt_one, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    intro hm
    obtain ⟨ℓ, hℓ, hall⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨t0, ℓm, ht0, hℓm, hpm⟩ := iter_per hA (j := m) hm
    refine ⟨ℓ * ℓm, Nat.mul_pos hℓ hℓm, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact per_mul (hall j hlt) ℓm
    · subst heq
      rw [Nat.mul_comm]
      exact per_mul (per_mono hpm ht0) ℓ

/-! ## Sums over windows of a periodic sequence -/

theorem sumTo_add_window (g : Nat → Nat) (q : Nat) : ∀ ℓ, sumTo (q + ℓ) g = sumTo q g + sumTo ℓ (fun u => g (q + u))
  | 0 => rfl
  | ℓ + 1 => by
    show sumTo (q + ℓ) g + g (q + ℓ) = sumTo q g + (sumTo ℓ (fun u => g (q + u)) + g (q + ℓ))
    rw [sumTo_add_window g q ℓ]; omega

theorem sumTo_const (D : Nat) : ∀ m, sumTo m (fun _ => D) = m * D
  | 0 => by rw [Nat.zero_mul]; rfl
  | m + 1 => by show sumTo m (fun _ => D) + D = (m + 1) * D; rw [sumTo_const D m, Nat.succ_mul]

theorem sumTo_succ_shift (F : Nat → Nat) : ∀ m, sumTo (m + 1) F = F 0 + sumTo m (fun u => F (u + 1))
  | 0 => by show 0 + F 0 = F 0 + 0; omega
  | m + 1 => by
    show sumTo (m + 1) F + F (m + 1) = F 0 + (sumTo m (fun u => F (u + 1)) + F (m + 1))
    rw [sumTo_succ_shift F m]; omega

theorem le_sumTo {f : Nat → Nat} : ∀ m i, i < m → f i ≤ sumTo m f
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    show f i ≤ sumTo m f + f m
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
    · exact Nat.le_trans (le_sumTo m i hlt) (Nat.le_add_right _ _)
    · subst heq; exact Nat.le_add_left _ _

/-- Shifting a window of length `ℓ` by one inside the periodic range keeps its sum. -/
theorem window_shift {t0 ℓ : Nat} {g : Nat → Nat} (hp : Per t0 ℓ g) (q : Nat) (hq : t0 ≤ q) :
    sumTo ℓ (fun u => g (q + 1 + u)) = sumTo ℓ (fun u => g (q + u)) := by
  have h1 := sumTo_succ_shift (fun u => g (q + u)) ℓ
  have h2 : sumTo (ℓ + 1) (fun u => g (q + u)) = sumTo ℓ (fun u => g (q + u)) + g (q + ℓ) := rfl
  have h3 : g (q + ℓ) = g q := hp q hq
  have h4 : sumTo ℓ (fun u => g (q + (u + 1))) = sumTo ℓ (fun u => g (q + 1 + u)) :=
    sumTo_congr ℓ (fun u _ => by rw [Nat.add_right_comm q 1 u, Nat.add_assoc])
  simp only [Nat.add_zero] at h1
  omega

/-- **Window sums of a periodic sequence are constant**: every window of length `ℓ` starting at `q ≥ t0` has
the sum of the window at `t0`. -/
theorem window_per {t0 ℓ : Nat} {g : Nat → Nat} (hp : Per t0 ℓ g) (q : Nat) (hq : t0 ≤ q) :
    sumTo ℓ (fun u => g (q + u)) = sumTo ℓ (fun u => g (t0 + u)) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = t0 + d := ⟨q - t0, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih (Nat.le_add_right _ _), ← window_shift hp (t0 + d) (Nat.le_add_right _ _)]; rfl

/-! ## Eventually affine sequences and their partial sums -/

/-- The partial sums of a sequence that is eventually affine with period `ℓ` and increment `D` have constant
second difference `ℓ D` over the period. -/
theorem second_diff_of_per_affine {t0 ℓ D : Nat} {g : Nat → Nat} (hg : ∀ q, t0 ≤ q → g (q + ℓ) = g q + D)
    (S0 : Nat) (q : Nat) (hq : t0 ≤ q) :
    S0 + sumTo (q + 2 * ℓ) g + (S0 + sumTo q g) = 2 * (S0 + sumTo (q + ℓ) g) + ℓ * D := by
  have e1 := sumTo_add_window g q ℓ
  have e2 : sumTo (q + 2 * ℓ) g = sumTo (q + ℓ) g + sumTo ℓ (fun u => g (q + ℓ + u)) := by
    rw [show q + 2 * ℓ = q + ℓ + ℓ by omega]; exact sumTo_add_window g (q + ℓ) ℓ
  have e3 : sumTo ℓ (fun u => g (q + ℓ + u)) = sumTo ℓ (fun u => g (q + u)) + ℓ * D := by
    rw [← sumTo_const D ℓ, ← sumTo_add]
    exact sumTo_congr ℓ (fun u _ => by
      rw [show q + ℓ + u = q + u + ℓ by omega]; exact hg (q + u) (Nat.le_trans hq (Nat.le_add_right _ _)))
  omega

/-- A sequence that is eventually affine with period `ℓ` is affine on every residue class: `m` periods add `m D`. -/
theorem per_affine_pow {t0 ℓ D : Nat} {g : Nat → Nat} (hg : ∀ q, t0 ≤ q → g (q + ℓ) = g q + D) (q : Nat)
    (hq : t0 ≤ q) : ∀ m, g (q + m * ℓ) = g q + m * D
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | m + 1 => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hg _ (Nat.le_trans hq (Nat.le_add_right _ _)), per_affine_pow hg q hq m,
      Nat.succ_mul, Nat.add_assoc]

/-- The drift of slot `j` over one period `ℓ` of its source chain, read from `t0` on. -/
def Cp.dr (A : Cp) (t0 ℓ j : Nat) : Nat := sumTo ℓ (fun u => rd (Cp.iter A.src (t0 + u) j) A.cst)

/-- **Eventual periodicity of the powers of a copy map**: if the source chain of `j` has period `ℓ` from `t0`
on, the source part of `A ^ q` at `j` repeats with period `ℓ` from `t0` on, and the constant part grows by the
fixed drift `dr A t0 ℓ j` per period. -/
theorem pow_per {A : Cp} {t0 ℓ j : Nat} (hp : Per t0 ℓ (fun t => Cp.iter A.src t j)) (q : Nat) (hq : t0 ≤ q) :
    (A.pow (q + ℓ)).src j = (A.pow q).src j ∧ (A.pow (q + ℓ)).cst j = (A.pow q).cst j + A.dr t0 ℓ j := by
  refine ⟨?_, ?_⟩
  · rw [Cp.pow_src, Cp.pow_src]; exact hp q hq
  · rw [Cp.pow_cst, Cp.pow_cst, sumTo_add_window]
    congr 1
    exact window_per (per_map hp (fun o => rd o A.cst)) q hq

/-- The same for the action: `(A ^ (q + ℓ)).ap n j = (A ^ q).ap n j + dr`. -/
theorem ap_pow_per {A : Cp} {t0 ℓ j : Nat} (hp : Per t0 ℓ (fun t => Cp.iter A.src t j)) (n : Nat → Nat) (q : Nat)
    (hq : t0 ≤ q) : (A.pow (q + ℓ)).ap n j = (A.pow q).ap n j + A.dr t0 ℓ j := by
  obtain ⟨h1, h2⟩ := pow_per hp q hq
  simp only [Cp.ap, h1, h2]; omega

/-- Existence form: every bounded copy map has a common period `ℓ ≥ 1` from `k + 1` on. -/
theorem ap_pow_per_exists {k : Nat} {A : Cp} (hA : Cp.Bdd k A) :
    ∃ ℓ, 0 < ℓ ∧ ∀ j, j < k → ∀ (n : Nat → Nat) q, k + 1 ≤ q →
      (A.pow (q + ℓ)).ap n j = (A.pow q).ap n j + A.dr (k + 1) ℓ j := by
  obtain ⟨ℓ, hℓ, hall⟩ := iter_per_all hA
  exact ⟨ℓ, hℓ, fun j hj n q hq => ap_pow_per (hall j hj) n q hq⟩

/-- **A self-copying slot is affine**: `src j = some j` gives `(A ^ q).ap n j = n j + q · cst j`. -/
theorem ap_pow_fixed {A : Cp} {j : Nat} (hs : A.src j = some j) (n : Nat → Nat) :
    ∀ q, (A.pow q).ap n j = n j + q * A.cst j
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]; exact Cp.ap_id n j
  | q + 1 => by
    rw [Cp.ap_pow_succ, Cp.ap, hs, rd_some, ap_pow_fixed hs n q, Nat.succ_mul, Nat.add_assoc]

/-- **A reset slot is constant**: `src j = none` gives `(A ^ q).ap n j = cst j` for `q ≥ 1`. -/
theorem ap_pow_reset {A : Cp} {j : Nat} (hs : A.src j = none) (n : Nat → Nat) (q : Nat) :
    (A.pow (q + 1)).ap n j = A.cst j := by
  rw [Cp.ap_pow_succ, Cp.ap, hs, rd_none, Nat.zero_add]

/-! ## The unipotent Jordan block of size two is quadratic -/

/-- **The converse mechanism**: a two-slot update `(a, b) ↦ (a + b, b + 1)` (the unipotent Jordan block
`[[1,1],[0,1]]` with constant `(0, 1)`) is not of degree one.  Its matrix has a row with two `1`s, so it is not a
copy map; `OrbitImage.not_degree1_of_feed` is its `KCert` form. -/
theorem jordan2_not_degree1 (u : Nat → Nat × Nat) (h : ∀ q, u (q + 1) = ((u q).1 + (u q).2, (u q).2 + 1)) :
    ¬ OrbitImage.Degree1 (fun q => (u q).1) := by
  have hb : ∀ q, (u q).2 = (u 0).2 + q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [h q]; show (u q).2 + 1 = _; omega
  apply OrbitImage.not_degree1_of_incr
  intro q
  show (u q).1 + q ≤ (u (q + 1)).1
  rw [h q]; show (u q).1 + q ≤ (u q).1 + (u q).2
  have := hb q; omega

/-! ## Timed copy maps: a copy map with an affine time functional -/

/-- A time functional as data: a list of `(coefficient, source)` pairs, `Σ c · rd o n`. -/
def lin : List (Nat × Option Nat) → (Nat → Nat) → Nat
  | [], _ => 0
  | p :: ys, n => p.1 * rd p.2 n + lin ys n

theorem lin_append (y1 y2 : List (Nat × Option Nat)) (n : Nat → Nat) : lin (y1 ++ y2) n = lin y1 n + lin y2 n := by
  induction y1 with
  | nil => show lin y2 n = 0 + lin y2 n; omega
  | cons p ys ih => show p.1 * rd p.2 n + lin (ys ++ y2) n = p.1 * rd p.2 n + lin ys n + lin y2 n; rw [ih]; omega

theorem lin_add (y : List (Nat × Option Nat)) (n d : Nat → Nat) : lin y (fun j => n j + d j) = lin y n + lin y d := by
  induction y with
  | nil => rfl
  | cons p ys ih => show p.1 * rd p.2 _ + lin ys _ = p.1 * rd p.2 n + lin ys n + (p.1 * rd p.2 d + lin ys d); rw [ih, rd_add, Nat.mul_add]; omega

/-- Pull a functional back along a copy map: the sources are composed with `A.src`. -/
def pull (y : List (Nat × Option Nat)) (A : Cp) : List (Nat × Option Nat) := y.map (fun p => (p.1, p.2.bind A.src))

theorem lin_pull (y : List (Nat × Option Nat)) (A : Cp) (n : Nat → Nat) : lin y (A.ap n) = lin (pull y A) n + lin y A.cst := by
  induction y with
  | nil => rfl
  | cons p ys ih =>
    show p.1 * rd p.2 (A.ap n) + lin ys (A.ap n) = p.1 * rd (p.2.bind A.src) n + lin (pull ys A) n + (p.1 * rd p.2 A.cst + lin ys A.cst)
    rw [ih, Cp.rd_ap, Nat.mul_add]; omega

/-- All sources of a functional lie below `k`. -/
def YB (k : Nat) : List (Nat × Option Nat) → Prop
  | [] => True
  | p :: ys => (∀ s, p.2 = some s → s < k) ∧ YB k ys

theorem yb_append {k : Nat} {y1 y2 : List (Nat × Option Nat)} (h1 : YB k y1) (h2 : YB k y2) : YB k (y1 ++ y2) := by
  induction y1 with
  | nil => exact h2
  | cons p ys ih => exact ⟨h1.1, ih h1.2⟩

theorem yb_pull {k : Nat} {y : List (Nat × Option Nat)} (hy : YB k y) {A : Cp} (hA : Cp.Bdd k A) : YB k (pull y A) := by
  induction y with
  | nil => trivial
  | cons p ys ih =>
    refine ⟨fun s hs => ?_, ih hy.2⟩
    have hs : p.2.bind A.src = some s := hs
    cases hp : p.2 with
    | none => rw [hp] at hs; cases hs
    | some s' => rw [hp] at hs; exact hA s' (hy.1 s' hp) s hs

theorem lin_congr {k : Nat} {y : List (Nat × Option Nat)} (hy : YB k y) {n n' : Nat → Nat} (h : ∀ s, s < k → n s = n' s) :
    lin y n = lin y n' := by
  induction y with
  | nil => rfl
  | cons p ys ih =>
    show p.1 * rd p.2 n + lin ys n = p.1 * rd p.2 n' + lin ys n'
    rw [ih hy.2, rd_congr (fun s hs => h s (hy.1 s hs))]

/-- A TIMED copy map: the update `A` of a segment of phases, and its head-step count `z + Σ y·n` as an affine
functional of the counter vector at the segment's start. -/
structure TAff where
  A : Cp
  y : List (Nat × Option Nat)
  z : Nat

namespace TAff

/-- The head steps of the segment from counter vector `n`. -/
def len (T : TAff) (n : Nat → Nat) : Nat := T.z + lin T.y n

def one : TAff := ⟨Cp.id, [], 0⟩

/-- `T1` first, then `T2`: the update composes, the time of `T2` is pulled back along `T1`'s update, and the
constants pick up the area-type term `lin T2.y T1.A.cst`. -/
def mul (T1 T2 : TAff) : TAff := ⟨T2.A.comp T1.A, T1.y ++ pull T2.y T1.A, T1.z + T2.z + lin T2.y T1.A.cst⟩

/-- **The product is sequential composition**: `T1` from `n`, then `T2` from `T1.A.ap n`. -/
theorem len_mul (T1 T2 : TAff) (n : Nat → Nat) : (mul T1 T2).len n = T1.len n + T2.len (T1.A.ap n) := by
  simp only [len, mul, lin_append, lin_pull]; omega

theorem len_one (n : Nat → Nat) : one.len n = 0 := rfl

/-- `T` then `T` …: `pow (q + 1) = pow q · T`. -/
def pow (T : TAff) : Nat → TAff
  | 0 => one
  | q + 1 => mul (pow T q) T

theorem pow_A (T : TAff) : ∀ q, (T.pow q).A = T.A.pow q
  | 0 => rfl
  | q + 1 => by show T.A.comp (T.pow q).A = T.A.comp (T.A.pow q); rw [pow_A T q]

def Bdd (k : Nat) (T : TAff) : Prop := Cp.Bdd k T.A ∧ YB k T.y

theorem bdd_one (k : Nat) : Bdd k one := ⟨Cp.bdd_id k, trivial⟩

theorem bdd_mul {k : Nat} {T1 T2 : TAff} (h1 : Bdd k T1) (h2 : Bdd k T2) : Bdd k (mul T1 T2) :=
  ⟨Cp.bdd_comp h2.1 h1.1, yb_append h1.2 (yb_pull h2.2 h1.1)⟩

theorem bdd_pow {k : Nat} {T : TAff} (h : Bdd k T) : ∀ q, Bdd k (T.pow q)
  | 0 => bdd_one k
  | q + 1 => bdd_mul (bdd_pow h q) h

theorem len_congr {k : Nat} {T : TAff} (hT : Bdd k T) {n n' : Nat → Nat} (h : ∀ s, s < k → n s = n' s) :
    T.len n = T.len n' := by
  simp only [len]; rw [lin_congr hT.2 h]

/-- The time functional is additive in the counter vector. -/
theorem len_add (T : TAff) (n d : Nat → Nat) : T.len (fun j => n j + d j) = T.len n + lin T.y d := by
  simp only [len, lin_add]; omega

end TAff
end OrbitJordan

/-! ## `KCert`: the degree theorem under no coupling -/

namespace MultiCounter.KCert
open OrbitJordan
variable (c : KCert)

/-! ### Hypotheses -/

/-- No phase's update of any slot is coupled (the structural test of `OrbitImage` fails everywhere). -/
def Uncoupled : Prop := ∀ i j, j < c.k → ¬ c.CoupledAt i j

/-- No phase is GENUINELY coupled (`OrbitImage.Genuine.GenuineCoupledAt` fails everywhere). -/
def NoGenuine : Prop := ∀ i j, j < c.k → ¬ OrbitImage.Genuine.GenuineCoupledAt c i j

/-- Every slot is mentioned by every template and has a non-degenerate context. -/
def Visible : Prop := ∀ i j, j < c.k → OrbitImage.VarLaw.occ j (c.ph i).top = true ∧ OrbitImage.NonDeg (c.cx j)

theorem uncoupled_iff (h : ∀ i, c.PhaseOk i) : c.Uncoupled ↔ ¬ c.Coupled := by
  constructor
  · intro hu ⟨i, j, hj, hn⟩; exact hu i j hj ((c.not_copyConst_iff h i j hj).1 hn)
  · intro hn i j hj hc; exact hn ⟨i, j, hj, (c.not_copyConst_iff h i j hj).2 hc⟩

theorem noGenuine_of_uncoupled (hu : c.Uncoupled) : c.NoGenuine := fun i j hj hg => hu i j hj hg.1

/-- **`NoGenuine` plus visibility is `Uncoupled`**: when every slot is mentioned with a non-degenerate context,
genuine coupling is coupling. -/
theorem uncoupled_of_noGenuine (h : ∀ i, c.PhaseOk i) (hg : c.NoGenuine) (hv : c.Visible) : c.Uncoupled := by
  intro i j hj hca
  have hd1 : (c.ph (i + 1)).drv < c.k := (h (i + 1)).1
  exact hg i j hj ⟨hca, (hv (i + 1) j hj).1, (hv (i + 1) j hj).2, (hv (i + 1) _ hd1).1, (hv (i + 1) _ hd1).2⟩

theorem coupledAt_mod (i j : Nat) : c.CoupledAt (i % c.len) j ↔ c.CoupledAt i j := by
  simp only [CoupledAt, wgt, ph_mod, ph_succ_mod]

/-- `Uncoupled` is decided on the phases `i < len`. -/
theorem uncoupled_of_lt (h0 : ∀ i, i < c.len → ∀ j, j < c.k → ¬ c.CoupledAt i j) (hlen : 0 < c.len) : c.Uncoupled :=
  fun i j hj hc => h0 (i % c.len) (Nat.mod_lt _ hlen) j hj ((c.coupledAt_mod i j).2 hc)

/-! ### The update is a copy map -/

/-- The slot that `j` copies in phase `i`'s update, read through `hat` (the driver reads `0`): the next driver
copies the driver (`0`); a slot with weight `0`, or when the next driver is refilled from the driver, copies
`src j`; otherwise (uncoupled: `src j = drv`, weight `1`) it copies the refill slot `src drv'`. -/
def sgOf (p q : Phase) (j : Nat) : Nat :=
  if j = q.drv then p.drv
  else if q.wrAt j - q.rdAt j = 0 ∨ p.srcAt q.drv = p.drv then p.srcAt j
  else p.srcAt q.drv

/-- The constant of the update (`kst` off the next driver). -/
def bgOf (p q : Phase) (j : Nat) : Nat :=
  if j = q.drv then 0 else p.exAt j + p.exAt q.drv * (q.wrAt j - q.rdAt j) - q.crAt j

/-- The copy map of a phase `p` followed by `q` (`none` where the source is `p`'s driver, which reads `0`). -/
def pmOf (p q : Phase) : Cp :=
  ⟨fun j => if sgOf p q j = p.drv then none else some (sgOf p q j), bgOf p q⟩

def sg (i j : Nat) : Nat := sgOf (c.ph i) (c.ph (i + 1)) j
def bg (i j : Nat) : Nat := bgOf (c.ph i) (c.ph (i + 1)) j
/-- The copy map of phase `i`'s update. -/
def pm (i : Nat) : Cp := pmOf (c.ph i) (c.ph (i + 1))

theorem bg_eq (i j : Nat) : c.bg i j = if j = (c.ph (i + 1)).drv then 0 else c.kst i j := rfl

/-- **Update, uncoupled form**: `nxt i n j = hat n (sg i j) + bg i j` whenever the structural test fails. -/
theorem update_affine (h : ∀ i, c.PhaseOk i) (i j : Nat) (hj : j < c.k) (hu : ¬ c.CoupledAt i j) (n : Nat → Nat) :
    c.nxt i n j = c.hat i n (c.sg i j) + c.bg i j := by
  by_cases hd : j = (c.ph (i + 1)).drv
  · simp only [nxt, sg, sgOf, bg, bgOf, hat, if_pos hd, if_true, Nat.add_zero]
  · rw [c.nxt_form h i n j hj hd]
    simp only [sg, sgOf, bg, bgOf, kst, wgt, if_neg hd]
    by_cases h2 : (c.ph i).srcAt (c.ph (i + 1)).drv = (c.ph i).drv
    · rw [if_pos (Or.inr h2), h2]; simp only [hat, if_true, Nat.zero_mul, Nat.add_zero]
    · by_cases h3 : (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j = 0
      · rw [if_pos (Or.inl h3), h3, Nat.mul_zero, Nat.add_zero]
      · rw [if_neg (fun h => h.elim h3 h2)]
        have h5 : (c.ph i).srcAt j = (c.ph i).drv := by
          by_cases h6 : (c.ph i).srcAt j = (c.ph i).drv
          · exact h6
          · exact absurd ⟨hd, h2, Nat.pos_of_ne_zero h3, Or.inl h6⟩ hu
        have h7 : (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j = 1 := by
          by_cases h8 : 2 ≤ (c.ph (i + 1)).wrAt j - (c.ph (i + 1)).rdAt j
          · exact absurd ⟨hd, h2, Nat.pos_of_ne_zero h3, Or.inr h8⟩ hu
          · omega
        rw [h5, h7, Nat.mul_one]; simp only [hat, if_true, Nat.zero_add]

theorem hat_eq_rd (i : Nat) (n : Nat → Nat) (s : Nat) :
    c.hat i n s = rd (if s = (c.ph i).drv then none else some s) n := by
  simp only [hat]; split <;> rfl

/-- **The update is the copy map** on the slots `j < k`. -/
theorem nxt_ap (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (i : Nat) (n : Nat → Nat) (j : Nat) (hj : j < c.k) :
    c.nxt i n j = (c.pm i).ap n j := by
  rw [c.update_affine h i j hj (hu i j hj) n, Cp.ap, hat_eq_rd]; rfl

theorem pm_bdd (h : ∀ i, c.PhaseOk i) (i : Nat) : Cp.Bdd c.k (c.pm i) := by
  intro j hj s hs
  have hdi := (h i).1
  have hd1 := (h (i + 1)).1
  have hsr := (h i).2.2.2.2.2.2.2.1
  simp only [pm, pmOf] at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs
    subst hs
    simp only [sgOf]; split
    · exact hdi
    · split
      · exact (hsr j hj).1
      · exact (hsr _ hd1).1

/-! ### Periodicity of the phase data -/

theorem ph_add_len (i : Nat) : c.ph (i + c.len) = c.ph i := by
  simp only [ph, Nat.add_mod_right]

theorem pm_add_len (i : Nat) : c.pm (i + c.len) = c.pm i := by
  simp only [pm, Nat.add_right_comm i c.len 1, ph_add_len]

theorem pm_mod (i : Nat) : c.pm (i % c.len) = c.pm i := by
  simp only [pm, ph_mod, ph_succ_mod]

theorem nxt_mod (i : Nat) (n : Nat → Nat) (j : Nat) : c.nxt (i % c.len) n j = c.nxt i n j := by
  simp only [nxt, slotIn, hat, ph_mod, ph_succ_mod]

theorem phaseLen_mod (i : Nat) (n : Nat → Nat) : c.phaseLen (i % c.len) n = c.phaseLen i n := by
  simp only [phaseLen, slotIn, hat, ph_mod, ph_succ_mod]

/-! ### Segments and the cycle map -/

/-- The copy map of phases `i, …, i + m - 1` in order. -/
def seg (i : Nat) : Nat → Cp
  | 0 => Cp.id
  | m + 1 => (c.pm (i + m)).comp (seg i m)

theorem seg_bdd (h : ∀ i, c.PhaseOk i) (i : Nat) : ∀ m, Cp.Bdd c.k (c.seg i m)
  | 0 => Cp.bdd_id _
  | m + 1 => Cp.bdd_comp (c.pm_bdd h _) (seg_bdd h i m)

/-- **Segment law**: `m` phases from phase `i` act by `seg i m` on the slots `j < k`. -/
theorem nAt_seg (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (i : Nat) :
    ∀ m j, j < c.k → c.nAt (i + m) j = (c.seg i m).ap (c.nAt i) j
  | 0, j, _ => (Cp.ap_id _ _).symm
  | m + 1, j, hj => by
    show c.nxt (i + m) (c.nAt (i + m)) j = ((c.pm (i + m)).comp (c.seg i m)).ap (c.nAt i) j
    rw [Cp.ap_comp, c.nxt_ap h hu (i + m) _ j hj]
    exact Cp.ap_congr (c.pm_bdd h (i + m)) (fun s hs => nAt_seg h hu i m s hs) hj

theorem seg_add_len (i : Nat) : ∀ m, c.seg (i + c.len) m = c.seg i m
  | 0 => rfl
  | m + 1 => by
    show (c.pm (i + c.len + m)).comp (c.seg (i + c.len) m) = (c.pm (i + m)).comp (c.seg i m)
    rw [seg_add_len i m, Nat.add_right_comm i c.len m, pm_add_len]

theorem seg_mul_len : ∀ q m, c.seg (q * c.len) m = c.seg 0 m
  | 0, m => by rw [Nat.zero_mul]
  | q + 1, m => by rw [Nat.succ_mul, seg_add_len, seg_mul_len q m]

/-- **The cycle map**: the copy map of one full cycle of `len` phases. -/
def cyc : Cp := c.seg 0 c.len

theorem cyc_bdd (h : ∀ i, c.PhaseOk i) : Cp.Bdd c.k c.cyc := c.seg_bdd h 0 c.len

/-- **Cycle law**: the counter vector at the start of cycle `q` is `cyc ^ q` applied to the initial vector. -/
theorem nAt_cycle (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) : ∀ q j, j < c.k → c.nAt (q * c.len) j = (c.cyc.pow q).ap c.nv0 j
  | 0, j, _ => by rw [Nat.zero_mul]; exact (Cp.ap_id _ _).symm
  | q + 1, j, hj => by
    rw [Nat.succ_mul, c.nAt_seg h hu (q * c.len) c.len j hj, seg_mul_len]
    show c.cyc.ap (c.nAt (q * c.len)) j = (c.cyc.comp (c.cyc.pow q)).ap c.nv0 j
    rw [Cp.ap_comp]
    exact Cp.ap_congr (c.cyc_bdd h) (fun s hs => nAt_cycle h hu q s hs) hj

/-! ### Counters are eventually affine on residue classes -/

/-- `ℓ` is a period of every source chain of the cycle map, from `k + 1` on. -/
def IsPeriod (ℓ : Nat) : Prop := ∀ j, j < c.k → Per (c.k + 1) ℓ (fun t => Cp.iter c.cyc.src t j)

/-- **A period exists** (pigeonhole on the `k + 1` possible sources). -/
theorem period_exists (h : ∀ i, c.PhaseOk i) : ∃ ℓ, 0 < ℓ ∧ c.IsPeriod ℓ := iter_per_all (c.cyc_bdd h)

/-- The drift of slot `j` over `ℓ` cycles, at cycle starts. -/
def drift (ℓ j : Nat) : Nat := c.cyc.dr (c.k + 1) ℓ j

/-- **Counters at cycle starts are eventually affine**: from cycle `k + 1` on, `ℓ` more cycles add `drift ℓ j`
to slot `j`. -/
theorem nAt_per (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (j : Nat) (hj : j < c.k)
    (q : Nat) (hq : c.k + 1 ≤ q) : c.nAt ((q + ℓ) * c.len) j = c.nAt (q * c.len) j + c.drift ℓ j := by
  rw [c.nAt_cycle h hu _ j hj, c.nAt_cycle h hu _ j hj]
  exact ap_pow_per (hp j hj) c.nv0 q hq

/-- The drift of slot `j` over `ℓ` cycles, read at phase `i` of the cycle. -/
def driftAt (ℓ i j : Nat) : Nat := rd ((c.seg 0 i).src j) (c.drift ℓ)

/-- **Counters on every residue class are eventually affine**: at phase `i` of cycle `q ≥ k + 1`, `ℓ` more
cycles add `driftAt ℓ i j`. -/
theorem nAt_per_res (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (i j : Nat) (hj : j < c.k)
    (q : Nat) (hq : c.k + 1 ≤ q) :
    c.nAt ((q + ℓ) * c.len + i) j = c.nAt (q * c.len + i) j + c.driftAt ℓ i j := by
  rw [c.nAt_seg h hu ((q + ℓ) * c.len) i j hj, c.nAt_seg h hu (q * c.len) i j hj, seg_mul_len, seg_mul_len]
  simp only [Cp.ap, driftAt]
  have e : rd ((c.seg 0 i).src j) (c.nAt ((q + ℓ) * c.len)) =
      rd ((c.seg 0 i).src j) (c.nAt (q * c.len)) + rd ((c.seg 0 i).src j) (c.drift ℓ) := by
    rw [← rd_add]
    exact rd_congr (fun s hs => c.nAt_per h hu hp s (c.seg_bdd h 0 i j hj s hs) q hq)
  rw [e]; omega

/-- **Closed form on a residue class**: `m` periods add `m · driftAt`. -/
theorem nAt_res_pow (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (i j : Nat) (hj : j < c.k)
    (q : Nat) (hq : c.k + 1 ≤ q) (m : Nat) :
    c.nAt ((q + m * ℓ) * c.len + i) j = c.nAt (q * c.len + i) j + m * c.driftAt ℓ i j :=
  per_affine_pow (g := fun q => c.nAt (q * c.len + i) j) (fun q hq => c.nAt_per_res h hu hp i j hj q hq) q hq m

/-- **Degree one** (the `KCert` form of `OrbitArith.no_superlinear`): every slot is bounded by an affine
function of the phase number. -/
theorem degree_one_K {t : Term} (hc : check c t = true) (hu : c.Uncoupled) (j : Nat) (hj : j < c.k) :
    ∃ a b, ∀ r, c.nAt r j ≤ a + b * r :=
  c.degree1_of_uncoupled hc ((c.uncoupled_iff (c.phaseOk_all hc)).1 hu) j hj

/-! ### Time: the phase length as an affine functional, the timed cycle map -/

/-- The slot whose value counts the blocks of phase `i + 1` (`none` when it is the consumed driver, reading `0`). -/
def ysrcOf (p q : Phase) : Option Nat := if p.srcAt q.drv = p.drv then none else some (p.srcAt q.drv)
/-- The timed copy map of a phase `p` followed by `q`: its update, the block length of `q` against the slot
that counts the blocks, and the constant `frameLen + blockLen · ex drv'`. -/
def tphOf (p q : Phase) : TAff := ⟨pmOf p q, [(q.blockLen, ysrcOf p q)], p.frameLen + q.blockLen * p.exAt q.drv⟩

def ysrc (i : Nat) : Option Nat := ysrcOf (c.ph i) (c.ph (i + 1))
/-- The block length of phase `i + 1`. -/
def yc (i : Nat) : Nat := (c.ph (i + 1)).blockLen
/-- The constant part of phase `i`'s length: its frame plus the blocks of the `ex` layers. -/
def zc (i : Nat) : Nat := (c.ph i).frameLen + (c.ph (i + 1)).blockLen * (c.ph i).exAt (c.ph (i + 1)).drv
/-- The timed copy map of phase `i`. -/
def tph (i : Nat) : TAff := tphOf (c.ph i) (c.ph (i + 1))

theorem tph_eq (i : Nat) : c.tph i = ⟨c.pm i, [(c.yc i, c.ysrc i)], c.zc i⟩ := rfl

/-- **The phase length is affine in the counter vector** (unconditionally). -/
theorem phaseLen_eq (i : Nat) (n : Nat → Nat) : c.phaseLen i n = c.zc i + c.yc i * rd (c.ysrc i) n := by
  simp only [phaseLen, slotIn, zc, yc, ysrc, ysrcOf, Nat.mul_add, hat_eq_rd]; omega

theorem ysrc_bdd (h : ∀ i, c.PhaseOk i) (i : Nat) : ∀ s, c.ysrc i = some s → s < c.k := by
  intro s hs
  simp only [ysrc, ysrcOf] at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs; subst hs
    exact ((h i).2.2.2.2.2.2.2.1 _ (h (i + 1)).1).1

theorem phaseLen_tph (i : Nat) (n : Nat → Nat) : c.phaseLen i n = (c.tph i).len n := by
  rw [phaseLen_eq, tph_eq]; show _ = c.zc i + (c.yc i * rd (c.ysrc i) n + 0); omega

theorem tph_bdd (h : ∀ i, c.PhaseOk i) (i : Nat) : TAff.Bdd c.k (c.tph i) :=
  ⟨c.pm_bdd h i, c.ysrc_bdd h i, trivial⟩

theorem tph_add_len (i : Nat) : c.tph (i + c.len) = c.tph i := by
  simp only [tph, Nat.add_right_comm i c.len 1, ph_add_len]

/-- The timed copy map of phases `i, …, i + m - 1`. -/
def tseg (i : Nat) : Nat → TAff
  | 0 => TAff.one
  | m + 1 => TAff.mul (tseg i m) (c.tph (i + m))

theorem tseg_A (i : Nat) : ∀ m, (c.tseg i m).A = c.seg i m
  | 0 => rfl
  | m + 1 => by show (c.pm (i + m)).comp (c.tseg i m).A = (c.pm (i + m)).comp (c.seg i m); rw [tseg_A i m]

theorem tseg_bdd (h : ∀ i, c.PhaseOk i) (i : Nat) : ∀ m, TAff.Bdd c.k (c.tseg i m)
  | 0 => TAff.bdd_one _
  | m + 1 => TAff.bdd_mul (tseg_bdd h i m) (c.tph_bdd h _)

theorem tseg_add_len (i : Nat) : ∀ m, c.tseg (i + c.len) m = c.tseg i m
  | 0 => rfl
  | m + 1 => by
    show TAff.mul (c.tseg (i + c.len) m) (c.tph (i + c.len + m)) = TAff.mul (c.tseg i m) (c.tph (i + m))
    rw [tseg_add_len i m, Nat.add_right_comm i c.len m, tph_add_len]

theorem tseg_mul_len : ∀ q m, c.tseg (q * c.len) m = c.tseg 0 m
  | 0, m => by rw [Nat.zero_mul]
  | q + 1, m => by rw [Nat.succ_mul, tseg_add_len, tseg_mul_len q m]

theorem steps_add (r : Nat) : ∀ m, c.steps (r + m) = c.steps r + sumTo m (fun t => c.phaseLen (r + t) (c.nAt (r + t)))
  | 0 => rfl
  | m + 1 => by
    show c.steps (r + m) + c.phaseLen (r + m) (c.nAt (r + m)) = c.steps r + (sumTo m _ + c.phaseLen (r + m) (c.nAt (r + m)))
    rw [steps_add r m]; omega

/-- **Segment time law**: the head steps of phases `i, …, i + m - 1` are the timed segment's functional of the
counter vector at phase `i`. -/
theorem tseg_len (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (i : Nat) :
    ∀ m, sumTo m (fun t => c.phaseLen (i + t) (c.nAt (i + t))) = (c.tseg i m).len (c.nAt i)
  | 0 => rfl
  | m + 1 => by
    show sumTo m _ + c.phaseLen (i + m) (c.nAt (i + m)) = (TAff.mul (c.tseg i m) (c.tph (i + m))).len (c.nAt i)
    rw [TAff.len_mul, tseg_len h hu i m, tseg_A, phaseLen_tph]
    congr 1
    exact TAff.len_congr (c.tph_bdd h (i + m)) (fun s hs => c.nAt_seg h hu i m s hs)

theorem steps_seg (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (q m : Nat) :
    c.steps (q * c.len + m) = c.steps (q * c.len) + (c.tseg 0 m).len (c.nAt (q * c.len)) := by
  rw [steps_add, c.tseg_len h hu, tseg_mul_len]

/-- **The Heisenberg-type image of a cycle**: the cycle's copy map, the time coefficients `y` (block lengths,
pulled back to the cycle start), and the constant time `z`. -/
def PhiK : TAff := c.tseg 0 c.len

theorem phiK_A : c.PhiK.A = c.cyc := c.tseg_A 0 c.len

theorem phiK_bdd (h : ∀ i, c.PhaseOk i) : TAff.Bdd c.k c.PhiK := c.tseg_bdd h 0 c.len

/-- **Cycle length**: cycle `q` takes `PhiK.len (nAt (q len))` = `z + Σ y · n` head steps. -/
theorem cycLen_phiK (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (q : Nat) :
    c.steps ((q + 1) * c.len) = c.steps (q * c.len) + c.PhiK.len (c.nAt (q * c.len)) := by
  rw [Nat.succ_mul]; exact c.steps_seg h hu q c.len

/-- **Power formula**: `q` cycles are `PhiK ^ q`. -/
theorem steps_cycles (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) : ∀ q, c.steps (q * c.len) = c.trLen + (c.PhiK.pow q).len c.nv0
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by
    rw [c.cycLen_phiK h hu q, steps_cycles h hu q]
    show _ = c.trLen + (TAff.mul (c.PhiK.pow q) c.PhiK).len c.nv0
    rw [TAff.len_mul, TAff.pow_A, phiK_A, Nat.add_assoc]
    congr 2
    exact TAff.len_congr (c.phiK_bdd h) (fun s hs => c.nAt_cycle h hu q s hs)

theorem steps_cycles_sum (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) :
    ∀ q, c.steps (q * c.len) = c.trLen + sumTo q (fun q' => c.PhiK.len (c.nAt (q' * c.len)))
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by
    rw [c.cycLen_phiK h hu q, steps_cycles_sum h hu q]
    show _ = c.trLen + (sumTo q _ + c.PhiK.len (c.nAt (q * c.len))); omega

/-! ### Time is quadratic: constant second difference over a period -/

/-- The increment of the segment time functional over `ℓ` cycles. -/
def Dseg (ℓ m : Nat) : Nat := lin (c.tseg 0 m).y (c.drift ℓ)
/-- The increment of the cycle length over `ℓ` cycles. -/
def Dk (ℓ : Nat) : Nat := c.Dseg ℓ c.len

theorem tseg_len_per (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (m q : Nat)
    (hq : c.k + 1 ≤ q) :
    (c.tseg 0 m).len (c.nAt ((q + ℓ) * c.len)) = (c.tseg 0 m).len (c.nAt (q * c.len)) + c.Dseg ℓ m := by
  rw [TAff.len_congr (c.tseg_bdd h 0 m) (n' := fun j => c.nAt (q * c.len) j + c.drift ℓ j)
    (fun s hs => c.nAt_per h hu hp s hs q hq), TAff.len_add]; rfl

/-- **Cycle lengths are eventually affine**: `ℓ` more cycles add `Dk ℓ`. -/
theorem cycLen_per (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (q : Nat) (hq : c.k + 1 ≤ q) :
    c.PhiK.len (c.nAt ((q + ℓ) * c.len)) = c.PhiK.len (c.nAt (q * c.len)) + c.Dk ℓ :=
  c.tseg_len_per h hu hp c.len q hq

/-- **Second difference of the step count at cycle starts is the constant `ℓ · Dk ℓ`** (the `KCert` form of
`OrbitArith.steps_second_diff`), from cycle `k + 1` on. -/
theorem steps_second_diff_K (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (q : Nat)
    (hq : c.k + 1 ≤ q) :
    c.steps ((q + 2 * ℓ) * c.len) + c.steps (q * c.len) = 2 * c.steps ((q + ℓ) * c.len) + ℓ * c.Dk ℓ := by
  rw [c.steps_cycles_sum h hu, c.steps_cycles_sum h hu, c.steps_cycles_sum h hu]
  exact second_diff_of_per_affine (fun q hq => c.cycLen_per h hu hp q hq) c.trLen q hq

/-- The same on every residue class `i` within the cycle, with the same constant. -/
theorem steps_second_diff_res (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) {ℓ : Nat} (hp : c.IsPeriod ℓ) (i q : Nat)
    (hq : c.k + 1 ≤ q) :
    c.steps ((q + 2 * ℓ) * c.len + i) + c.steps (q * c.len + i) = 2 * c.steps ((q + ℓ) * c.len + i) + ℓ * c.Dk ℓ := by
  rw [c.steps_seg h hu, c.steps_seg h hu, c.steps_seg h hu]
  have h0 := c.steps_second_diff_K h hu hp q hq
  have h1 := c.tseg_len_per h hu hp i q hq
  have h2 := c.tseg_len_per h hu hp i (q + ℓ) (by omega)
  rw [show q + ℓ + ℓ = q + 2 * ℓ by omega] at h2
  omega

/-! ### Quadratic bound on the step count -/

/-- A bound on every update constant `bg`. -/
def bgB : Nat := c.exB + c.exB * c.wrB

theorem bg_le (hlen : 0 < c.len) (i j : Nat) : c.bg i j ≤ c.bgB := by
  rw [bg_eq]; simp only [bgB]; split
  · exact Nat.zero_le _
  · simp only [kst]
    have h1 := c.exAt_le hlen i j
    have h2 := c.exAt_le hlen i (c.ph (i + 1)).drv
    have h3 := c.wgt_le hlen (i + 1) j
    have h4 : (c.ph i).exAt (c.ph (i + 1)).drv * c.wgt i j ≤ c.exB * c.wrB := Nat.mul_le_mul h2 h3
    omega

/-- **Uniform linear bound** on all slots: `nAt r j ≤ n0B + r · bgB`. -/
theorem nAt_le_K (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (hlen : 0 < c.len) :
    ∀ r j, j < c.k → c.nAt r j ≤ c.n0B + r * c.bgB
  | 0, j, _ => by
    rw [Nat.zero_mul, Nat.add_zero]; exact OrbitImage.getD_le_sum _ j
  | r + 1, j, hj => by
    show c.nxt r (c.nAt r) j ≤ _
    rw [c.update_affine h r j hj (hu r j hj)]
    have h1 : c.hat r (c.nAt r) (c.sg r j) ≤ c.n0B + r * c.bgB := by
      simp only [hat]; split
      · exact Nat.zero_le _
      · have hs : c.sg r j < c.k := by
          have := c.pm_bdd h r j hj
          by_cases hd : c.sg r j = (c.ph r).drv
          · rw [hd]; exact (h r).1
          · exact this _ (by
              show (if c.sg r j = (c.ph r).drv then none else some (c.sg r j)) = some (c.sg r j)
              rw [if_neg hd])
        exact nAt_le_K h hu hlen r _ hs
    have h2 := c.bg_le hlen r j
    rw [Nat.succ_mul]; omega

/-- Bounds on the time data. -/
def zB : Nat := sumTo c.len c.zc
def yB : Nat := sumTo c.len c.yc

theorem zc_mod (i : Nat) : c.zc (i % c.len) = c.zc i := by simp only [zc, ph_mod, ph_succ_mod]
theorem yc_mod (i : Nat) : c.yc (i % c.len) = c.yc i := by simp only [yc, ph_succ_mod]

theorem zc_le (hlen : 0 < c.len) (i : Nat) : c.zc i ≤ c.zB := by
  rw [← zc_mod]; exact le_sumTo c.len _ (Nat.mod_lt _ hlen)
theorem yc_le (hlen : 0 < c.len) (i : Nat) : c.yc i ≤ c.yB := by
  rw [← yc_mod]; exact le_sumTo c.len _ (Nat.mod_lt _ hlen)

/-- The phase length is bounded by an affine function of the phase number. -/
theorem phaseLen_le (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (hlen : 0 < c.len) (r : Nat) :
    c.phaseLen r (c.nAt r) ≤ c.zB + c.yB * c.n0B + (c.yB * c.bgB) * r := by
  rw [phaseLen_eq]
  have h1 : rd (c.ysrc r) (c.nAt r) ≤ c.n0B + r * c.bgB := by
    cases hy : c.ysrc r with
    | none => exact Nat.zero_le _
    | some s => exact c.nAt_le_K h hu hlen r s (c.ysrc_bdd h r s hy)
  have h2 : c.yc r * rd (c.ysrc r) (c.nAt r) ≤ c.yB * (c.n0B + r * c.bgB) := Nat.mul_le_mul (c.yc_le hlen r) h1
  have h3 := c.zc_le hlen r
  rw [Nat.mul_add, Nat.mul_comm r, ← Nat.mul_assoc] at h2
  omega

/-- **Time has degree at most two**: `steps r ≤ trLen + r · B1 + B2 · r²` with `B1 = zB + yB n0B`, `B2 = yB bgB`. -/
theorem steps_le_K (h : ∀ i, c.PhaseOk i) (hu : c.Uncoupled) (hlen : 0 < c.len) :
    ∀ r, c.steps r ≤ c.trLen + r * (c.zB + c.yB * c.n0B) + (c.yB * c.bgB) * (r * r)
  | 0 => by rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]; exact Nat.le_refl _
  | r + 1 => by
    show c.steps r + c.phaseLen r (c.nAt r) ≤ _
    have h1 := steps_le_K h hu hlen r
    have h2 := c.phaseLen_le h hu hlen r
    have e : (c.yB * c.bgB) * ((r + 1) * (r + 1)) = (c.yB * c.bgB) * (r * r) + (c.yB * c.bgB) * r + (c.yB * c.bgB) * r + c.yB * c.bgB := by
      rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.succ_mul]; omega

/-- **Degree two for time** (existential form): `∃ a b, ∀ r, steps r ≤ a + b r + b r²`. -/
theorem time_quadratic_K {t : Term} (hc : check c t = true) (hu : c.Uncoupled) :
    ∃ a b, ∀ r, c.steps r ≤ a + b * r + b * (r * r) := by
  have h := c.phaseOk_all hc
  have hlen : 0 < c.len := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
  refine ⟨c.trLen, c.zB + c.yB * c.n0B + c.yB * c.bgB, fun r => ?_⟩
  have h1 := c.steps_le_K h hu hlen r
  have h2 : (c.zB + c.yB * c.n0B + c.yB * c.bgB) * r = (c.zB + c.yB * c.n0B) * r + (c.yB * c.bgB) * r := Nat.add_mul ..
  have h3 : (c.zB + c.yB * c.n0B + c.yB * c.bgB) * (r * r) = (c.zB + c.yB * c.n0B) * (r * r) + (c.yB * c.bgB) * (r * r) := Nat.add_mul ..
  rw [Nat.mul_comm r] at h1
  omega

end MultiCounter.KCert
