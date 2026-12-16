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

end OrbitJordan
