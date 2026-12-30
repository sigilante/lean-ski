import Ski.SI6Power

/-!
# One term that raises every numeral from 2 on to at least a tower

`SI6Power.tower2_sbi_spec` raises the numeral `2` by a term that depends on `m`.  Here one fixed
term `raise = S (S I (S S I)) I`, over `{S, I}`, sends the numeral `m` to `f^k x` with
`k = lvl m m`, where `lvl m 0 = m` and `lvl m (j+1) = (lvl m j ^ m) ^ (lvl m j ^ m)`; and
`tower2 m ≤ lvl m m` for `m ≥ 2`.  (For `m = 1` the value is `1`.)

* `raise_red`: `raise c ↠ c (S S I c) c`.
* `raise_spec`: `raise (churchSBI n) f x ↠ f^(lvl (n+1) (n+1)) x`.
* `tower2_le_lvl`: `tower2 j ≤ lvl m j` for `m ≥ 2`.
* `raise_ge_tower`: for `n ≥ 1` the exponent is at least `tower2 (n+1)`.

Only the term `raise` is over `{S, I}` (`raise_inBasis_SI`): the numerals from `2` on contain `B`,
and the reductions are by steps of `S`, `B`, `I` (`WeakBases.no_church_ge_two_in_SI` says no term
over `{S, I}` acts as a numeral from `2` on).  `raise_spec` shows that `f^k x` is reached, not that
`k` is the only exponent reached.

The term was proposed by a reviewing session (Wizard) of SI3's
update of 2026-12-31; the bound was by hand there.
-/

namespace SI3Raise
open WeakBases CubeInterior SI6Power

/-- `t` acts as the numeral `N`: `t f x ↠ f^N x` for all terms `f`, `x`. -/
def ActsAs (t : BTerm) (N : Nat) : Prop :=
  ∀ f x : BTerm, BSteps basisSBI (t ⋄ f ⋄ x) (iterApp N f x)

theorem actsAs_church (n : Nat) : ActsAs (churchSBI n) (n + 1) := churchSBI_spec n

theorem actsAs_of_bsteps {t u : BTerm} {N : Nat} (h : BSteps basisSBI t u) (hu : ActsAs u N) :
    ActsAs t N :=
  fun f x => (BSteps.appL x (BSteps.appL f h)).trans (hu f x)

theorem iter_actsAs {t : BTerm} {N : Nat} (ht : ActsAs t N) :
    ∀ (j : Nat) (g y : BTerm), BSteps basisSBI (iterApp j t g ⋄ y) (iterApp (N ^ j) g y)
  | 0, g, y => by
    rw [Nat.pow_zero]; exact .refl _
  | j + 1, g, y => by
    have ha : BSteps basisSBI (t ⋄ iterApp j t g ⋄ y) (iterApp N (iterApp j t g) y) :=
      ht (iterApp j t g) y
    have hb : BSteps basisSBI (iterApp N (iterApp j t g) y) (iterApp (N * N ^ j) g y) :=
      bsteps_iterApp_mul N (N ^ j) (iterApp j t g) g (fun z => iter_actsAs ht j g z) y
    rw [show N * N ^ j = N ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at hb
    exact ha.trans hb

/-- If `a` acts as `N` and `b` as `M`, then `a b` acts as `M ^ N`. -/
theorem actsAs_app {a b : BTerm} {N M : Nat} (ha : ActsAs a N) (hb : ActsAs b M) :
    ActsAs (a ⋄ b) (M ^ N) :=
  fun f x => (BSteps.appL x (ha b f)).trans (iter_actsAs hb N f x)

/-- `G c = S S I c`. -/
def G (c : BTerm) : BTerm := cS ⋄ cS ⋄ cI ⋄ c

theorem G_red (c q : BTerm) : BSteps basisSBI (G c ⋄ q) (c ⋄ q ⋄ (c ⋄ q)) :=
  .step (.appL q (.S cS cI c rfl))
    (.step (.S c (cI ⋄ c) q rfl)
      (.step (.appR (c ⋄ q) (.appL q (.I c rfl))) (.refl _)))

/-- One level: `Q ↦ (Q ^ m) ^ (Q ^ m)`. -/
def up (m Q : Nat) : Nat := (Q ^ m) ^ (Q ^ m)

theorem actsAs_G {c q : BTerm} {m Q : Nat} (hc : ActsAs c m) (hq : ActsAs q Q) :
    ActsAs (G c ⋄ q) (up m Q) :=
  actsAs_of_bsteps (G_red c q) (actsAs_app (actsAs_app hc hq) (actsAs_app hc hq))

/-- `lvl m 0 = m`, `lvl m (j+1) = up m (lvl m j)`. -/
def lvl (m : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => up m (lvl m j)

theorem actsAs_iter_G {c : BTerm} {m : Nat} (hc : ActsAs c m) :
    ∀ j : Nat, ActsAs (iterApp j (G c) c) (lvl m j)
  | 0 => hc
  | j + 1 => actsAs_G hc (actsAs_iter_G hc j)

/-- The raising term `S (S I (S S I)) I`. -/
def raise : BTerm := cS ⋄ (cS ⋄ cI ⋄ (cS ⋄ cS ⋄ cI)) ⋄ cI

/-- The term itself uses only `S` and `I`. -/
theorem raise_inBasis_SI : InBasis basisSI raise :=
  ⟨⟨rfl, ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩, rfl⟩

theorem raise_inBasis : InBasis basisSBI raise :=
  ⟨⟨rfl, ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩, rfl⟩

theorem raise_red (c : BTerm) : BSteps basisSBI (raise ⋄ c) (c ⋄ G c ⋄ c) :=
  .step (.S (cS ⋄ cI ⋄ (cS ⋄ cS ⋄ cI)) cI c rfl)
    (.step (.appL (cI ⋄ c) (.S cI (cS ⋄ cS ⋄ cI) c rfl))
      (.step (.appL (cI ⋄ c) (.appL (G c) (.I c rfl)))
        (.step (.appR (c ⋄ G c) (.I c rfl)) (.refl _))))

/-- `raise` applied to the numeral `n + 1` acts as `lvl (n+1) (n+1)`. -/
theorem raise_actsAs (n : Nat) : ActsAs (raise ⋄ churchSBI n) (lvl (n + 1) (n + 1)) :=
  actsAs_of_bsteps
    ((raise_red (churchSBI n)).trans (churchSBI_spec n (G (churchSBI n)) (churchSBI n)))
    (actsAs_iter_G (actsAs_church n) (n + 1))

theorem raise_spec (n : Nat) (f x : BTerm) :
    BSteps basisSBI (raise ⋄ churchSBI n ⋄ f ⋄ x) (iterApp (lvl (n + 1) (n + 1)) f x) :=
  raise_actsAs n f x

theorem tower2_le_lvl {m : Nat} (hm : 2 ≤ m) : ∀ j : Nat, tower2 j ≤ lvl m j
  | 0 => hm
  | j + 1 => by
    have ih := tower2_le_lvl hm j
    have hT : 1 ≤ tower2 j := tower2_pos j
    have hL : 1 ≤ lvl m j := Nat.le_trans hT ih
    have hLm : lvl m j ≤ lvl m j ^ m := Nat.le_self_pow (by omega) _
    show tower2 j ^ tower2 j ≤ (lvl m j ^ m) ^ (lvl m j ^ m)
    calc tower2 j ^ tower2 j ≤ lvl m j ^ tower2 j := Nat.pow_le_pow_left ih _
      _ ≤ lvl m j ^ lvl m j := Nat.pow_le_pow_right hL ih
      _ ≤ (lvl m j ^ m) ^ lvl m j := Nat.pow_le_pow_left hLm _
      _ ≤ (lvl m j ^ m) ^ (lvl m j ^ m) := Nat.pow_le_pow_right (Nat.le_trans hL hLm) hLm

/-- For every numeral from `2` on there is one exponent `k ≥ tower2` of it, the same for all
`f`, `x`, with `raise` applied to the numeral, `f` and `x` reducing to `f^k x`. -/
theorem raise_ge_tower (n : Nat) (hn : 1 ≤ n) :
    ∃ k, tower2 (n + 1) ≤ k ∧ ∀ f x : BTerm,
      BSteps basisSBI (raise ⋄ churchSBI n ⋄ f ⋄ x) (iterApp k f x) :=
  ⟨_, tower2_le_lvl (by omega) (n + 1), raise_spec n⟩

/-- For the numeral `1` the value is `1`. -/
theorem lvl_one : ∀ j : Nat, lvl 1 j = 1
  | 0 => rfl
  | j + 1 => by show (lvl 1 j ^ 1) ^ (lvl 1 j ^ 1) = 1; rw [lvl_one j]

end SI3Raise
