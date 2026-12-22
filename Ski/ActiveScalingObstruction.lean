import Ski.WeakNormBlocks
open Term

/-!
# Stage 2: Active-Data Normal-Order Scaling Obstructions (Zero Inert Atoms)

Whereas Theorems G and H (PRs #188–#189, S50) obstruct inert-atom (`K`, `I`) representations under
arbitrary-order reduction, this module proves **pure-`S` (zero inert atoms!) arbitrary-order
(`WSteps` / `Convertible`) obstructions** on **active pure-`S` numeral encodings `Num : Nat → Term`**:

1. **Universal Non-Contraction Law (non-erasing monotonicity of pure `S`)**:
   * `nf_sz_ge_add`: if `PureS F`, `PureS t`, `Normal n`, and `Convertible (F ⬝ t) n`, then
     `sz F + sz t ≤ sz n` (hence `sz t < sz n`).
   * `no_nonincreasing_on_nf_numerals`: on **any** closed pure-`S` normal-form encoding `Num`
     with `sz (Num m) ≤ sz (Num n)`, **no** closed pure-`S` combinator `F` satisfies
     `Convertible (F ⬝ Num n) (Num m)`. This unconditionally rules out `n ↦ ⌊n/2⌋`, `n ↦ n - 1`,
     Collatz's even branch `n/2`, FRACTRAN division, fixed points, and cycles on every
     size-monotone normal-form pure-`S` numeral encoding under arbitrary-order reduction.
   * `no_finite_readout_on_nf_numerals`: **no** closed pure-`S` combinator `P` maps an
     unbounded-size normal-form encoding `Num` into any finite list of normal-form outputs
     (unconditionally ruling out parity / mod-`d` readouts `Num(n) ↦ {Even, Odd}` on normal-form
     pure-`S` numerals).

2. **Block-Rigidity & Wrapper-Only Collapse (35 of 38 blocks of `Num(n)`)**:
   * `no_block_preserver_of_29`: for 29 of 38 blocks `b`, no closed pure-`S` `F` satisfies
     `Convertible (F ⬝ t) u` with `fold t = b` and `fold u = b`.
   * `preserver_17_27_eq_S` and `preserver_4_eq_S1`: for the 6 blocks `b ∈ {12, 17, 22, 27, 30, 34}`, every closed
     pure-`S` `F` preserving block `b` is literally `S` (for `17, 27`) or `S ⬝ x` (for `12, 22,
     30, 34`), so `F ⬝ t` is already a head normal form and never contracts a root redex.
   * `tower_numeral_successor_only`: for literal tower numerals `tower n = S^n (S S)` (`n ≥ 4`),
     any closed pure-`S` `F` satisfying `Convertible (F ⬝ tower n) (tower m)` (`m ≥ 4`) must be
     `F = S` with `m = n + 1` (ruling out doubling `n ↦ 2n`, `+2`, etc.).
   * `unary_chain_successor_only`: for any injective-up-to-convertibility unary right-chain
     `Num 0 = base`, `Num (n + 1) = S ⬝ X ⬝ Num n` whose terms stay in `{12, 22, 30, 34}`,
     any closed pure-`S` `F` computing `f : Nat → Nat` (`∀ n, Convertible (F ⬝ Num n) (Num (f n))`
     with `f n ≥ 1`) must satisfy `f n = n + 1` for all `n` — **only successor is computable;
     no doubling (`2n`), no `+2`, no halving, no branching**.

What remains open (not proved here): active pure-`S` numeral encodings whose numerals are
non-normalizing (e.g. `fold (Num n) ∈ {25, 31, 36}` with non-normalizing components) or
non-unary normal-form encodings living exclusively in `fold (Num n) ∈ {25, 31}` for strictly
increasing functions such as `n ↦ 2n`.
-/

namespace ActiveScalingObstruction
open HnfS HeadRec Conv Ncfp BExp WeakNormBlocks

/-! ## Section 1: Universal Non-Contraction Law (Arbitrary-Order Pure `S`) -/

/-- Under arbitrary-order convertibility, applying any closed pure-`S` `F` to `t` to reach a
normal form `n` satisfies `sz F + sz t ≤ sz n` (strictly greater than `sz t`). -/
theorem nf_sz_ge_add {F t n : Term} (hF : PureS F) (ht : PureS t) (hN : Normal n)
    (hc : Convertible (F ⬝ t) n) : sz F + sz t ≤ sz n := by
  obtain ⟨w, h1, h2⟩ := conv_iff_join.mp hc
  have e := hN.wsteps h2
  rw [e] at h1
  have hle := sz_wsteps (.app hF ht) h1
  exact hle

theorem nf_sz_lt {F t n : Term} (hF : PureS F) (ht : PureS t) (hN : Normal n)
    (hc : Convertible (F ⬝ t) n) : sz t < sz n := by
  have h1 := nf_sz_ge_add hF ht hN hc
  have := sz_pos F
  omega

/-- **No non-increasing operation on normal-form pure-`S` numerals**: if `sz (Num m) ≤ sz (Num n)`,
no closed pure-`S` `F` satisfies `Convertible (F ⬝ Num n) (Num m)`. -/
theorem no_nonincreasing_on_nf_numerals {Num : Nat → Term}
    (hp : ∀ k, PureS (Num k)) (hnf : ∀ k, Normal (Num k))
    {F : Term} (hF : PureS F) {n m : Nat} (hle : sz (Num m) ≤ sz (Num n)) :
    ¬ Convertible (F ⬝ Num n) (Num m) := by
  intro hc
  have hlt := nf_sz_lt hF (hp n) (hnf m) hc
  omega

/-- Maximum leaf count of a list of terms. -/
def maxSz : List Term → Nat
  | [] => 0
  | x :: xs => Nat.max (sz x) (maxSz xs)

theorem sz_le_maxSz {x : Term} : ∀ {L : List Term}, x ∈ L → sz x ≤ maxSz L
  | [], h => nomatch h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (sz_le_maxSz h') (Nat.le_max_right _ _)

/-- **No finite-output readout (e.g. parity / mod-`d` bit) on normal-form pure-`S` numerals**:
if `Num` has unbounded leaf count, no closed pure-`S` `P` maps every `Num n` to some normal form
in a fixed finite list `outs`. -/
theorem no_finite_readout_on_nf_numerals {Num : Nat → Term}
    (hp : ∀ k, PureS (Num k)) (hunb : ∀ B, ∃ n, B < sz (Num n))
    {outs : List Term} (houts : ∀ y ∈ outs, Normal y)
    {P : Term} (hP : PureS P) :
    ¬ (∀ n, ∃ y ∈ outs, Convertible (P ⬝ Num n) y) := by
  intro hread
  obtain ⟨n, hbig⟩ := hunb (maxSz outs)
  obtain ⟨y, hy, hc⟩ := hread n
  have hlt := nf_sz_lt hP (hp n) (houts y hy) hc
  have hle := sz_le_maxSz hy
  omega

/-! ## Section 2: Block-Rigidity & Wrapper-Only Collapse (35 of 38 Blocks) -/

/-- The 6 blocks where every block-preserving `F` is a literal wrapper (`S` or `S ⬝ x`). -/
def wrapperOnlyBlocks : List Nat := [12, 17, 22, 27, 30, 34]

/-- The 3 active-head blocks where a 2-item HNF or hnf-less `F` can preserve the block. -/
def activeBlocks : List Nat := [25, 31, 36]

/-- Finite certificate:
1. For `b ∉ wrapperOnlyBlocks ∪ activeBlocks` (29 blocks), `∀ a < 38, β a b ≠ b`.
2. For `b ∈ {17, 27}`, `β a b = b → a = 0`.
3. For `b ∈ {12, 22, 30, 34}`, `β a b = b → ∀ u v, β u v = a → u = 0` (and `a ≠ 0`). -/
def blockRigidB : Bool :=
  (r38.all fun b =>
    (b ∈ wrapperOnlyBlocks) || (b ∈ activeBlocks) ||
    r38.all fun a => β a b != b) &&
  ([17, 27].all fun b => r38.all fun a => (β a b != b) || (a == 0)) &&
  ([12, 22, 30, 34].all fun b => r38.all fun a =>
    (β a b != b) || ((a != 0) && r38.all fun u => r38.all fun v => (β u v != a) || (u == 0)))

theorem blockRigidB_eq : blockRigidB = true := by decide +kernel

/-- **29 of 38 blocks admit no closed pure-`S` block-preserving operator at all**. -/
theorem no_block_preserver_of_29 {F t u : Term} (hF : PureS F) (ht : PureS t) (hu : PureS u)
    (heq : fold t = fold u) (hnotW : fold t ∉ wrapperOnlyBlocks) (hnotA : fold t ∉ activeBlocks) :
    ¬ Convertible (F ⬝ t) u := by
  intro hc
  have ef : β (fold F) (fold t) = fold t := by
    have e := fold_conv (.app hF ht) hu hc
    rw [← heq] at e
    exact e
  have hb := blockRigidB_eq
  simp only [blockRigidB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
  rcases hb.1.1 (fold t) (fold_lt ht) with (h | h) | h
  · exact hnotW h
  · exact hnotA h
  · exact h (fold F) (fold_lt hF) ef

/-- **Wrapper-only collapse on `{17, 27}`**: any closed pure-`S` `F` preserving block `17` or
`27` is literally `S`. -/
theorem preserver_17_27_eq_S {F t u : Term} (hF : PureS F) (ht : PureS t) (hu : PureS u)
    (heq : fold t = fold u) (hb17 : fold t = 17 ∨ fold t = 27)
    (hc : Convertible (F ⬝ t) u) : F = S := by
  have ef : β (fold F) (fold t) = fold t := by
    have e := fold_conv (.app hF ht) hu hc
    rw [← heq] at e
    exact e
  have hb := blockRigidB_eq
  simp only [blockRigidB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have hmem : fold t ∈ [17, 27] := by rcases hb17 with h | h <;> simp [h]
  have h0 := (hb.1.2 (fold t) hmem (fold F) (fold_lt hF)).resolve_left (fun hn => hn ef)
  exact (fold_eq_zero hF).mp h0

/-- **Wrapper-only collapse on `{12, 22, 30, 34}`**: any closed pure-`S` `F` preserving one of
these 4 blocks is literally `S ⬝ x` for some closed pure-`S` `x`. -/
theorem preserver_4_eq_S1 {F t u : Term} (hF : PureS F) (ht : PureS t) (hu : PureS u)
    (heq : fold t = fold u) (hmem : fold t ∈ [12, 22, 30, 34])
    (hc : Convertible (F ⬝ t) u) : ∃ x, PureS x ∧ F = S ⬝ x := by
  have ef : β (fold F) (fold t) = fold t := by
    have e := fold_conv (.app hF ht) hu hc
    rw [← heq] at e
    exact e
  have hb := blockRigidB_eq
  simp only [blockRigidB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  have h1 := (hb.2 (fold t) hmem (fold F) (fold_lt hF)).resolve_left (fun hn => hn ef)
  cases hF with
  | S => exact absurd rfl h1.1
  | @app a x ha hx =>
    have ea := (h1.2 (fold a) (fold_lt ha) (fold x) (fold_lt hx)).resolve_left (fun hn => hn rfl)
    exact ⟨x, hx, by rw [(fold_eq_zero ha).mp ea]⟩

/-- For `k ≥ 4`, `fold (tower k) = 17`. -/
theorem fold_tower_ge4 : ∀ k : Nat, 4 ≤ k → fold (tower k) = 17 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · rw [← heq]; decide
    · show β 0 (fold (tower k)) = 17
      rw [ih (by omega)]
      decide

/-- **Tower numeral rigidity**: on literal tower numerals `tower n = S^n (S S)` (`n ≥ 4`), any
closed pure-`S` `F` mapping `tower n` to `tower m` (`m ≥ 4`) under `Convertible` must be
`F = S` and `m = n + 1` (ruling out doubling `n ↦ 2n`, `+2`, halving, etc.). -/
theorem tower_numeral_successor_only {F : Term} (hF : PureS F) {n m : Nat}
    (hn : 4 ≤ n) (hm : 4 ≤ m) (hc : Convertible (F ⬝ tower n) (tower m)) :
    F = S ∧ m = n + 1 := by
  have h17n := fold_tower_ge4 n hn
  have h17m := fold_tower_ge4 m hm
  have eF : F = S := preserver_17_27_eq_S hF (tower_pure n) (tower_pure m)
    (h17n.trans h17m.symm) (.inl h17n) hc
  refine ⟨eF, ?_⟩
  rw [eF] at hc
  obtain ⟨w, h1, h2⟩ := conv_iff_join.mp hc
  have e1 := (tower_normal (n + 1)).wsteps h1
  have e2 := (tower_normal m).wsteps h2
  have et : tower (n + 1) = tower m := e1.symm.trans e2
  have hsz : ∀ k : Nat, sz (tower k) = k + 2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => show 1 + sz (tower k) = (k + 1) + 2; omega
  have esz := congrArg sz et
  rw [hsz (n + 1), hsz m] at esz
  omega

/-- Unary right-chain numerals: `uChain X base 0 = base`, `uChain X base (n+1) = S ⬝ X ⬝ uChain X base n`. -/
def uChain (X base : Term) : Nat → Term
  | 0 => base
  | n + 1 => S ⬝ X ⬝ uChain X base n

theorem uChain_pure {X base : Term} (hX : PureS X) (hb : PureS base) :
    ∀ n, PureS (uChain X base n)
  | 0 => hb
  | n + 1 => .app (.app .S hX) (uChain_pure hX hb n)

/-- **Unary right-chain rigidity**: on any injective-up-to-convertibility unary right-chain
`uChain X base` staying in `{12, 22, 30, 34}`, any closed pure-`S` `F` computing `f : Nat → Nat`
(`Convertible (F ⬝ uChain X base n) (uChain X base (f n))` with `1 ≤ f n`) must satisfy
`f n = n + 1` (only successor is computable; no doubling `2n`, no `+2`, no branching). -/
theorem unary_chain_successor_only {X base F : Term} (hX : PureS X) (hb : PureS base) (hF : PureS F)
    (hinj : ∀ i j, Convertible (uChain X base i) (uChain X base j) → i = j)
    {n m : Nat} (hm : 1 ≤ m)
    (hblk : fold (uChain X base n) ∈ [12, 22, 30, 34])
    (heq : fold (uChain X base n) = fold (uChain X base m))
    (hc : Convertible (F ⬝ uChain X base n) (uChain X base m)) :
    m = n + 1 := by
  obtain ⟨x, hx, eF⟩ := preserver_4_eq_S1 hF (uChain_pure hX hb n) (uChain_pure hX hb m) heq hblk hc
  rw [eF] at hc
  cases m with
  | zero => omega
  | succ m' =>
    have hc' : Convertible (S ⬝ x ⬝ uChain X base n) (S ⬝ X ⬝ uChain X base m') := hc
    obtain ⟨_, b', hs, _, hcb⟩ :=
      hnf2_conv (.app (.app .S hx) (uChain_pure hX hb n)) hX (uChain_pure hX hb m') hc'
    have eq := InfNF.steps_from_hnf (.inr (.inr ⟨x, uChain X base n, rfl⟩)) hs
    injection eq with _ eb'
    rw [eb'] at hcb
    have enm : n = m' := hinj n m' hcb
    omega

end ActiveScalingObstruction
