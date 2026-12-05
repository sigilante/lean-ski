import Ski.HnfSound
open Term

/-!
# Fold death certificates for pure S: Claim D, LIVE-S, DEPTH-2 and Theorem EX

The 38-block fold of `HnfS` sends a closed pure-S term to its block, and a term whose
block is ⊥ (block `36`) has no head normal form (`HnfS.no_hnf_of_bot`).  This module
uses that one completeness fact, plus finite checks on the block table, to certify that
certain families of closed pure-S terms have no head normal form
(notes `UNIV-P4-DEATH.md` §1.2, §1.3, §1.4, §3.2, §3.3).

* `fold_ne_zero`: block `0` is exactly `{S}` (`HnfSound.fold_eq_zero`, restated).
* `D_fold` (Claim D): for `a ≠ S`, some `S a b Sᴷ` with `K ≤ 5` has no head normal form.
* `liveS_fold` (LIVE-S, fold form): a cyclic chain `J β₁ ⋯ β_K` whose period contains a
  cell other than `S` has a prefix with `K ≤ 8 · |β|` and no head normal form.  The
  certificate is a rank on the blocks that never drops along a transition and strictly
  rises on every letter other than `S` (`potB`).
* `fold_InL_four`: `fold (J₀ Sⁿ) = 12` for `J₀ ∈ 𝓛 = {S, S S} ∪ {S S A Sʲ}` and `n ≥ 4`.
* `depth2_any`, `depth2`, `depth2_iff` (DEPTH-2 (a), (b), (c)): after `J₀ Sⁿ` with
  `J₀ ∈ 𝓛` and `n ≥ 4`, every word of four cells starting with a cell other than `S`, and
  every word `e c c'` with `c, c' ∈ {S, e}`, gives a term with no head normal form; and
  `J₀ Sⁿ e c` has no head normal form exactly when `β (β 12 (fold e)) (fold c) = 36`.
  The sets of blocks of `e` where `e S` or `e e` survives are `sedB`, `seeB`; `survivors`
  pins them as block lists (a statement about block numbers; combine it with `depth2_iff`
  for the term-level reading).
* `depth2_one`: `J₀ Sⁿ e` always has a head normal form.
* `ex_drain` (Theorem EX): `Sⁿ (S S) c₂ c₃` has no head normal form for all `n ≥ 5`.

Every finite fact is a `decide +kernel` check on the block table; no `native_decide`.
Two theorems use the soundness of the fold (`HnfSound.sound`, in the axiom gate):
`depth2_iff`, for its "only if" direction (no head normal form ⇒ block ⊥), and
`depth2_one`.  Nothing else here uses soundness.  Only words of exactly three cells
after `J₀ Sⁿ` are covered by `depth2`; the note's claim for all longer words in `{S, e}*`
would also need row `36` to be absorbing, which is not stated here.

**Not mechanized here** (hand proofs that stay outside Lean): PULL-WHNF (a live chain
pulls a whnf), Theorem CV's substitution step, and CLOSED-DEATH (no head normal form of
`t_w` ⇒ `node(w)` does not exist).  These need terms with variables, and lean-ski's
`Term` has none.  They are the steps that turn the statements below into "the chain is
not live" and "the drain cell is E".  Nor is the DRAIN-DEATH residual class (§3.4) or
the [C] computations of the note mechanized.
-/

namespace HnfDeath
open HnfS

/-! ## Spines with `S` arguments -/

/-- `t ⬝ S ⬝ ⋯ ⬝ S` with `k` arguments `S`. -/
def appS (t : Term) : Nat → Term
  | 0 => t
  | k + 1 => appS t k ⬝ S

/-- The chain `J β₁ ⋯ β_K` with the cells `bs` repeated cyclically
(`βᵢ = bs[(i - 1) mod |bs|]`). -/
def chainT (J : Term) (bs : List Term) : Nat → Term
  | 0 => J
  | m + 1 => chainT J bs m ⬝ bs.getD (m % bs.length) S

/-- `x` followed by `k` letters `0` (the block of `S`). -/
def it0 (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => β (it0 x k) 0

/-! ## Finite checks -/

/-- Claim D: from `S a b` (block `β (β 0 p) q`, `p ≠ 0`) some `K ≤ 5` letters `S` reach ⊥. -/
def dB : Bool := r38.all fun p => p == 0 || r38.all fun q =>
  (List.range 6).any fun K => it0 (β (β 0 p) q) K == 36

/-- The rank certificate of `UNIV-P4-DEATH` §1.3 (entry `36` unused). -/
def rk : List Nat :=
  [0, 1, 1, 2, 1, 1, 3, 2, 1, 1, 1, 1, 4, 2, 3, 2, 2, 1, 1, 1, 1, 4, 5, 5, 2, 6, 2, 1, 1, 2, 5, 7,
   5, 4, 6, 2, 0, 2]

/-- The rank with ⊥ placed on top, at `8`. -/
def pot (x : Nat) : Nat := if x = 36 then 8 else rk.getD x 0

/-- Along every transition the potential does not drop, and on a letter other than `0` it
rises (capped at `8`). -/
def potB : Bool := r38.all fun x => r38.all fun p =>
  decide (pot x ≤ pot (β x p)) && (p == 0 || decide (min (pot x + 1) 8 ≤ pot (β x p)))

/-- Below ⊥ the potential is at most `7` (the rank's height). -/
def topB : Bool := r38.all fun x => x == 36 || decide (pot x < 8)

/-- `fold (𝓛) ⊆ A₀ = {0, 1, 3, 6, 12}`, which is closed under `· ⬝ S` and reaches `12` in
four letters `S`, where it stays. -/
def inA0 (x : Nat) : Bool := x == 0 || x == 1 || x == 3 || x == 6 || x == 12
def langB : Bool :=
  (r38.all fun a => inA0 (β 1 a)) && ([0, 1, 3, 6, 12].all fun x => inA0 (β x 0) && it0 x 4 == 12)
    && β 12 0 == 12

/-- Blocks from which every one, two, three further letters reach ⊥ (computed by `#eval`,
then checked by `deadB`; only the inclusions checked there are used). -/
def dead1 : List Nat := [31, 36]
def dead2 : List Nat := [25, 27, 30, 31, 34, 36, 37]
def dead3 : List Nat :=
  [9, 11, 14, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37]

/-- Each listed level steps into the one below on every letter. -/
def deadB : Bool :=
  (dead1.all fun x => r38.all fun c => β x c == 36) &&
  (dead2.all fun x => r38.all fun c => decide (β x c ∈ dead1)) &&
  (dead3.all fun x => r38.all fun c => decide (β x c ∈ dead2))

/-- DEPTH-2 (a): after block `12`, a letter other than `0` lands in `dead3`. -/
def depthAnyB : Bool := r38.all fun p => p == 0 || decide (β 12 p ∈ dead3)

/-- DEPTH-2 (b): after block `12`, `e c c'` with `c, c' ∈ {S, e}` reaches ⊥. -/
def depthB : Bool := r38.all fun p => p == 0 ||
  [0, p].all fun c => [0, p].all fun c' => β (β (β 12 p) c) c' == 36

/-- `J₀ Sⁿ e` is never ⊥, so it has a head normal form. -/
def eAliveB : Bool := r38.all fun p => β 12 p != 36

/-- The note's `S_ed`: blocks `p ≠ 0` with `β (β 12 p) 0 ≠ 36` (`e S` survives). -/
def sedB : Bool :=
  (r38.filter fun p => p != 0 && β (β 12 p) 0 != 36) == [1, 2, 3, 4, 6, 7, 8, 12, 15, 16, 17, 26]

/-- The note's `S_ee`: blocks `p ≠ 0` with `β (β 12 p) p ≠ 36` (`e e` survives). -/
def seeB : Bool :=
  (r38.filter fun p => p != 0 && β (β 12 p) p != 36) == [1, 2, 4, 8, 17]

/-- Theorem EX: `fold (S⁵) = 12`, `β 12 1 = 30`, row `30` is constant `31`, row `31` is ⊥. -/
def exB : Bool :=
  it0 0 4 == 12 && β 12 1 == 30 && (r38.all fun c => β 30 c == 31) && (r38.all fun c => β 31 c == 36)

theorem dB_eq : dB = true := by decide +kernel
theorem potB_eq : potB = true := by decide +kernel
theorem topB_eq : topB = true := by decide +kernel
theorem langB_eq : langB = true := by decide +kernel
theorem deadB_eq : deadB = true := by decide +kernel
theorem depthAnyB_eq : depthAnyB = true := by decide +kernel
theorem depthB_eq : depthB = true := by decide +kernel
theorem eAliveB_eq : eAliveB = true := by decide +kernel
theorem sedB_eq : sedB = true := by decide +kernel
theorem seeB_eq : seeB = true := by decide +kernel
theorem exB_eq : exB = true := by decide +kernel

/-! ## Block 0 -/

/-- Block `0` is exactly `{S}`: a closed pure-S term other than `S` has a nonzero block. -/
theorem fold_ne_zero {t : Term} (ht : PureS t) (hne : t ≠ S) : fold t ≠ 0 :=
  fun h => hne (HnfSound.fold_eq_zero ht h)

/-! ## Basic facts about `appS`, `chainT`, `it0` -/

theorem appS_pure {t : Term} (ht : PureS t) : ∀ k, PureS (appS t k)
  | 0 => ht
  | k + 1 => .app (appS_pure ht k) .S

theorem pure_of_appS {t : Term} : ∀ {k}, PureS (appS t k) → PureS t
  | 0, h => h
  | _ + 1, h => pure_of_appS h.app_inv.1

theorem fold_appS (t : Term) : ∀ k, fold (appS t k) = it0 (fold t) k
  | 0 => rfl
  | k + 1 => by simp only [appS, fold, it0, fold_appS t k]

theorem it0_add (x j : Nat) : ∀ k, it0 x (j + k) = it0 (it0 x j) k
  | 0 => rfl
  | k + 1 => by
    show β (it0 x (j + k)) 0 = β (it0 (it0 x j) k) 0
    rw [it0_add x j k]

theorem getD_pure {bs : List Term} (h : ∀ b ∈ bs, PureS b) (i : Nat) :
    PureS (bs.getD i S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : bs[i]? with
  | none => exact .S
  | some b =>
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact h _ (List.getElem_mem hlt)

theorem chainT_pure {J : Term} {bs : List Term} (hJ : PureS J) (h : ∀ b ∈ bs, PureS b) :
    ∀ m, PureS (chainT J bs m)
  | 0 => hJ
  | m + 1 => .app (chainT_pure hJ h m) (getD_pure h _)

/-! ## Claim D -/

theorem it0_lt {x : Nat} (hx : x < 38) : ∀ k, it0 x k < 38
  | 0 => hx
  | k + 1 => β_lt (it0_lt hx k) (by decide)

/-- **Claim D** (`UNIV-P4-DEATH` §1.2): for closed pure-S `a ≠ S` and any closed pure-S
`b`, the term `S a b Sᴷ` has no head normal form for some `K ≤ 5`. -/
theorem D_fold {a b : Term} (ha : PureS a) (hb : PureS b) (hne : a ≠ S) :
    ∃ K ≤ 5, ¬ HasHnf (appS (S ⬝ a ⬝ b) K) := by
  have h := dB_eq
  simp only [dB, r38, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h (fold a) (fold_lt ha) with h0 | h
  · exact absurd h0 (fold_ne_zero ha hne)
  obtain ⟨K, hK, hbot⟩ := h (fold b) (fold_lt hb)
  refine ⟨K, by omega, no_hnf_of_bot (appS_pure (.app (.app .S ha) hb) K) ?_⟩
  rw [fold_appS]
  exact hbot

/-! ## LIVE-S -/

theorem pot_step {x p : Nat} (hx : x < 38) (hp : p < 38) :
    pot x ≤ pot (β x p) ∧ (p ≠ 0 → min (pot x + 1) 8 ≤ pot (β x p)) := by
  have h := potB_eq
  simp only [potB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h x hx p hp
  exact ⟨h1, fun hp0 => h2.resolve_left hp0⟩

theorem bot_of_pot {x : Nat} (hx : x < 38) (h : 8 ≤ pot x) : x = 36 := by
  have h' := topB_eq
  simp only [topB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h'
  exact (h' x hx).resolve_right (by omega)

section chain
variable {J : Term} {bs : List Term} (hJ : PureS J) (hbs : ∀ b ∈ bs, PureS b)
include hJ hbs

theorem chain_mono (a : Nat) : ∀ j, pot (fold (chainT J bs a)) ≤ pot (fold (chainT J bs (a + j)))
  | 0 => Nat.le_refl _
  | j + 1 => by
    refine Nat.le_trans (chain_mono a j) ?_
    show _ ≤ pot (β (fold (chainT J bs (a + j))) (fold (bs.getD ((a + j) % bs.length) S)))
    exact (pot_step (fold_lt (chainT_pure hJ hbs _)) (fold_lt (getD_pure hbs _))).1

theorem chain_strict {a i j : Nat} (hai : a ≤ i) (hij : i < a + j)
    (hi : fold (bs.getD (i % bs.length) S) ≠ 0) :
    min (pot (fold (chainT J bs a)) + 1) 8 ≤ pot (fold (chainT J bs (a + j))) := by
  obtain ⟨d, hd⟩ : ∃ d, i = a + d := ⟨i - a, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d', a + j = (i + 1) + d' := ⟨a + j - (i + 1), by omega⟩
  have h1 := chain_mono hJ hbs a d
  have h2 := (pot_step (fold_lt (chainT_pure hJ hbs i)) (fold_lt (getD_pure hbs _))).2 hi
  have h3 := chain_mono hJ hbs (i + 1) d'
  have e : fold (chainT J bs (i + 1)) =
      β (fold (chainT J bs i)) (fold (bs.getD (i % bs.length) S)) := rfl
  rw [← e] at h2
  rw [← hd] at h1
  rw [hd']
  omega

/-- **LIVE-S, fold form** (`UNIV-P4-DEATH` §1.3): if some cell of the period `bs` is not
`S`, then some prefix `J β₁ ⋯ β_K` of the cyclic chain with `K ≤ 8 · |bs|` has no head
normal form. -/
theorem liveS_fold (hne : ∃ b ∈ bs, b ≠ S) : ∃ K ≤ 8 * bs.length, ¬ HasHnf (chainT J bs K) := by
  obtain ⟨b, hb, hbS⟩ := hne
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hb
  have hletter : ∀ m, fold (bs.getD ((bs.length * m + i₀) % bs.length) S) ≠ 0 := by
    intro m
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi₀, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₀]
    exact fold_ne_zero (hbs _ hb) hbS
  have hper : ∀ m, min m 8 ≤ pot (fold (chainT J bs (bs.length * m))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := chain_strict hJ hbs (a := bs.length * m) (j := bs.length) (by omega)
        (by omega) (hletter m)
      rw [Nat.mul_succ]
      omega
  refine ⟨bs.length * 8, by omega, no_hnf_of_bot (chainT_pure hJ hbs _) ?_⟩
  exact bot_of_pot (fold_lt (chainT_pure hJ hbs _)) (by have := hper 8; omega)

end chain

/-! ## The language 𝓛 and DEPTH-2 -/

/-- `𝓛 = {S, S S} ∪ {S S A Sʲ}`: the pure-S heads of a live S-chain (LIVE-SYN). -/
inductive InL : Term → Prop
  | S : InL S
  | SS : InL (S ⬝ S)
  | SSA (A : Term) (j : Nat) : InL (appS (S ⬝ S ⬝ A) j)

theorem lang_facts :
    (∀ a, a < 38 → inA0 (β 1 a) = true) ∧ (∀ x, inA0 x = true → inA0 (β x 0) = true) ∧
      (∀ x, inA0 x = true → it0 x 4 = 12) ∧ β 12 0 = 12 := by
  have h := langB_eq
  simp only [langB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun x hx => ?_, fun x hx => ?_, h3⟩
  · simp only [inA0, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact h2.1.1
    · exact h2.2.1.1
    · exact h2.2.2.1.1
    · exact h2.2.2.2.1.1
    · exact h2.2.2.2.2.1
  · simp only [inA0, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact h2.1.2
    · exact h2.2.1.2
    · exact h2.2.2.1.2
    · exact h2.2.2.2.1.2
    · exact h2.2.2.2.2.2

theorem it0_A0 {x : Nat} (hx : inA0 x = true) : ∀ k, inA0 (it0 x k) = true
  | 0 => hx
  | k + 1 => lang_facts.2.1 _ (it0_A0 hx k)

theorem it0_twelve : ∀ k, it0 12 k = 12
  | 0 => rfl
  | k + 1 => by simp only [it0, it0_twelve k, lang_facts.2.2.2]

theorem fold_InL {J : Term} (hJ : PureS J) (h : InL J) : inA0 (fold J) = true := by
  cases h with
  | S => rfl
  | SS => rfl
  | SSA A j =>
    rw [fold_appS]
    apply it0_A0
    exact lang_facts.1 _ (fold_lt (pure_of_appS hJ).app_inv.2)

/-- `fold (J₀ Sⁿ) = 12` for `J₀ ∈ 𝓛` and `n ≥ 4` (`UNIV-P4-DEATH` §1.4). -/
theorem fold_InL_four {J : Term} (hJ : PureS J) (h : InL J) {n : Nat} (hn : 4 ≤ n) :
    fold (appS J n) = 12 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 4 + d := ⟨n - 4, by omega⟩
  rw [fold_appS, it0_add, lang_facts.2.2.1 _ (fold_InL hJ h), it0_twelve]

/-- **DEPTH-2 (a)**: after `J₀ Sⁿ` (`J₀ ∈ 𝓛`, `n ≥ 4`), a cell `c₁ ≠ S` and any three
cells give a term with no head normal form. -/
theorem depth2_any {J c₁ c₂ c₃ c₄ : Term} (hJ : PureS J) (hL : InL J) {n : Nat} (hn : 4 ≤ n)
    (h₁ : PureS c₁) (h₂ : PureS c₂) (h₃ : PureS c₃) (h₄ : PureS c₄) (hne : c₁ ≠ S) :
    ¬ HasHnf (appS J n ⬝ c₁ ⬝ c₂ ⬝ c₃ ⬝ c₄) := by
  apply no_hnf_of_bot (.app (.app (.app (.app (appS_pure hJ n) h₁) h₂) h₃) h₄)
  have h := depthAnyB_eq
  simp only [depthAnyB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  have hd := deadB_eq
  simp only [deadB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨⟨d1, d2⟩, d3⟩ := hd
  have h' := (h _ (fold_lt h₁)).resolve_left (fold_ne_zero h₁ hne)
  show β (β (β (β (fold (appS J n)) (fold c₁)) (fold c₂)) (fold c₃)) (fold c₄) = 36
  rw [fold_InL_four hJ hL hn]
  exact d1 _ (d2 _ (d3 _ h' _ (fold_lt h₂)) _ (fold_lt h₃)) _ (fold_lt h₄)

/-- **DEPTH-2 (b)**: after `J₀ Sⁿ` (`J₀ ∈ 𝓛`, `n ≥ 4`), for a cell `e ≠ S` and
`c, c' ∈ {S, e}`, the term `J₀ Sⁿ e c c'` has no head normal form. -/
theorem depth2 {J e c c' : Term} (hJ : PureS J) (hL : InL J) {n : Nat} (hn : 4 ≤ n)
    (he : PureS e) (hne : e ≠ S) (hc : c = S ∨ c = e) (hc' : c' = S ∨ c' = e) :
    ¬ HasHnf (appS J n ⬝ e ⬝ c ⬝ c') := by
  have pc : ∀ {x : Term}, x = S ∨ x = e → PureS x := by
    rintro x (rfl | rfl)
    · exact .S
    · exact he
  apply no_hnf_of_bot (.app (.app (.app (appS_pure hJ n) he) (pc hc)) (pc hc'))
  have h := depthB_eq
  simp only [depthB, r38, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨h00, h0p⟩, ⟨hp0, hpp⟩⟩ := (h _ (fold_lt he)).resolve_left (fold_ne_zero he hne)
  simp only [fold, fold_InL_four hJ hL hn]
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
  · exact h00
  · exact h0p
  · exact hp0
  · exact hpp

/-- **DEPTH-2 (c)**: after `J₀ Sⁿ` (`J₀ ∈ 𝓛`, `n ≥ 4`), the term `J₀ Sⁿ e c` has no head
normal form exactly when `β (β 12 (fold e)) (fold c) = 36`.  The "if" direction is
`no_hnf_of_bot`; the "only if" direction uses soundness of the fold (`HnfSound.sound`). -/
theorem depth2_iff {J e c : Term} (hJ : PureS J) (hL : InL J) {n : Nat} (hn : 4 ≤ n)
    (he : PureS e) (hc : PureS c) :
    ¬ HasHnf (appS J n ⬝ e ⬝ c) ↔ β (β 12 (fold e)) (fold c) = 36 := by
  have ht : PureS (appS J n ⬝ e ⬝ c) := .app (.app (appS_pure hJ n) he) hc
  have hf : fold (appS J n ⬝ e ⬝ c) = β (β 12 (fold e)) (fold c) := by
    simp only [fold, fold_InL_four hJ hL hn]
  constructor
  · intro h
    rw [← hf]
    exact Decidable.byContradiction fun hb => h (HnfSound.sound _ ht hb)
  · intro h
    exact no_hnf_of_bot ht (hf.trans h)

/-- `J₀ Sⁿ e` (`J₀ ∈ 𝓛`, `n ≥ 4`) is never ⊥, so it has a head normal form (soundness). -/
theorem depth2_one {J e : Term} (hJ : PureS J) (hL : InL J) {n : Nat} (hn : 4 ≤ n)
    (he : PureS e) : HasHnf (appS J n ⬝ e) := by
  apply HnfSound.sound _ (.app (appS_pure hJ n) he)
  have h := eAliveB_eq
  simp only [eAliveB, r38, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  simp only [fold, fold_InL_four hJ hL hn]
  exact h _ (fold_lt he)

/-- The note's survivor sets: for a block `p ≠ 0` of `e`, `J₀ Sⁿ e S` is not ⊥ exactly
when `p ∈ S_ed`, and `J₀ Sⁿ e e` is not ⊥ exactly when `p ∈ S_ee`. -/
theorem survivors :
    (r38.filter fun p => p != 0 && β (β 12 p) 0 != 36) = [1, 2, 3, 4, 6, 7, 8, 12, 15, 16, 17, 26] ∧
    (r38.filter fun p => p != 0 && β (β 12 p) p != 36) = [1, 2, 4, 8, 17] :=
  ⟨beq_iff_eq.mp sedB_eq, beq_iff_eq.mp seeB_eq⟩

/-! ## Theorem EX -/

/-- **Theorem EX** (`UNIV-P4-DEATH` §3.3): with `Sⁿ` the left spine of `n` leaves `S`
(`appS S (n - 1)`) and `e = S S`, the term `Sⁿ e c₂ c₃` has no head normal form for all
`n ≥ 5` and all closed pure-S `c₂`, `c₃`. -/
theorem ex_drain {c₂ c₃ : Term} (h₂ : PureS c₂) (h₃ : PureS c₃) {n : Nat} (hn : 5 ≤ n) :
    ¬ HasHnf (appS S (n - 1) ⬝ (S ⬝ S) ⬝ c₂ ⬝ c₃) := by
  apply no_hnf_of_bot (.app (.app (.app (appS_pure .S _) (.app .S .S)) h₂) h₃)
  have h := exB_eq
  simp only [exB, r38, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h4, h1⟩, h30⟩, h31⟩ := h
  obtain ⟨d, hd⟩ : ∃ d, n - 1 = 4 + d := ⟨n - 5, by omega⟩
  have hS : fold (appS S (n - 1)) = 12 := by
    rw [fold_appS, hd, it0_add]
    show it0 (it0 0 4) d = 12
    rw [h4, it0_twelve]
  have hSS : fold (S ⬝ S) = 1 := by decide
  show β (β (β (fold (appS S (n - 1))) (fold (S ⬝ S))) (fold c₂)) (fold c₃) = 36
  rw [hS, hSS, h1, h30 _ (fold_lt h₂)]
  exact h31 _ (fold_lt h₃)

end HnfDeath
