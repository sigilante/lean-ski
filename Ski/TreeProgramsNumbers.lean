import Ski.TreeReductionMuRec

/-!
# Programs and Numbers in Tree Calculus: Curried Simulations in Both Directions

Building on `Ski/TreeTheorem77.lean`, which has the strict compiler `compileMuStrict`
(`MuRec` → programs, arguments passed as one list), and on `Ski/TreeReductionMuRec.lean`, which
has the evaluator `evalTreeMu` on the numbers `encTree t`, the extraction `decompileTree`, and the
two recoding programs of `p125`, this module adds:

## Part 1 — Occurrences of `mu`
- `mus` counts the constructor `MuRec.mu` in a term. `isNormMu`, `treedevMu`, `treedevIterMu`,
  `encChainMu`, `constMu c` and `encListFromMu i len` contain none; `evalTreeMu` and `decChainMu`
  contain one each; `decompileTree p k` contains two (`mus_*`).

## Part 2 — `isNormMu` and `evalTreeMu` as Equivalences
- `isNormMu_iff`: `MuEval isNormMu [encTree t] 0 ↔ TreeNorm t`.
- `evalTreeMu_defined_iff`: `(∃ v, MuEval evalTreeMu [encTree t] v) ↔ TreeWN t`.

## Part 3 — `decompileTree` at a Non-Numeral Result and at Other Lengths
- `pBad_facts`: the program `K_t ▲ (Δ ▲ Δ ▲ Δ)` has a normal form on every list of numerals, and
  `decompileTree` of it has no value on any list of the stated length.
- `decompile_any`: `decompileTree p k` at a list of any length (entries `0, …, k-1`, padded by `0`).
- `back_fn`, `back_tree`: compiling after extracting, and extracting after compiling.

## Part 4 — A Universal `MuRec` Term at Each Arity
- `universal` (the existence of such a term is Kleene's enumeration theorem; here `u` runs the
  tree evaluator).

## Part 5 — Arguments One at a Time, and the Two Simulations
- `sim_numbers`: every `MuRec` term, at every arity `k + 1`, is given by a program applied to
  `k + 1` chain numerals one after another. `arity0`: the normal-form half fails at arity `0`.
- `sim_trees`: for every tree `p` and arity `k`, a `MuRec` term that, on the numbers of `k` trees,
  has the value `w` exactly when `p` applied to those trees reduces to a normal form numbered `w`.
- `programs_numbers_equivalence`: the two simulations, injectivity of the two encodings, and the
  two recodings, each with a left inverse, in one statement.
- `arity0_value`, `arity0_nn`: what `arity0` leaves possible at arity `0`.

## Part 6 — Why the Arity Is Fixed When a Program Is Given
- `no_length`: no `MuRec` term gives the length of every list.
- `arity_needed`: one program gives the length of every list of numerals, so no single `MuRec`
  term agrees with it at all lengths.

## Part 7 — Jay and Vergara's Definitions, Written Out
- `JVModel`, `jvRecModel`, `jvNormModel`, `JVSimAt`, `JVCompInv`: their model of computability,
  the recursive and normal models, the simulation condition and computable recodings (pp. 141–143).
- `jay_vergara_equivalence_trees`: derived from `programs_numbers_equivalence`; numbers into
  programs at arities `k + 1`. `jv_sim_num_zero`: arity `0`, under the hypothesis that every
  `MuRec` term either has a value at `[]` or has none.

## Credits
Tree calculus, its programs (normal forms), bracket abstraction (p. 41) and the remark that
`[z](M N z)` is always a program (p. 45), which is what `prog` uses, the
assertion that tree calculus supports an invertible function from programs to numbers (p. 125), and
the definability of the μ-recursive functions in tree calculus (p. 48; Coq
`Extensional_Programs.v`, `rf_to_tree`) are Barry Jay's: *Reflective Programs in Tree Calculus*
(2021) and `https://github.com/barry-jay-personal/tree-calculus`. Theorem 77 of Appendix A of that
book (p. 148) is Barry Jay and Jose Vergara's, and is stated there for the SF-calculus; the notions
of simulation and recoding used in Parts 5 and 7 are taken from there (pp. 142–143; their
definition of model, p. 141, is credited there to Boker and Dershowitz). That iterated complete
development reaches every normal form is standard.

Everything here is constructive and uses no axiom beyond `propext` and `Quot.sound`.
-/

set_option autoImplicit false

namespace TreeProgramsNumbers

open TreeCalc TreeIntensional TreeDynamics TreeComputability IntensionalCodeDiagonal
open TreeRepresentability TreeTheorem77 TreeReductionMuRec

/-! ## Part 1: Occurrences of `mu` -/

section MuCounts

mutual
  /-- The number of occurrences of the constructor `MuRec.mu` in a `MuRec` term. -/
  def mus : MuRec → Nat
    | .zero => 0 | .succ => 0 | .proj _ => 0
    | .comp f gs => mus f + musL gs
    | .primRec b s => mus b + mus s
    | .mu f => mus f + 1
  /-- The number of occurrences of the constructor `MuRec.mu` in a list of `MuRec` terms. -/
  def musL : List MuRec → Nat
    | [] => 0
    | g :: gs => mus g + musL gs
end

/-- `isNormMu` contains no `mu`. -/
theorem mus_isNorm : mus isNormMu = 0 := by decide +kernel

/-- `treedevMu` contains no `mu`. -/
theorem mus_dev : mus treedevMu = 0 := by decide +kernel

/-- `treedevIterMu` contains no `mu`. -/
theorem mus_devIter : mus treedevIterMu = 0 := by decide +kernel

/-- `encChainMu` contains no `mu`. -/
theorem mus_encChain : mus encChainMu = 0 := by decide +kernel

/-- `evalTreeMu` contains one `mu`. -/
theorem mus_eval : mus evalTreeMu = 1 := by decide +kernel

/-- `decChainMu` contains one `mu`. -/
theorem mus_decChain : mus decChainMu = 1 := by decide +kernel

/-- `constMu c` contains no `mu`, for every `c`. -/
theorem mus_const : ∀ c, mus (constMu c) = 0
  | 0 => rfl
  | c + 1 => by simp [constMu, comp1, mus, musL, mus_const c]

/-- `encListFromMu i len` contains no `mu`, for every `len` and `i`. -/
theorem mus_encList : ∀ len i, mus (encListFromMu i len) = 0
  | 0, i => by simp [encListFromMu, mus]
  | len + 1, i => by
    have h1 := mus_encChain
    have h2 : mus pairMu = 0 := by decide +kernel
    simp [encListFromMu, comp1, comp2, mus, musL, h1, h2, mus_encList len (i+1)]

/-- `decompileTree p k` contains two `mu`, for every tree `p` and every `k`. -/
theorem mus_decompile (p : TreeTerm) (k : Nat) : mus (decompileTree p k) = 2 := by
  have h2 : mus pairMu = 0 := by decide +kernel
  have h3 := mus_eval
  have h4 := mus_decChain
  simp [decompileTree, comp1, comp2, mus, musL, h2, h3, h4, mus_const, mus_encList]

end MuCounts

/-! ## Part 2: `isNormMu` and `evalTreeMu` as Equivalences -/

section Equivalences

/-- `isNormMu` has the value `0` at the number of a tree `t` exactly when `t` is a normal form. -/
theorem isNormMu_iff (t : TreeTerm) : MuEval isNormMu [encTree t] 0 ↔ TreeNorm t := by
  have h := isNormMu_spec t []
  rw [← isNormB_iff]
  constructor
  · intro h0
    have := muEval_det h h0
    cases hb : isNormB t with
    | true => rfl
    | false => simp [hb] at this
  · intro hb; simpa [hb] using h

/-- `evalTreeMu` has a value at the number of a tree `t` exactly when `t` has a normal form. -/
theorem evalTreeMu_defined_iff (t : TreeTerm) :
    (∃ v, MuEval evalTreeMu [encTree t] v) ↔ TreeWN t := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨M, h1, h2, _⟩ := (evalTreeMu_iff_exists t v).mp h
    exact ⟨M, h1, h2⟩
  · rintro ⟨M, h1, h2⟩
    exact ⟨_, (evalTreeMu_iff_exists t _).mpr ⟨M, h1, h2, rfl⟩⟩

end Equivalences

/-! ## Part 3: `decompileTree` at a Non-Numeral Result and at Other Lengths -/

section Decompile

/-- A program that sends every argument to `Δ ▲ Δ ▲ Δ`, a normal form that is not a chain
numeral. -/
def pBad : TreeTerm := K_t ▲ (Δ ▲ Δ ▲ Δ)

/-- `pBad` is a normal form; applied to the list of the numerals of any `xs` it has a normal form;
and for every `k`, `decompileTree pBad k` has no value at any `xs` of length `k`. -/
theorem pBad_facts : TreeNorm pBad ∧ (∀ xs : List Nat, TreeWN (pBad ▲ listT (xs.map scottT))) ∧
    (∀ (k : Nat) (xs : List Nat) (v : Nat), xs.length = k →
      ¬ MuEval (decompileTree pBad k) xs v) := by
  have hs : ∀ z, TreeSteps (pBad ▲ z) (Δ ▲ Δ ▲ Δ) := fun z => .single (.leaf _ z)
  have hn : TreeNorm (Δ ▲ Δ ▲ Δ) := .fork .leaf .leaf
  refine ⟨.fork .leaf hn, fun xs => ⟨_, hs _, hn⟩, fun k xs v hl h => ?_⟩
  have hc := (decompileTree_iff pBad k xs v hl).mp h
  have he : Δ ▲ Δ ▲ Δ = scottT v :=
    treeConv_normal_eq hn (scottT_norm v) ((treeConv_of_steps (hs _)).symm.trans hc)
  cases v with
  | zero => cases he
  | succ v => simp [scottT] at he

/-- `pad xs i len` is the list of the `len` entries of `xs` at positions `i, …, i + len - 1`,
with `0` at the positions where `xs` has no entry. -/
def pad (xs : List Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, len + 1 => xs.getD i 0 :: pad xs (i + 1) len

/-- At a list `xs` of any length, `encListFromMu i len` has as value the number of the list of
the numerals of `pad xs i len`. -/
theorem encList_any (xs : List Nat) : ∀ len i,
    MuEval (encListFromMu i len) xs (encTree (listT ((pad xs i len).map scottT))) := by
  intro len
  induction len with
  | zero => intro i; exact .zero xs
  | succ len ih =>
    intro i
    exact muEval_comp2 (muEval_comp2 (.zero xs) (muEval_comp1 (.proj i xs) (encChainMu_spec _ []))
      (pairMu_spec 0 (encTree (scottT (xs.getD i 0))) [])) (ih (i+1))
      (pairMu_spec (2 ^ 0 * (2 * encTree (scottT (xs.getD i 0)) + 1)) _ [])

/-- `pad xs i len` has length `len`. -/
theorem pad_length (xs : List Nat) : ∀ len i, (pad xs i len).length = len
  | 0, _ => rfl
  | len+1, i => by simp [pad, pad_length xs len (i+1)]

/-- At a list `xs` of any length, `decompileTree p k` has the value `v` exactly when `p`, applied
to the list of the numerals of `pad xs 0 k`, is convertible to the numeral of `v`. -/
theorem decompile_any (p : TreeTerm) (k : Nat) (xs : List Nat) (v : Nat) :
    MuEval (decompileTree p k) xs v ↔
      TreeConv (p ▲ listT ((pad xs 0 k).map scottT)) (scottT v) := by
  have happ : MuEval (comp2 pairMu (constMu (encTree p)) (encListFromMu 0 k)) xs
      (encTree (p ▲ listT ((pad xs 0 k).map scottT))) :=
    muEval_comp2 (constMu_spec _ xs) (encList_any xs k 0) (pairMu_spec _ _ [])
  constructor
  · intro hev
    cases hev with
    | comp hgs hdec => cases hgs with | cons heval hnil => cases hnil; cases heval with
      | comp hgs2 hrun => cases hgs2 with | cons h2 hnil2 =>
        cases hnil2
        have := muEval_det happ h2
        subst this
        rw [← (decChainMu_iff _ v).mp hdec] at hrun
        exact (evalTreeMu_iff _ _ (scottT_norm v)).mp hrun
  · intro hc
    exact muEval_comp1 (muEval_comp1 happ ((evalTreeMu_iff _ _ (scottT_norm v)).mpr hc))
      ((decChainMu_iff _ v).mpr rfl)

/-- For `xs` of length `k`, the term extracted at arity `k` from the program compiled from `f`
has the value `v` at `xs` exactly when `f` has. -/
theorem back_fn (f : MuRec) (k : Nat) (xs : List Nat) (v : Nat) (h : xs.length = k) :
    MuEval (decompileTree (compileMuStrict f) k) xs v ↔ MuEval f xs v :=
  (decompileTree_iff _ k xs v h).trans (compileMuStrict_iff f xs v)

/-- For `xs` of length `k`, the program compiled from the term extracted from a tree `p` at arity
`k`, applied to the list of the numerals of `xs`, is convertible to the numeral of `v` exactly when
`p` applied to that list is. -/
theorem back_tree (p : TreeTerm) (k : Nat) (xs : List Nat) (v : Nat) (h : xs.length = k) :
    TreeConv (compileMuStrict (decompileTree p k) ▲ listT (xs.map scottT)) (scottT v) ↔
      TreeConv (p ▲ listT (xs.map scottT)) (scottT v) :=
  (compileMuStrict_iff _ xs v).trans (decompileTree_iff p k xs v h)

end Decompile

/-! ## Part 4: A Universal `MuRec` Term at Each Arity -/

section Universal

/-- `univ k` reads its argument at position `0` as the number of a tree `p`, applies `p` to the
list of the numerals of the next `k` arguments, evaluates, and decodes a chain numeral. -/
def univ (k : Nat) : MuRec :=
  comp1 decChainMu (comp1 evalTreeMu (comp2 pairMu (.proj 0) (encListFromMu 1 k)))

/-- For every tree `p` and every `xs` of length `k`, `univ k` has the value `v` at
`encTree p :: xs` exactly when `p`, applied to the list of the numerals of `xs`, is convertible to
the numeral of `v`. -/
theorem univ_spec (k : Nat) (p : TreeTerm) (xs : List Nat) (v : Nat) (hlen : xs.length = k) :
    MuEval (univ k) (encTree p :: xs) v ↔ TreeConv (p ▲ listT (xs.map scottT)) (scottT v) := by
  have hl : MuEval (encListFromMu 1 k) (encTree p :: xs) (encTree (listT (xs.map scottT))) := by
    have h := encListFromMu_spec k 1 (encTree p :: xs) (by simp; omega)
    simpa using h
  have happ : MuEval (comp2 pairMu (.proj 0) (encListFromMu 1 k)) (encTree p :: xs)
      (encTree (p ▲ listT (xs.map scottT))) :=
    muEval_comp2 (.proj 0 _) hl (pairMu_spec _ _ [])
  constructor
  · intro hev
    cases hev with
    | comp hgs hdec => cases hgs with | cons heval hnil => cases hnil; cases heval with
      | comp hgs2 hrun => cases hgs2 with | cons h2 hnil2 =>
        cases hnil2
        have := muEval_det happ h2
        subst this
        rw [← (decChainMu_iff _ v).mp hdec] at hrun
        exact (evalTreeMu_iff _ _ (scottT_norm v)).mp hrun
  · intro hc
    exact muEval_comp1 (muEval_comp1 happ ((evalTreeMu_iff _ _ (scottT_norm v)).mpr hc))
      ((decChainMu_iff _ v).mpr rfl)

/-- For each `k` there is a `MuRec` term `u` such that for every `MuRec` term `f` there is a
number `e` with: for all `xs` of length `k` and all `v`, `u` has the value `v` at `e :: xs`
exactly when `f` has the value `v` at `xs`. (In the proof, `u` is `univ k` and `e` is the number
of `compileMuStrict f`.) -/
theorem universal (k : Nat) : ∃ u : MuRec, ∀ f : MuRec, ∃ e : Nat, ∀ xs v, xs.length = k →
    (MuEval u (e :: xs) v ↔ MuEval f xs v) :=
  ⟨univ k, fun f => ⟨encTree (compileMuStrict f), fun xs v h =>
    (univ_spec k _ xs v h).trans (compileMuStrict_iff f xs v)⟩⟩

end Universal

/-! ## Part 5: Arguments One at a Time, and the Two Simulations (Jay and Vergara, pp. 142–143) -/

section Simulations

/-- `apps t [x₁, …, xₙ] = t ▲ x₁ ▲ … ▲ xₙ`. -/
def apps : TreeTerm → List TreeTerm → TreeTerm
  | t, [] => t
  | t, x :: xs => apps (t ▲ x) xs

/-- Reduction of the head carries over to `apps`. -/
theorem apps_steps {t u : TreeTerm} (h : TreeSteps t u) :
    ∀ xs, TreeSteps (apps t xs) (apps u xs) := by
  intro xs
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (TreeSteps.appL x h)

/-- `curT k ▲ q` takes `k` arguments one at a time and passes them to `q` as one list
(`curT_steps`). -/
def curT : Nat → TreeTerm
  | 0 => cNorm I_t Δ
  | k + 1 => B_t ▲ (B_t ▲ curT k) ▲ (cNorm (B_t ▲ B_t ▲ B_t) Δ)

/-- For every list `xs` of trees and every tree `q`:
`curT xs.length ▲ q ▲ x₁ ▲ … ▲ xₙ` reduces to `q ▲ listT xs`. -/
theorem curT_steps : ∀ (xs : List TreeTerm) (q : TreeTerm),
    TreeSteps (apps (curT xs.length ▲ q) xs) (q ▲ listT xs) := by
  intro xs
  induction xs with
  | nil => intro q; exact (cNorm_steps I_t Δ q).trans (TreeSteps.appL Δ (I_t_steps q))
  | cons x xs ih =>
    intro q
    have h1 : TreeSteps (curT (xs.length + 1) ▲ q ▲ x)
        (curT xs.length ▲ (B_t ▲ (B_t ▲ q) ▲ Δ ▲ x)) := by
      refine (TreeSteps.appL x
        (B_t_steps (B_t ▲ curT xs.length) (cNorm (B_t ▲ B_t ▲ B_t) Δ) q)).trans ?_
      refine (B_t_steps (curT xs.length) (cNorm (B_t ▲ B_t ▲ B_t) Δ ▲ q) x).trans ?_
      exact TreeSteps.appR _
        (TreeSteps.appL x ((cNorm_steps _ Δ q).trans (TreeSteps.appL Δ (B_t_steps B_t B_t q))))
    refine (apps_steps h1 xs).trans ((ih _).trans ?_)
    exact (TreeSteps.appL _ (B_t_steps (B_t ▲ q) Δ x)).trans (B_t_steps q (Δ ▲ x) (listT xs))

/-- The program `prog (curT k ▲ compileMuStrict f)`: the strict compilation of `f`, taking `k`
arguments one at a time. -/
def curProg (k : Nat) (f : MuRec) : TreeTerm := prog (curT k ▲ compileMuStrict f)

/-- `curProg (xs.length + 1) f`, applied to the numerals of `n :: xs` one at a time, reduces to
`compileMuStrict f` applied to the list of those numerals. -/
theorem curProg_steps (f : MuRec) (n : Nat) (xs : List Nat) :
    TreeSteps (apps (curProg (xs.length + 1) f) ((n :: xs).map scottT))
      (compileMuStrict f ▲ listT ((n :: xs).map scottT)) := by
  have h := curT_steps ((n :: xs).map scottT) (compileMuStrict f)
  have hl : ((n :: xs).map scottT).length = xs.length + 1 := List.length_map scottT
  rw [hl] at h
  exact (apps_steps (prog_steps _ (scottT n)) (xs.map scottT)).trans h

/-- **Numbers into programs, arguments one at a time (`sim_numbers`)**: for every `MuRec` term `f`
and every `k`, the tree `curProg (k+1) f` is a normal form, and for every list `xs` of `k + 1`
numbers:
1. for every `v`, `curProg (k+1) f` applied to the chain numerals of `xs` one at a time reduces to
   the numeral of `v` exactly when `f` has the value `v` at `xs`;
2. that application has a normal form exactly when `f` has a value at `xs`.

Arity `0` is not covered; `arity0` shows that part 2 fails there. -/
theorem sim_numbers (f : MuRec) (k : Nat) :
    TreeNorm (curProg (k+1) f) ∧ ∀ xs : List Nat, xs.length = k + 1 →
      (∀ v, TreeSteps (apps (curProg (k+1) f) (xs.map scottT)) (scottT v) ↔ MuEval f xs v) ∧
      (TreeWN (apps (curProg (k+1) f) (xs.map scottT)) ↔ ∃ v, MuEval f xs v) := by
  refine ⟨prog_norm _, fun xs h => ?_⟩
  cases xs with
  | nil => cases h
  | cons n xs =>
    have hk : xs.length = k := Nat.succ.inj h
    subst hk
    have hs := curProg_steps f n xs
    exact ⟨fun v => ⟨fun h' => (compileMuStrict_iff f _ v).mp
        ((treeConv_of_steps hs).symm.trans (treeConv_of_steps h')),
      fun h' => hs.trans (compileMuStrict_sound h')⟩,
      (treeWN_conv_invariant (treeConv_of_steps hs)).trans (wn_iff_defined f _)⟩

/-- `appsFrom acc i len` applies (on numbers, by `pairMu`) the tree computed by `acc` to the
arguments at positions `i, …, i + len - 1`, one after another. -/
def appsFrom : MuRec → Nat → Nat → MuRec
  | acc, _, 0 => acc
  | acc, i, len + 1 => appsFrom (comp2 pairMu acc (.proj i)) (i+1) len

/-- If `ts` has length `i + len` and `acc` has the value `encTree t` at the numbers of `ts`, then
`appsFrom acc i len` has there the value `encTree (apps t (ts.drop i))`. -/
theorem appsFrom_spec (ts : List TreeTerm) : ∀ (len i : Nat) (acc : MuRec) (t : TreeTerm),
    ts.length = i + len → MuEval acc (ts.map encTree) (encTree t) →
    MuEval (appsFrom acc i len) (ts.map encTree) (encTree (apps t (ts.drop i))) := by
  intro len
  induction len with
  | zero =>
    intro i acc t hl h
    rw [List.drop_eq_nil_of_le (by omega)]; exact h
  | succ len ih =>
    intro i acc t hl h
    have hlt : i < ts.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    have hp : (ts.map encTree).getD i 0 = encTree ts[i] := by
      simp [List.getD, List.getElem?_eq_getElem hlt]
    have h2 : MuEval (comp2 pairMu acc (.proj i)) (ts.map encTree) (encTree (t ▲ ts[i])) :=
      muEval_comp2 h (hp ▸ .proj i (ts.map encTree)) (pairMu_spec _ _ [])
    exact ih (i+1) _ _ (by omega) h2

/-- `simTree p k`: from the numbers of `k` trees, the number of `p` applied to them one at a time,
then `evalTreeMu`. -/
def simTree (p : TreeTerm) (k : Nat) : MuRec :=
  comp1 evalTreeMu (appsFrom (constMu (encTree p)) 0 k)

/-- **Trees into numbers (`sim_trees`)**: for every tree `p`, every `k`, every list `ts` of `k`
trees and every number `w`: `simTree p k` has the value `w` at the numbers `encTree` of `ts`
exactly when `p` applied to `ts` one at a time reduces to some normal form `M` with
`encTree M = w`. Here `p` and the members of `ts` are arbitrary trees, not only normal forms. -/
theorem sim_trees (p : TreeTerm) (k : Nat) (ts : List TreeTerm) (h : ts.length = k) (w : Nat) :
    MuEval (simTree p k) (ts.map encTree) w ↔
      ∃ M, TreeSteps (apps p ts) M ∧ TreeNorm M ∧ encTree M = w := by
  have ha := appsFrom_spec ts k 0 (constMu (encTree p)) p (by omega) (constMu_spec _ _)
  simp only [List.drop_zero] at ha
  rw [← evalTreeMu_iff_exists]
  constructor
  · intro hev
    cases hev with
    | comp hgs hrun => cases hgs with | cons h2 hnil =>
      cases hnil
      have := muEval_det ha h2
      subst this; exact hrun
  · intro hev; exact muEval_comp1 ha hev

/-- For every tree `p`, every `k` and every list `ts` of `k` trees: `simTree p k` has a value at
the numbers of `ts` exactly when `p` applied to `ts` one at a time has a normal form. So it has no
value there exactly when there is no normal form. -/
theorem sim_trees_defined_iff (p : TreeTerm) (k : Nat) (ts : List TreeTerm) (h : ts.length = k) :
    (∃ w, MuEval (simTree p k) (ts.map encTree) w) ↔ TreeWN (apps p ts) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨M, h1, h2, _⟩ := (sim_trees p k ts h w).mp hw
    exact ⟨M, h1, h2⟩
  · rintro ⟨M, h1, h2⟩
    exact ⟨_, (sim_trees p k ts h _).mpr ⟨M, h1, h2, rfl⟩⟩

/-- **Programs and numbers (`programs_numbers_equivalence`)**: an analogue, for tree calculus, of
the statement Barry Jay and Jose Vergara give for the SF-calculus as Theorem 77 of Appendix A of
Jay's book *Reflective Programs in Tree Calculus* (p. 148), with their definitions unfolded as
follows. The statement is for this repository's own inductive definition `MuRec` of the
μ-recursive functions (with its evaluation relation `MuEval`) and for the numbering `encTree`,
which numbers all trees, not only programs (normal forms).

1. The chain numerals `scottT n` are normal forms, `scottT : Nat → TreeTerm` is injective, and
   `encTree : TreeTerm → Nat` is injective.
2. For every `MuRec` term `f` and every `k` there is a normal form `p` such that for every list
   `xs` of `k + 1` numbers: for every `v`, `p` applied to the numerals of `xs` one at a time
   reduces to the numeral of `v` exactly when `f` has the value `v` at `xs`; and that application
   has a normal form exactly when `f` has a value at `xs`.
3. For every tree `p` and every `k` there is a `MuRec` term `f` such that for every list `ts` of
   `k` trees and every `w`: `f` has the value `w` at the numbers of `ts` exactly when `p` applied
   to `ts` one at a time reduces to some normal form `M` with `encTree M = w`.
4. There are `MuRec` terms `r` and `s` such that for every `n`, `r` has the value
   `encTree (scottT n)` at `[n]`, and `s` has the value `n` at `[encTree (scottT n)]`.
5. There are normal forms `a` and `b` such that for every normal form `p`, `a ▲ p` reduces to
   `scottT (encTree p)`, and `b ▲ scottT (encTree p)` reduces to `p`.

This statement does not use Lean definitions of "model", "simulation" or "recoding" (Part 7 has
them); that clauses 1–5 unfold Jay and Vergara's definitions (pp. 141–143) is a reading made by
hand. Differences from their text: their
simulations are required to agree only where the simulated function is defined, while clauses 2
and 3 are equivalences; clause 3 is for all trees, not only normal forms; clause 2 is for arities
`k + 1` only (see `arity0`); and the inverses in clauses 4 and 5 are specified only at the values
of the recodings. Their informal requirement that encodings be effectively calculable is not
stated. `jay_vergara_equivalence_trees` derives from this theorem a statement in which their
definitions are written out in Lean. -/
theorem programs_numbers_equivalence :
    -- 1. the numerals are normal forms, and the two encodings are injective
    (∀ n, TreeNorm (scottT n)) ∧
    (∀ m n, scottT m = scottT n → m = n) ∧ (∀ t u, encTree t = encTree u → t = u) ∧
    -- 2. numbers into programs, at every arity `k + 1`
    (∀ (f : MuRec) (k : Nat), ∃ p, TreeNorm p ∧ ∀ xs : List Nat, xs.length = k + 1 →
      (∀ v, TreeSteps (apps p (xs.map scottT)) (scottT v) ↔ MuEval f xs v) ∧
      (TreeWN (apps p (xs.map scottT)) ↔ ∃ v, MuEval f xs v)) ∧
    -- 3. trees into numbers, at every arity `k`
    (∀ (p : TreeTerm) (k : Nat), ∃ f, ∀ ts : List TreeTerm, ts.length = k → ∀ w,
      (MuEval f (ts.map encTree) w ↔
        ∃ M, TreeSteps (apps p ts) M ∧ TreeNorm M ∧ encTree M = w)) ∧
    -- 4. the recoding of numbers and a left inverse, as `MuRec` terms
    (∃ r s : MuRec, (∀ n, MuEval r [n] (encTree (scottT n))) ∧
      ∀ n, MuEval s [encTree (scottT n)] n) ∧
    -- 5. the recoding of normal forms and a left inverse, as normal forms
    (∃ a b, TreeNorm a ∧ TreeNorm b ∧
      (∀ p, TreeNorm p → TreeSteps (a ▲ p) (scottT (encTree p))) ∧
      ∀ p, TreeNorm p → TreeSteps (b ▲ scottT (encTree p)) p) :=
  ⟨scottT_norm, fun _ _ h => scottT_conv_inj (h ▸ .refl _), fun _ _ h => encTree_inj h,
   fun f k => ⟨_, sim_numbers f k⟩, fun p k => ⟨simTree p k, fun ts h w => sim_trees p k ts h w⟩,
   ⟨encChainMu, decChainMu, fun n => encChainMu_spec n [], fun n => (decChainMu_iff _ n).mpr rfl⟩,
   ⟨progToNatP, natToProgP, p125.1, p125.2.1, p125.2.2.1, p125.2.2.2.1⟩⟩

/-- There is a `MuRec` term `f` for which no normal form `p` satisfies: `p` (applied to no
arguments) has a normal form exactly when `f` has a value at `[]`. A normal form has a normal
form, and `f` (in the proof, `succ`) has no value at `[]`; so the second half of clause 2 of
`programs_numbers_equivalence` (normal form exactly when defined) fails at arity `0`. This says
nothing against the first half at arity `0` (see `arity0_value`). -/
theorem arity0 :
    ∃ f : MuRec, ¬ ∃ p, TreeNorm p ∧ (TreeWN (apps p []) ↔ ∃ v, MuEval f [] v) := by
  refine ⟨.succ, ?_⟩
  rintro ⟨p, hp, h⟩
  obtain ⟨v, hv⟩ := h.mp ⟨p, .refl _, hp⟩
  cases hv

/-- At arity `0` the value half of clause 2 can be met, given a decision of whether `f` has a
value at `[]`: for every `MuRec` term `f` such that `f` has a value at `[]` or has none, there is
a normal form `p` such that for every `v`, `p` (applied to no arguments) reduces to the numeral of
`v` exactly when `f` has the value `v` at `[]`. (In the proof, `p` is that numeral in the one case
and `Δ ▲ Δ ▲ Δ` in the other.) -/
theorem arity0_value (f : MuRec) (hd : (∃ v, MuEval f [] v) ∨ ¬ ∃ v, MuEval f [] v) :
    ∃ p, TreeNorm p ∧ ∀ v, (TreeSteps (apps p []) (scottT v) ↔ MuEval f [] v) := by
  rcases hd with ⟨v, hv⟩ | h
  · refine ⟨scottT v, scottT_norm v, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact scottT_conv_inj (treeConv_of_steps h) ▸ hv
    · exact muEval_det hv h ▸ .refl _
  · refine ⟨Δ ▲ Δ ▲ Δ, .fork .leaf .leaf, fun w => ⟨fun hs => ?_, fun hw => absurd ⟨w, hw⟩ h⟩⟩
    have he := treeConv_normal_eq (.fork .leaf .leaf) (scottT_norm w) (treeConv_of_steps hs)
    cases w with
    | zero => cases he
    | succ w => simp [scottT] at he

/-- For every `MuRec` term `f`, it is not refutable that some normal form `p` has: for every `v`,
`p` (applied to no arguments) reduces to the numeral of `v` exactly when `f` has the value `v` at
`[]`. -/
theorem arity0_nn (f : MuRec) :
    ¬¬ ∃ p, TreeNorm p ∧ ∀ v, (TreeSteps (apps p []) (scottT v) ↔ MuEval f [] v) := fun h =>
  h (arity0_value f (.inr fun hv => h (arity0_value f (.inl hv))))

end Simulations

/-! ## Part 6: Why the Arity Is Fixed When a Program Is Given -/

section Arity

/-- If appending a `0` to lists of length at least `db` (resp. `ds`) changes no value of `b`
(resp. `s`), then appending a `0` to `n :: xs` with `xs` of length at least `db + ds` changes no
value of `primRec b s`. -/
theorem pr_app0 {b s : MuRec} {db ds : Nat}
    (hb : ∀ xs v, db ≤ xs.length → (MuEval b xs v ↔ MuEval b (xs ++ [0]) v))
    (hs : ∀ xs v, ds ≤ xs.length → (MuEval s xs v ↔ MuEval s (xs ++ [0]) v)) :
    ∀ (n : Nat) (xs : List Nat) (v : Nat), db + ds ≤ xs.length →
      (MuEval (.primRec b s) (n :: xs) v ↔ MuEval (.primRec b s) (n :: (xs ++ [0])) v) := by
  intro n
  induction n with
  | zero =>
    intro xs v h
    constructor
    · intro e; cases e with | primRec_zero e => exact .primRec_zero ((hb xs v (by omega)).mp e)
    · intro e; cases e with | primRec_zero e => exact .primRec_zero ((hb xs v (by omega)).mpr e)
  | succ n ih =>
    intro xs v h
    constructor
    · intro e; cases e with
      | primRec_succ e1 e2 =>
        exact .primRec_succ ((ih xs _ h).mp e1) ((hs (n :: _ :: xs) v (by simp; omega)).mp e2)
    · intro e; cases e with
      | primRec_succ e1 e2 =>
        exact .primRec_succ ((ih xs _ h).mpr e1) ((hs (n :: _ :: xs) v (by simp; omega)).mpr e2)

mutual
  /-- For every `MuRec` term `f` there is a `d` such that, for every list `xs` of length at least
  `d` and every `v`, `f` has the value `v` at `xs` exactly when it has the value `v` at
  `xs ++ [0]`. -/
  theorem app0 : ∀ f : MuRec, ∃ d, ∀ (xs : List Nat) (v : Nat), d ≤ xs.length →
      (MuEval f xs v ↔ MuEval f (xs ++ [0]) v)
    | .zero => ⟨0, fun xs v _ =>
        ⟨fun h => by cases h; exact .zero _, fun h => by cases h; exact .zero _⟩⟩
    | .succ => ⟨1, fun xs v h => by
        cases xs with
        | nil => exact absurd h (Nat.not_succ_le_zero _)
        | cons n xs =>
          exact ⟨fun h => by cases h; exact .succ n _, fun h => by cases h; exact .succ n _⟩⟩
    | .proj i => ⟨0, fun xs v _ => by
        have he : (xs ++ [0]).getD i 0 = xs.getD i 0 := by
          simp only [List.getD, List.getElem?_append]
          split
          · rfl
          · rename_i h
            rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
            cases hj : i - xs.length with
            | zero => rfl
            | succ j => rfl
        constructor
        · intro h; cases h; exact he ▸ .proj i (xs ++ [0])
        · intro h; cases h; rw [he]; exact .proj i xs⟩
    | .comp f gs => by
        obtain ⟨d, hd⟩ := app0L gs
        refine ⟨d, fun xs v h => ⟨fun e => ?_, fun e => ?_⟩⟩
        · cases e with | comp h1 h2 => exact .comp ((hd xs _ h).mp h1) h2
        · cases e with | comp h1 h2 => exact .comp ((hd xs _ h).mpr h1) h2
    | .primRec b s => by
        obtain ⟨db, hb⟩ := app0 b
        obtain ⟨ds, hs⟩ := app0 s
        refine ⟨db + ds + 1, fun xs v h => ?_⟩
        cases xs with
        | nil => exact absurd h (Nat.not_succ_le_zero _)
        | cons n xs => exact pr_app0 hb hs n xs v (by simp at h; omega)
    | .mu f => by
        obtain ⟨d, hd⟩ := app0 f
        refine ⟨d, fun xs v h => ⟨fun e => ?_, fun e => ?_⟩⟩
        · cases e with
          | mu h1 h2 =>
            exact .mu (fun j hj => (hd (j :: xs) _ (by simp; omega)).mp (h1 j hj))
              ((hd (v :: xs) _ (by simp; omega)).mp h2)
        · cases e with
          | mu h1 h2 =>
            exact .mu (fun j hj => (hd (j :: xs) _ (by simp; omega)).mpr (h1 j hj))
              ((hd (v :: xs) _ (by simp; omega)).mpr h2)
  /-- The same for a list of `MuRec` terms and `MuEvalList`. -/
  theorem app0L : ∀ gs : List MuRec, ∃ d, ∀ (xs vs : List Nat), d ≤ xs.length →
      (MuEvalList gs xs vs ↔ MuEvalList gs (xs ++ [0]) vs)
    | [] => ⟨0, fun xs vs _ =>
        ⟨fun h => by cases h; exact .nil _, fun h => by cases h; exact .nil _⟩⟩
    | g :: gs => by
        obtain ⟨d1, h1⟩ := app0 g
        obtain ⟨d2, h2⟩ := app0L gs
        refine ⟨d1 + d2, fun xs vs h => ⟨fun e => ?_, fun e => ?_⟩⟩
        · cases e with
          | cons a b => exact .cons ((h1 xs _ (by omega)).mp a) ((h2 xs _ (by omega)).mp b)
        · cases e with
          | cons a b => exact .cons ((h1 xs _ (by omega)).mpr a) ((h2 xs _ (by omega)).mpr b)
end

/-- No `MuRec` term has, at every list `xs` of numbers, the value `xs.length`. -/
theorem no_length (f : MuRec) : ¬ ∀ xs : List Nat, MuEval f xs xs.length := by
  intro h
  obtain ⟨d, hd⟩ := app0 f
  have hr : (List.replicate d 0).length = d := List.length_replicate
  have h0 := h (List.replicate d 0)
  have h1 := (hd (List.replicate d 0) _ (Nat.le_of_eq hr.symm)).mp h0
  have h2 := h (List.replicate d 0 ++ [0])
  have h3 := muEval_det h1 h2
  rw [List.length_append] at h3
  exact absurd h3 (Nat.ne_of_lt (Nat.lt_succ_self _))

/-- A program for the length of a list: `prog` of the fixed point `Theta_t ▲ F`, where
`F ▲ r ▲ z` reduces to `Δ ▲ z ▲ Δ ▲ (K_t ▲ (B_t ▲ Δ ▲ r))`; this is `Δ` at `z = Δ`, and
`Δ ▲ (r ▲ t)` at `z = Δ ▲ h ▲ t`. -/
def lenP : TreeTerm :=
  prog (Theta_t ▲ (B_t ▲ (C_t ▲ (C_t ▲ Δ ▲ Δ)) ▲ (B_t ▲ K_t ▲ (B_t ▲ Δ))))

/-- For every list `ts` of trees, `lenP ▲ listT ts` is convertible to the numeral of
`ts.length`. -/
theorem lenP_conv (ts : List TreeTerm) : TreeConv (lenP ▲ listT ts) (scottT ts.length) := by
  refine (treeConv_of_steps (prog_steps _ _)).trans ?_
  let F := B_t ▲ (C_t ▲ (C_t ▲ Δ ▲ Δ)) ▲ (B_t ▲ K_t ▲ (B_t ▲ Δ))
  have hF : ∀ r z, TreeSteps (F ▲ r ▲ z) (Δ ▲ z ▲ Δ ▲ (K_t ▲ (B_t ▲ Δ ▲ r))) := by
    intro r z
    refine (TreeSteps.appL z (B_t_steps _ _ r)).trans ?_
    refine (C_t_steps _ _ z).trans ?_
    refine (TreeSteps.appL _ (C_t_steps Δ Δ z)).trans ?_
    exact TreeSteps.appR _ (B_t_steps K_t (B_t ▲ Δ) r)
  have hfix : TreeConv (Theta_t ▲ F) (F ▲ (Theta_t ▲ F)) := treeConv_of_steps (Theta_t_steps F)
  induction ts with
  | nil =>
    have h1 : TreeConv (Theta_t ▲ F ▲ Δ) (F ▲ (Theta_t ▲ F) ▲ Δ) := TreeConv.appL Δ hfix
    exact h1.trans ((treeConv_of_steps (hF _ Δ)).trans (treeConv_of_steps (.single (.leaf Δ _))))
  | cons t ts ih =>
    have h1 : TreeConv (Theta_t ▲ F ▲ listT (t :: ts)) (F ▲ (Theta_t ▲ F) ▲ listT (t :: ts)) :=
      TreeConv.appL _ hfix
    refine h1.trans ((treeConv_of_steps (hF _ _)).trans ?_)
    refine (treeConv_of_steps ((TreeSteps.single (.fork t (listT ts) Δ _)))).trans ?_
    refine (treeConv_of_steps (TreeSteps.appL _ (K_t_steps _ t))).trans ?_
    exact (treeConv_of_steps (B_t_steps Δ _ _)).trans (TreeConv.appR Δ ih)

/-- `lenP` is a normal form, and there is no `MuRec` term `f` such that for all lists `xs` (of
every length) and all `v`: `f` has the value `v` at `xs` exactly when `lenP`, applied to the list
of the numerals of `xs`, is convertible to the numeral of `v`. So the arity in
`TreeReductionMuRec.decompileTree_iff` cannot be dropped. -/
theorem arity_needed : TreeNorm lenP ∧ ¬ ∃ f : MuRec, ∀ xs v,
    (MuEval f xs v ↔ TreeConv (lenP ▲ listT (xs.map scottT)) (scottT v)) := by
  refine ⟨prog_norm _, ?_⟩
  rintro ⟨f, hf⟩
  exact no_length f (fun xs => (hf xs _).mpr (by simpa using lenP_conv (xs.map scottT)))

end Arity

/-! ## Part 7: Jay and Vergara's Definitions (pp. 141–143), Written Out -/

section JayVergara

/-- A model of computability on a domain `D` (p. 141) is there a collection of partial functions
from powers of `D` to `D`. Here it is a predicate on an arity and a relation between lists and
values. The type does not require the relations to be single-valued; those of `jvRecModel` and
`jvNormModel` at arity `n` are single-valued on lists of length `n` (`jv_rec_single_valued`,
`jv_norm_single_valued`), and are not constrained on lists of other lengths. -/
abbrev JVModel (D : Type) := Nat → (List D → D → Prop) → Prop

/-- The domain of the normal model of tree calculus: the normal forms. -/
abbrev JVProg := {t : TreeTerm // TreeNorm t}

/-- The recursive model, for this repository's `MuRec`: at arity `n`, the relations that agree on
all lists of length `n` with `MuEval f` for some `MuRec` term `f`. -/
def jvRecModel : JVModel Nat := fun n R =>
  ∃ f : MuRec, ∀ xs, xs.length = n → ∀ v, (R xs v ↔ MuEval f xs v)

/-- The normal model of tree calculus (p. 141): at arity `n`, the relations on normal forms that
agree on all lists of length `n` with "`p` applied to the arguments one at a time reduces to the
value", for some normal form `p`. -/
def jvNormModel : JVModel JVProg := fun n R =>
  ∃ p : JVProg, ∀ ts : List JVProg, ts.length = n → ∀ m : JVProg,
    (R ts m ↔ TreeSteps (apps p.1 (ts.map Subtype.val)) m.1)

/-- A relation of `jvRecModel` at arity `n` has at most one value at each list of length `n`. -/
theorem jv_rec_single_valued (n : Nat) (R : List Nat → Nat → Prop) (h : jvRecModel n R)
    (xs : List Nat) (hl : xs.length = n) (v w : Nat) (a : R xs v) (b : R xs w) : v = w := by
  obtain ⟨f, hf⟩ := h
  exact muEval_det ((hf xs hl v).mp a) ((hf xs hl w).mp b)

/-- A relation of `jvNormModel` at arity `n` has at most one value at each list of length `n`. -/
theorem jv_norm_single_valued (n : Nat) (R : List JVProg → JVProg → Prop) (h : jvNormModel n R)
    (ts : List JVProg) (hl : ts.length = n) (v w : JVProg) (a : R ts v) (b : R ts w) : v = w := by
  obtain ⟨p, hp⟩ := h
  exact Subtype.ext (treeConv_normal_eq v.2 w.2
    ((treeConv_of_steps ((hp ts hl v).mp a)).symm.trans (treeConv_of_steps ((hp ts hl w).mp b))))

/-- The simulation condition of p. 142 for an encoding `r`, at arity `n`: every `R` of the model
`F` at arity `n` has an `R'` of the model `G` at arity `n` such that, for all `xs` of length `n`,
if `R` has the value `v` at `xs` then `R'` has the value `r v` at the encodings of `xs`.
Injectivity of `r` is stated separately. -/
def JVSimAt {A B : Type} (F : JVModel A) (G : JVModel B) (r : A → B) (n : Nat) : Prop :=
  ∀ R, F n R → ∃ R', G n R' ∧ ∀ xs, xs.length = n → ∀ v, R xs v → R' (xs.map r) (r v)

/-- The recoding `r : A → A` is computable in the model `F` (its graph is in `F` at arity `1`),
and some `R` in `F` at arity `1` has the value `x` at `r x` for every `x` (a left inverse; `R`
is not constrained elsewhere). -/
def JVCompInv {A : Type} (F : JVModel A) (r : A → A) : Prop :=
  F 1 (fun xs v => ∃ x, xs = [x] ∧ v = r x) ∧ ∃ R, F 1 R ∧ ∀ x, R [r x] x

/-- The encoding of numbers as normal forms: the chain numerals. -/
def jvNum (n : Nat) : JVProg := ⟨scottT n, programs_numbers_equivalence.1 n⟩

/-- The encoding of normal forms as numbers: `encTree`. -/
def jvCode (p : JVProg) : Nat := encTree p.1

/-- The recoding of normal forms, `p ↦ jvNum (jvCode p)`, is computable in the normal model and
has a left inverse there. -/
theorem jv_recoding_trees : JVCompInv jvNormModel (fun p => jvNum (jvCode p)) := by
  obtain ⟨_, _, _, _, _, _, a, b, ha, hb, h1, h2⟩ := programs_numbers_equivalence
  refine ⟨⟨⟨a, ha⟩, fun ts hl m => ?_⟩,
    _, ⟨⟨b, hb⟩, fun _ _ _ => Iff.rfl⟩, fun p => h2 p.1 p.2⟩
  match ts, hl with
  | [p], _ =>
    constructor
    · rintro ⟨x, hx, rfl⟩; cases hx; exact h1 p.1 p.2
    · intro h
      exact ⟨p, rfl, Subtype.ext (treeConv_normal_eq m.2 (scottT_norm _)
        ((treeConv_of_steps h).symm.trans (treeConv_of_steps (h1 p.1 p.2))))⟩

/-- The recoding of numbers, `n ↦ jvCode (jvNum n)`, is computable in the recursive model and has
a left inverse there. -/
theorem jv_recoding_numbers : JVCompInv jvRecModel (fun n => jvCode (jvNum n)) := by
  obtain ⟨_, _, _, _, _, ⟨r, s, h1, h2⟩, _⟩ := programs_numbers_equivalence
  refine ⟨⟨r, fun xs hl v => ?_⟩, _, ⟨s, fun _ _ _ => Iff.rfl⟩, h2⟩
  match xs, hl with
  | [n], _ =>
    constructor
    · rintro ⟨x, hx, rfl⟩; cases hx; exact h1 n
    · intro h; exact ⟨n, rfl, muEval_det h (h1 n)⟩

/-- `jvNum` satisfies the simulation condition from the recursive model to the normal model at
every arity `k + 1`. -/
theorem jv_sim_num (k : Nat) : JVSimAt jvRecModel jvNormModel jvNum (k+1) := by
  rintro R ⟨f, hf⟩
  obtain ⟨p, hp, h⟩ := programs_numbers_equivalence.2.2.2.1 f k
  refine ⟨_, ⟨⟨p, hp⟩, fun _ _ _ => Iff.rfl⟩, fun xs hl v hR => ?_⟩
  have := ((h xs hl).1 v).mpr ((hf xs hl v).mp hR)
  simpa [List.map_map, jvNum, Function.comp_def] using this

/-- `jvCode` satisfies the simulation condition from the normal model to the recursive model at
every arity `k`. -/
theorem jv_sim_prog (k : Nat) : JVSimAt jvNormModel jvRecModel jvCode k := by
  rintro R ⟨p, hp⟩
  obtain ⟨f, h⟩ := programs_numbers_equivalence.2.2.2.2.1 p.1 k
  refine ⟨_, ⟨f, fun _ _ _ => Iff.rfl⟩, fun ts hl m hR => ?_⟩
  have := (h (ts.map Subtype.val) (by simpa using hl) (jvCode m)).mpr
    ⟨m.1, (hp ts hl m).mp hR, m.2, rfl⟩
  simpa [List.map_map, jvCode, Function.comp_def] using this

/-- Under the hypothesis that every `MuRec` term either has a value at `[]` or has none, `jvNum`
satisfies the simulation condition from the recursive model to the normal model at arity `0`.
The hypothesis is an assumption of this theorem; it is not proved in this module. -/
theorem jv_sim_num_zero (em : ∀ f : MuRec, (∃ v, MuEval f [] v) ∨ ¬ ∃ v, MuEval f [] v) :
    JVSimAt jvRecModel jvNormModel jvNum 0 := by
  rintro R ⟨f, hf⟩
  obtain ⟨p, hp, h⟩ := arity0_value f (em f)
  refine ⟨_, ⟨⟨p, hp⟩, fun _ _ _ => Iff.rfl⟩, fun xs hl v hR => ?_⟩
  match xs, hl with
  | [], _ => exact (h v).mpr ((hf [] rfl v).mp hR)

/-- **`jay_vergara_equivalence_trees`**: derived from `programs_numbers_equivalence`, with Jay and
Vergara's definitions (pp. 141–143) written out as `JVModel`, `jvRecModel`, `jvNormModel`,
`JVSimAt` and `JVCompInv`:
1. `jvNum` (numbers to normal forms) and `jvCode` (normal forms to numbers) are injective;
2. `jvNum` satisfies the simulation condition from the recursive model to the normal model at
   every arity `k + 1`;
3. `jvCode` satisfies the simulation condition from the normal model to the recursive model at
   every arity `k`;
4. the recoding of numbers is computable in the recursive model, and the recoding of normal forms
   is computable in the normal model, each with a left inverse in its model.

What is formalized: models as collections of relations at each arity (see `JVModel`), the
recursive model for this repository's `MuRec`, the normal model, injectivity, the simulation
condition, and computability of the two recodings with "computable inverse" read as a left
inverse. What is not: arity `0` in clause 2, and their requirement that the encodings be passive,
in particular effectively calculable, which their text says can only be verified informally
(p. 142). At arity `0` the simulation condition is not refuted by `arity0`, which is about a
stronger, two-way condition; it follows from `arity0_value` if every `MuRec` term either has a
value at `[]` or has none (`jv_sim_num_zero`), and that assumption is not proved here. That the
Lean definitions render their prose is a reading made by hand. -/
theorem jay_vergara_equivalence_trees :
    (∀ m n, jvNum m = jvNum n → m = n) ∧ (∀ p q, jvCode p = jvCode q → p = q) ∧
    (∀ k, JVSimAt jvRecModel jvNormModel jvNum (k+1)) ∧
    (∀ k, JVSimAt jvNormModel jvRecModel jvCode k) ∧
    JVCompInv jvRecModel (fun n => jvCode (jvNum n)) ∧
    JVCompInv jvNormModel (fun p => jvNum (jvCode p)) :=
  ⟨fun _ _ h => programs_numbers_equivalence.2.1 _ _ (congrArg Subtype.val h),
   fun _ _ h => Subtype.ext (programs_numbers_equivalence.2.2.1 _ _ h),
   jv_sim_num, jv_sim_prog, jv_recoding_numbers, jv_recoding_trees⟩

end JayVergara

end TreeProgramsNumbers
