import Ski.WordProblemBot
import Ski.S11Main
open Term HnfS HeadRec Conv A6Wall2Diag ClassicOpen ClassicOpen2 WordProblemBot

/-!
# The converse of the tooth lemma for terms with at most nine leaves

`S11.tooth n t` is the `n`-th tooth of a pure-`S` term `t` without head normal form, and
`S11.inv_tooth` is the tooth lemma: convertible terms have convertible teeth.  Its converse (CT)
is open.  `WordProblemBot.botLe9_exact_conv_partition` puts every pure-`S` term of block 36 with at
most nine leaves in exactly one of 65 classes, whose representatives are separated by nested tooth
folds along the eight paths `wp9SepPaths`.  From this:

* `ct_nine`: if `p`, `q` are pure-`S` terms of block 36 with at most nine leaves and their teeth
  number `1, 2, 3, 4, 5, 8` are convertible, then `p` and `q` are convertible.

The proof is the hand proof of paper S57, found there and first written in Lean by a reviewing
session.  `spineTooth?_eq_tooth` identifies the bounded computation `spineTooth? fuel d` with
`S11.tooth (d + 1)` wherever it returns.

Both terms must have at most nine leaves; nothing is said when only one has.
-/

namespace CtNine

theorem restN_rest1 (t : Term) : ∀ n, S11.restN n (S11.rest1 t) = S11.restN (n + 1) t
  | 0 => rfl
  | n + 1 => by rw [S11.restN_succ, restN_rest1 t n, ← S11.restN_succ]

/-- Where the bounded computation `spineTooth? fuel d` returns, it returns `S11.tooth (d + 1)`. -/
theorem spineTooth?_eq_tooth (fuel : Nat) : ∀ (d : Nat) {u w : Term}, PureS u → ¬ HasHnf u →
    spineTooth? fuel d u = some w → w = S11.tooth (d + 1) u
  | 0, u, w, hu, hn, h => by
    cases hf : firstStable? fuel u with
    | none => simp only [spineTooth?, hf, Option.map_none] at h; cases h
    | some fw =>
      obtain ⟨f, w'⟩ := fw
      simp only [spineTooth?, hf, Option.map_some] at h
      injection h with e
      rw [← e]
      exact (S11.rest_tooth_of_first hu hn (firstStable?_sound fuel hu hf)).2.symm
  | d + 1, u, w, hu, hn, h => by
    cases hf : firstStable? fuel u with
    | none => simp only [spineTooth?, hf] at h; cases h
    | some fw =>
      obtain ⟨f, w'⟩ := fw
      simp only [spineTooth?, hf] at h
      have e := (S11.rest_tooth_of_first hu hn (firstStable?_sound fuel hu hf)).1
      rw [← e] at h
      have := spineTooth?_eq_tooth fuel d (S11.rest1_pure hu hn) (S11.rest1_nohnf hu hn) h
      rw [this, S11.tooth_succ, S11.tooth_succ, restN_rest1]

/-- If the teeth number `d + 1` of `u` and `v` are convertible, the nested tooth folds along a
path that starts with `d` agree wherever both are returned. -/
theorem treeToothFold?_eq_of_tooth_conv {d : Nat} {rest : List Nat} {u v : Term}
    (hu : PureS u) (hv : PureS v) (nu : ¬ HasHnf u) (nv : ¬ HasHnf v)
    (hc : Convertible (S11.tooth (d + 1) u) (S11.tooth (d + 1) v))
    {fuel a b : Nat} (h1 : treeToothFold? fuel (d :: rest) u = some a)
    (h2 : treeToothFold? fuel (d :: rest) v = some b) : a = b := by
  simp only [treeToothFold?, treeTooth?] at h1 h2
  cases e1 : spineTooth? fuel d u with
  | none => rw [e1] at h1; cases h1
  | some x =>
    cases e2 : spineTooth? fuel d v with
    | none => rw [e2] at h2; cases h2
    | some y =>
      rw [e1] at h1; rw [e2] at h2
      have ex := spineTooth?_eq_tooth fuel d hu nu e1
      have ey := spineTooth?_eq_tooth fuel d hv nv e2
      have hx : PureS x := ex ▸ S11.tooth_pure hu nu _
      have hy : PureS y := ey ▸ S11.tooth_pure hv nv _
      rw [← ex, ← ey] at hc
      exact treeToothFold?_conv hx hy hc (path := rest) h1 h2

/-- Two terms whose teeth agree up to conversion at the first depth of every path of a list are
not separated along that list. -/
theorem not_sigsDisjointB_of_tooth_conv {fuel : Nat} {u v : Term} (hu : PureS u) (hv : PureS v)
    (nu : ¬ HasHnf u) (nv : ¬ HasHnf v) :
    ∀ ps : List (List Nat),
      (∀ p ∈ ps, ∃ d rest, p = d :: rest ∧
        Convertible (S11.tooth (d + 1) u) (S11.tooth (d + 1) v)) →
      sigsDisjointB (ps.map fun p => treeToothFold? fuel p u)
        (ps.map fun p => treeToothFold? fuel p v) = true → False
  | [], _, h => by cases h
  | p :: ps, hp, h => by
    simp only [List.map_cons, sigsDisjointB, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨d, rest, rfl, hc⟩ := hp p (.head _)
      cases h1 : treeToothFold? fuel (d :: rest) u with
      | none => rw [h1] at h; cases h
      | some a =>
        cases h2 : treeToothFold? fuel (d :: rest) v with
        | none => rw [h1, h2] at h; cases h
        | some b =>
          rw [h1, h2] at h
          simp only [bne_iff_ne, ne_eq] at h
          exact h (treeToothFold?_eq_of_tooth_conv hu hv nu nv hc h1 h2)
    · exact not_sigsDisjointB_of_tooth_conv hu hv nu nv ps (fun q hq => hp q (.tail _ hq)) h

/-- Two different representatives are separated along `wp9SepPaths` at fuel 25. -/
theorem reps_sigsDisjointB {i j : Nat} (hi : i < 65) (hj : j < 65) (hne : i ≠ j) :
    sigsDisjointB (wp9SepPaths.map fun p => treeToothFold? 25 p (botLe9Reps.getD i S))
      (wp9SepPaths.map fun p => treeToothFold? 25 p (botLe9Reps.getD j S)) = true := by
  have hcert := botLe9SepCertB_eq
  simp only [botLe9SepCertB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcert
  have hdisj := (hcert i hi j hj).resolve_left hne
  have hlen : botLe9Reps.length = 65 := by
    have hc := botLe9JoinCertB_eq
    simp only [botLe9JoinCertB, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1
  have hmap : ∀ k (hk : k < 65),
      (botLe9Reps.map fun t => wp9SepPaths.map fun p => treeToothFold? 25 p t).getD k [] =
      wp9SepPaths.map fun p => treeToothFold? 25 p (botLe9Reps.getD k S) := by
    intro k hk
    have hk' : k < botLe9Reps.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some]
  rw [hmap i hi, hmap j hj] at hdisj
  exact hdisj

/-- **CT for terms with at most nine leaves.**  Let `p`, `q` be pure-`S` terms of block 36 with at
most nine leaves.  If their teeth number `1, 2, 3, 4, 5, 8` are convertible, then `p` and `q` are
convertible. -/
theorem ct_nine {p q : Term} (hp : PureS p) (hq : PureS q) (sp : sz p ≤ 9) (sq : sz q ≤ 9)
    (fp : fold p = 36) (fq : fold q = 36)
    (h : ∀ n ∈ [1, 2, 3, 4, 5, 8], Convertible (S11.tooth n p) (S11.tooth n q)) :
    Convertible p q := by
  have np : ¬ HasHnf p := no_hnf_of_bot hp fp
  have nq : ¬ HasHnf q := no_hnf_of_bot hq fq
  obtain ⟨i, hi, ci, _⟩ := botLe9_exact_conv_partition hp sp fp
  obtain ⟨j, hj, cj, _⟩ := botLe9_exact_conv_partition hq sq fq
  rcases Decidable.em (i = j) with rfl | hne
  · exact ci.trans cj.symm
  · exfalso
    have pi := botLe9Reps_pure i hi
    have pj := botLe9Reps_pure j hj
    have ni := S11.inv_nohnf hp pi ci np
    have nj := S11.inv_nohnf hq pj cj nq
    have key : ∀ n ∈ [1, 2, 3, 4, 5, 8],
        Convertible (S11.tooth n (botLe9Reps.getD i S)) (S11.tooth n (botLe9Reps.getD j S)) :=
      fun n hn =>
        ((S11.inv_tooth hp pi ci np n).symm.trans (h n hn)).trans (S11.inv_tooth hq pj cj nq n)
    refine not_sigsDisjointB_of_tooth_conv pi pj ni nj wp9SepPaths ?_ (reps_sigsDisjointB hi hj hne)
    intro x hx
    simp only [wp9SepPaths, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, key _ (by decide)⟩

end CtNine
