import Ski.WordProblemBot10
import Ski.CtNine
open Term HnfS HeadRec Conv A6Wall2Diag ClassicOpen ClassicOpen2 WordProblemBot WordProblemBot10

/-!
# The converse of the tooth lemma for terms with at most ten leaves

`WordProblemBot10.botLe10_exact_conv_partition` puts every pure-`S` term of block 36 in the list
`botLe10List` in exactly one of 345 classes, and the decision tree `botLe10SepTree` separates the
representatives by folds along paths that start with a tooth and may then pass to the two
arguments of a head normal form `S a b`.  Every path of that tree starts with a tooth, so two
different representatives differ in a tooth:

* `ct_ten`: if `p`, `q` are pure-`S` terms of block 36 with at most ten leaves and
  `S11.tooth (d + 1) p`, `S11.tooth (d + 1) q` are convertible for every `d` in `ctTenDepths`,
  then `p` and `q` are convertible.

`mem_botLe10List` supplies what the partition theorem leaves implicit: every pure-`S` term of
block 36 with at most ten leaves is in the list.  Both terms must have at most ten leaves.
-/

namespace CtTen

/-- `WordProblemBot10.toothTerm?` is `A6Wall2Diag.spineTooth?`. -/
theorem toothTerm?_eq_spineTooth? (fuel : Nat) : ∀ (d : Nat) (t : Term),
    toothTerm? fuel d t = spineTooth? fuel d t
  | 0, _ => rfl
  | d + 1, t => by
    cases h : firstStable? fuel t with
    | none => simp only [toothTerm?, spineTooth?, h]
    | some fw =>
      obtain ⟨f, w⟩ := fw
      simp only [toothTerm?, spineTooth?, h]
      exact toothTerm?_eq_spineTooth? fuel d f

/-- If the teeth number `d + 1` of `u` and `v` are convertible, the folds along a path that
starts with the tooth at depth `d` agree wherever both are returned. -/
theorem bTreeFold?_eq_of_tooth_conv {d : Nat} {rest : List BStep} {u v : Term}
    (hu : PureS u) (hv : PureS v) (nu : ¬ HasHnf u) (nv : ¬ HasHnf v)
    (hc : Convertible (S11.tooth (d + 1) u) (S11.tooth (d + 1) v))
    {fuel a b : Nat} (h1 : bTreeFold? fuel (.tooth d :: rest) u = some a)
    (h2 : bTreeFold? fuel (.tooth d :: rest) v = some b) : a = b := by
  simp only [bTreeFold?, bTreeTerm?, bStepTerm?, toothTerm?_eq_spineTooth?] at h1 h2
  cases e1 : spineTooth? fuel d u with
  | none => rw [e1] at h1; cases h1
  | some x =>
    cases e2 : spineTooth? fuel d v with
    | none => rw [e2] at h2; cases h2
    | some y =>
      rw [e1] at h1; rw [e2] at h2
      have ex := CtNine.spineTooth?_eq_tooth fuel d hu nu e1
      have ey := CtNine.spineTooth?_eq_tooth fuel d hv nv e2
      have hx : PureS x := ex ▸ S11.tooth_pure hu nu _
      have hy : PureS y := ey ▸ S11.tooth_pure hv nv _
      rw [← ex, ← ey] at hc
      exact bTreeFold?_conv fuel rest hx hy hc h1 h2

/-- Every leaf is of block 36, and every node's path starts with a tooth whose depth is in `D`. -/
def toothOK (D : List Nat) : SepTree → Bool
  | .leaf t => fold t == 36
  | .node p ch => headOK D p && goOK D ch
where
  headOK (D : List Nat) : List BStep → Bool
    | .tooth d :: _ => D.contains d
    | _ => false
  goOK (D : List Nat) : List (Nat × SepTree) → Bool
    | [] => true
    | (_, sub) :: rest => toothOK D sub && goOK D rest

theorem headOK_spec {D : List Nat} : ∀ {p : List BStep}, toothOK.headOK D p = true →
    ∃ d rest, p = .tooth d :: rest ∧ d ∈ D
  | .tooth d :: rest, h => ⟨d, rest, rfl, List.contains_iff_mem.mp h⟩
  | [], h => by simp [toothOK.headOK] at h
  | .hnf2L :: _, h => by simp [toothOK.headOK] at h
  | .hnf2R :: _, h => by simp [toothOK.headOK] at h

mutual
theorem toothOK_fold (D : List Nat) :
    ∀ (tr : SepTree), toothOK D tr = true → ∀ t ∈ tr.leaves, fold t = 36
  | .leaf a, h, t, ht => by
    simp only [SepTree.leaves, List.mem_singleton] at ht; subst ht
    simpa [toothOK] using h
  | .node p ch, h, t, ht => by
    simp only [toothOK, Bool.and_eq_true] at h
    exact goOK_fold D ch h.2 t ht

theorem goOK_fold (D : List Nat) :
    ∀ (cs : List (Nat × SepTree)), toothOK.goOK D cs = true →
      ∀ t ∈ SepTree.leaves.go cs, fold t = 36
  | [], _, _, ht => by simp [SepTree.leaves.go] at ht
  | (_, sub) :: rest, h, t, ht => by
    simp only [toothOK.goOK, Bool.and_eq_true] at h
    simp only [SepTree.leaves.go, List.mem_append] at ht
    rcases ht with ht1 | ht2
    · exact toothOK_fold D sub h.1 t ht1
    · exact goOK_fold D rest h.2 t ht2
end

/-- Two leaves whose teeth at the depths of `D` are convertible are not separated at a node. -/
theorem not_sep_of_teeth {D : List Nat} {p : List BStep} (hp : toothOK.headOK D p = true)
    {u v : Term} (hu : PureS u) (hv : PureS v) (fu : fold u = 36) (fv : fold v = 36)
    (ht : ∀ d ∈ D, Convertible (S11.tooth (d + 1) u) (S11.tooth (d + 1) v))
    {a b : Nat} (h1 : bTreeFold? 25 p u = some a) (h2 : bTreeFold? 25 p v = some b) : a = b := by
  obtain ⟨d, rest, rfl, hd⟩ := headOK_spec hp
  exact bTreeFold?_eq_of_tooth_conv hu hv (no_hnf_of_bot hu fu) (no_hnf_of_bot hv fv) (ht d hd) h1 h2

mutual
theorem sepTree_teeth (D : List Nat) :
    ∀ (tr : SepTree), tr.check = true → toothOK D tr = true →
      ∀ i j, (hi : i < tr.leaves.length) → (hj : j < tr.leaves.length) → i ≠ j →
        ¬ ∀ d ∈ D, Convertible (S11.tooth (d + 1) tr.leaves[i]) (S11.tooth (d + 1) tr.leaves[j])
  | .leaf _, _, _, i, j, hi, hj, hne => by
    simp only [SepTree.leaves, List.length_singleton] at hi hj
    omega
  | .node p ch, h, hok, i, j, hi, hj, hne => by
    simp only [SepTree.check, Bool.and_eq_true] at h
    simp only [toothOK, Bool.and_eq_true] at hok
    exact sepTree_children_teeth D p hok.1 ch h.1 h.2 hok.2 i j hi hj hne

theorem sepTree_children_teeth (D : List Nat) (p : List BStep)
    (hp : toothOK.headOK D p = true) :
    ∀ (cs : List (Nat × SepTree)),
      allDistinctB (cs.map Prod.fst) = true →
      SepTree.check.checkChildren p cs = true →
      toothOK.goOK D cs = true →
      ∀ i j, (hi : i < (SepTree.leaves.go cs).length) →
             (hj : j < (SepTree.leaves.go cs).length) → i ≠ j →
        ¬ ∀ d ∈ D, Convertible (S11.tooth (d + 1) (SepTree.leaves.go cs)[i])
          (S11.tooth (d + 1) (SepTree.leaves.go cs)[j])
  | [], _, _, _, _, _, hi, _, _ => by simp [SepTree.leaves.go] at hi
  | (k, sub) :: rest, hdist, hch, hok, i, j, hi, hj, hne => by
    simp only [List.map_cons, allDistinctB, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [SepTree.check.checkChildren, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at hch
    simp only [toothOK.goOK, Bool.and_eq_true] at hok
    have hlen : (SepTree.leaves.go ((k, sub) :: rest)).length =
        sub.leaves.length + (SepTree.leaves.go rest).length := by
      simp [SepTree.leaves.go]
    cases Nat.lt_or_ge i sub.leaves.length with
    | inl hiL =>
      cases Nat.lt_or_ge j sub.leaves.length with
      | inl hjL =>
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] = sub.leaves[i] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hiL
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] = sub.leaves[j] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hjL
        rw [hgi, hgj]
        exact sepTree_teeth D sub hch.1.2 hok.1 i j hiL hjL hne
      | inr hjR =>
        have hj' : j - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] = sub.leaves[i] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hiL
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] =
            (SepTree.leaves.go rest)[j - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hjR
        rw [hgi, hgj]
        intro hteeth
        have hfi := hch.1.1 _ (List.getElem_mem hiL)
        rcases sepTree_checkChildren_find p rest hch.2 _ (List.getElem_mem hj') with ⟨k', hk', hfj⟩
        have hpu := sepTree_check_pure sub hch.1.2 _ (List.getElem_mem hiL)
        have hpv := sepTree_checkChildren_pure p rest hch.2 _ (List.getElem_mem hj')
        have hfu := toothOK_fold D sub hok.1 _ (List.getElem_mem hiL)
        have hfv := goOK_fold D rest hok.2 _ (List.getElem_mem hj')
        have heq := not_sep_of_teeth hp hpu hpv hfu hfv hteeth hfi hfj
        subst heq
        have hcon : (rest.map Prod.fst).contains k = true := List.contains_iff_mem.mpr hk'
        rw [hcon] at hdist; cases hdist.1
    | inr hiR =>
      have hi' : i - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
      cases Nat.lt_or_ge j sub.leaves.length with
      | inl hjL =>
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] =
            (SepTree.leaves.go rest)[i - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hiR
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] = sub.leaves[j] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_left hjL
        rw [hgi, hgj]
        intro hteeth
        have hfj := hch.1.1 _ (List.getElem_mem hjL)
        rcases sepTree_checkChildren_find p rest hch.2 _ (List.getElem_mem hi') with ⟨k', hk', hfi⟩
        have hpu := sepTree_checkChildren_pure p rest hch.2 _ (List.getElem_mem hi')
        have hpv := sepTree_check_pure sub hch.1.2 _ (List.getElem_mem hjL)
        have hfu := goOK_fold D rest hok.2 _ (List.getElem_mem hi')
        have hfv := toothOK_fold D sub hok.1 _ (List.getElem_mem hjL)
        have heq := not_sep_of_teeth hp hpu hpv hfu hfv hteeth hfi hfj
        subst heq
        have hcon : (rest.map Prod.fst).contains k' = true := List.contains_iff_mem.mpr hk'
        rw [hcon] at hdist; cases hdist.1
      | inr hjR =>
        have hj' : j - sub.leaves.length < (SepTree.leaves.go rest).length := by omega
        have hgi : (SepTree.leaves.go ((k, sub) :: rest))[i] =
            (SepTree.leaves.go rest)[i - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hiR
        have hgj : (SepTree.leaves.go ((k, sub) :: rest))[j] =
            (SepTree.leaves.go rest)[j - sub.leaves.length] := by
          simp only [SepTree.leaves.go]; exact List.getElem_append_right hjR
        rw [hgi, hgj]
        exact sepTree_children_teeth D p hp rest hdist.2 hch.2 hok.2
          (i - sub.leaves.length) (j - sub.leaves.length) hi' hj' (by omega)
end

/-- The depths of the teeth with which the paths of `botLe10SepTree` start. -/
def ctTenDepths : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13]

theorem botLe10_toothOK : toothOK ctTenDepths botLe10SepTree = true := by decide +kernel

/-- Every pure-`S` term of block 36 with at most ten leaves is in `botLe10List`. -/
theorem mem_botLe10List {t : Term} (ht : PureS t) (hsz : sz t ≤ 10) (h36 : fold t = 36) :
    t ∈ botLe10List := by
  have hge8 : 8 ≤ sz t := by
    rcases Decidable.em (8 ≤ sz t) with h | hlt
    · exact h
    · have hls : ∀ x, FireTwoStateComplete.leaves x = sz x := by
        intro x; induction x with
        | S | K | I => rfl
        | app a b iha ihb => simp [FireTwoStateComplete.leaves, sz, iha, ihb]
      exact absurd h36 (SDynamicsMin.no_bot_le_seven t ht (by rw [hls t]; omega))
  have h : sz t = 8 ∨ sz t = 9 ∨ sz t = 10 := by omega
  simp only [botLe10List, List.mem_append]
  rcases h with h8 | h9 | h10
  · exact .inl (.inl (by
      simp only [bot8List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_termsOfSize 8 t ht h8, h36⟩))
  · exact .inl (.inr (by
      simp only [bot9List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_termsOfSize 9 t ht h9, h36⟩))
  · exact .inr (by
      simp only [bot10List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_termsOfSize 10 t ht h10, h36⟩)

/-- **CT for terms with at most ten leaves.**  Let `p`, `q` be pure-`S` terms of block 36 with at
most ten leaves.  If their teeth number `d + 1` are convertible for every `d` in `ctTenDepths`,
then `p` and `q` are convertible. -/
theorem ct_ten {p q : Term} (hp : PureS p) (hq : PureS q) (sp : sz p ≤ 10) (sq : sz q ≤ 10)
    (fp : fold p = 36) (fq : fold q = 36)
    (h : ∀ d ∈ ctTenDepths, Convertible (S11.tooth (d + 1) p) (S11.tooth (d + 1) q)) :
    Convertible p q := by
  have np : ¬ HasHnf p := no_hnf_of_bot hp fp
  have nq : ¬ HasHnf q := no_hnf_of_bot hq fq
  obtain ⟨r, hr, cr, _⟩ := botLe10_exact_conv_partition p (mem_botLe10List hp sp fp)
  obtain ⟨r', hr', cr', _⟩ := botLe10_exact_conv_partition q (mem_botLe10List hq sq fq)
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hr
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hr'
  rcases Decidable.em (i = j) with rfl | hne
  · have : r = r' := ei.symm.trans ej
    subst this
    exact cr.trans cr'.symm
  · exfalso
    have pr := sepTree_check_pure botLe10SepTree botLe10SepCertB_eq r hr
    have pr' := sepTree_check_pure botLe10SepTree botLe10SepCertB_eq r' hr'
    refine sepTree_teeth ctTenDepths botLe10SepTree botLe10SepCertB_eq botLe10_toothOK
      i j hi hj hne ?_
    intro d hd
    have e1 : botLe10SepTree.leaves[i] = r := ei
    have e2 : botLe10SepTree.leaves[j] = r' := ej
    rw [e1, e2]
    exact ((S11.inv_tooth hp pr cr np (d + 1)).symm.trans (h d hd)).trans
      (S11.inv_tooth hq pr' cr' nq (d + 1))

end CtTen
