import Ski.PeriodicLabel
import Ski.PeriodicCerts
open Term

/-!
# PeriodicLabels: the census label PERIODIC at its tested depths, for the certified spines

For each spine `NN` certified in `PeriodicCerts` (46 of the 49 listed; not 21, 32, 36), `vNN` is the node reached by
the spine's path (`follow p tNN`), and `labelNN` states:
`follow p tNN = some vNN ∧ IsStream vNN (tooth cNN vNN) ∧ ∀ k, k ≤ K → PeriodicAt (tooth cNN vNN) k`,
i.e. the argument stream of the node's head run exists, is `tooth cNN vNN`, and cut at any depth `k ≤ K` is eventually
periodic.  `K = k0 + 2`, where `k0, k0 + 1, k0 + 2` are the depths the census classifier tested for that spine
(`k0 = 3` for spines 4, 5, 6, 25, 26, 46, 47 and `k0 = 2` for the others; read from the census record
`cat_extract.json`, not formalised).  So each listed depth the classifier tested is a theorem about the limit stream.
Each `labelNN` is `label` (from `PeriodicLabel.periodic_of_check`) applied to `checkNN` and one
`periodicCheck cNN vNN K (K + 2) K = true`, checked by `decide +kernel`.

For a spine below the root, the stream is that of the node `vNN` (its own head run), not of `tNN`.

NOT CLAIMED.  No statement about depths above `k0 + 2`: for spine 0, depth 5 is not periodic
(`SpineStream.Ex.not_periodic5`); for the others nothing is proved either way there.  Nothing about the classifier's
finite windows or its choice of `k0`, and no theorem that `classify_stream` outputs PERIODIC.  Nothing about spines
21, 32, 36 (no certificate) or any other term.

-/

namespace PeriodicLabels
open RoundCert (Cert check)
open SpineLift (follow checkPath)
open SpineStream (IsStream PeriodicAt)
open SpineStream.Cert (tooth)
open PeriodicLabel (periodicCheck periodic_of_check)
open PeriodicCerts

/-- A checked path gives the node and its certificate. -/
theorem node_check {c : Cert} {p : List (Nat × Nat)} {t : Term} (h : checkPath (fun v => check c v) p t = true) :
    follow p t = some ((follow p t).getD .S) ∧ check c ((follow p t).getD .S) = true := by
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ⟨rfl, h⟩

/-- A checked path and the criterion at depth `K` give the node's stream, periodic when cut at every depth `≤ K`. -/
theorem label {c : Cert} {p : List (Nat × Nat)} {t : Term} {K R M : Nat}
    (h : checkPath (fun v => check c v) p t = true) (hc : periodicCheck c ((follow p t).getD .S) K R M = true) :
    follow p t = some ((follow p t).getD .S) ∧ IsStream ((follow p t).getD .S) (tooth c ((follow p t).getD .S)) ∧
      ∀ k, k ≤ K → PeriodicAt (tooth c ((follow p t).getD .S)) k := by
  obtain ⟨hf, hv⟩ := node_check h
  obtain ⟨hs, hp⟩ := periodic_of_check hv hc
  exact ⟨hf, hs, fun _ hk => hp.mono hk⟩

/-- The node of spine 0 (`S(S(S(S(SS)S))S)SS`, path `[]`). -/
def v00 : Term := (follow [] t00).getD .S

/-- Spine 0: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label00 : follow [] t00 = some v00 ∧ IsStream v00 (tooth c00 v00) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c00 v00) k :=
  label check00 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 1 (`S(S(S(S(SS)S)S))SS`, path `[]`). -/
def v01 : Term := (follow [] t01).getD .S

/-- Spine 1: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label01 : follow [] t01 = some v01 ∧ IsStream v01 (tooth c01 v01) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c01 v01) k :=
  label check01 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 2 (`S(S(S(SS)S))(SS)SS`, path `[]`). -/
def v02 : Term := (follow [] t02).getD .S

/-- Spine 2: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label02 : follow [] t02 = some v02 ∧ IsStream v02 (tooth c02 v02) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c02 v02) k :=
  label check02 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 3 (`S(S(SS)(SS)S)SSS`, path `[]`). -/
def v03 : Term := (follow [] t03).getD .S

/-- Spine 3: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label03 : follow [] t03 = some v03 ∧ IsStream v03 (tooth c03 v03) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c03 v03) k :=
  label check03 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 4 (`S(S(SS))(S(SS))(SS)S`, path `[(6, 0), (5, 0), (4, 1), (2, 1)]`). -/
def v04 : Term := (follow [(6, 0), (5, 0), (4, 1), (2, 1)] t04).getD .S

/-- Spine 4: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label04 : follow [(6, 0), (5, 0), (4, 1), (2, 1)] t04 = some v04 ∧ IsStream v04 (tooth c04 v04) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c04 v04) k :=
  label check04 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 5 (`S(S(SS))(S(SS))(SS)S`, path `[(6, 0), (5, 1), (2, 1)]`). -/
def v05 : Term := (follow [(6, 0), (5, 1), (2, 1)] t05).getD .S

/-- Spine 5: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label05 : follow [(6, 0), (5, 1), (2, 1)] t05 = some v05 ∧ IsStream v05 (tooth c05 v05) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c05 v05) k :=
  label check05 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 6 (`S(S(SS))(S(SS))(SS)S`, path `[(6, 1)]`). -/
def v06 : Term := (follow [(6, 1)] t06).getD .S

/-- Spine 6: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label06 : follow [(6, 1)] t06 = some v06 ∧ IsStream v06 (tooth c06 v06) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c06 v06) k :=
  label check06 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 7 (`S(S(SSS))S(S(SS))S`, path `[]`). -/
def v07 : Term := (follow [] t07).getD .S

/-- Spine 7: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label07 : follow [] t07 = some v07 ∧ IsStream v07 (tooth c07 v07) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c07 v07) k :=
  label check07 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 8 (`SSS(S(SS))(S(SS))S`, path `[]`). -/
def v08 : Term := (follow [] t08).getD .S

/-- Spine 8: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label08 : follow [] t08 = some v08 ∧ IsStream v08 (tooth c08 v08) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c08 v08) k :=
  label check08 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 9 (`S(S(S(S(S(SS)S))))SSS`, path `[]`). -/
def v09 : Term := (follow [] t09).getD .S

/-- Spine 9: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label09 : follow [] t09 = some v09 ∧ IsStream v09 (tooth c09 v09) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c09 v09) k :=
  label check09 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 10 (`S(S(S(S(S(SS)S))S)SS)`, path `[(0, 0)]`). -/
def v10 : Term := (follow [(0, 0)] t10).getD .S

/-- Spine 10: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label10 : follow [(0, 0)] t10 = some v10 ∧ IsStream v10 (tooth c10 v10) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c10 v10) k :=
  label check10 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 11 (`S(S(S(S(S(SS)S)S))SS)`, path `[(0, 0)]`). -/
def v11 : Term := (follow [(0, 0)] t11).getD .S

/-- Spine 11: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label11 : follow [(0, 0)] t11 = some v11 ∧ IsStream v11 (tooth c11 v11) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c11 v11) k :=
  label check11 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 12 (`S(S(S(S(SS)(SS))))SSS`, path `[]`). -/
def v12 : Term := (follow [] t12).getD .S

/-- Spine 12: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label12 : follow [] t12 = some v12 ∧ IsStream v12 (tooth c12 v12) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c12 v12) k :=
  label check12 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 13 (`S(S(S(S(SS)))S)S(S(SS))`, path `[]`). -/
def v13 : Term := (follow [] t13).getD .S

/-- Spine 13: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label13 : follow [] t13 = some v13 ∧ IsStream v13 (tooth c13 v13) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c13 v13) k :=
  label check13 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 14 (`S(S(S(S(SS))S))(SS)SS`, path `[]`). -/
def v14 : Term := (follow [] t14).getD .S

/-- Spine 14: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label14 : follow [] t14 = some v14 ∧ IsStream v14 (tooth c14 v14) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c14 v14) k :=
  label check14 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 15 (`S(S(S(S(SS)S))(SS))SS`, path `[]`). -/
def v15 : Term := (follow [] t15).getD .S

/-- Spine 15: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label15 : follow [] t15 = some v15 ∧ IsStream v15 (tooth c15 v15) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c15 v15) k :=
  label check15 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 16 (`S(S(S(S(SS)S))(SS)SS)`, path `[(0, 0)]`). -/
def v16 : Term := (follow [(0, 0)] t16).getD .S

/-- Spine 16: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label16 : follow [(0, 0)] t16 = some v16 ∧ IsStream v16 (tooth c16 v16) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c16 v16) k :=
  label check16 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 17 (`S(S(S(S(SS)S))S)(SS)S`, path `[]`). -/
def v17 : Term := (follow [] t17).getD .S

/-- Spine 17: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label17 : follow [] t17 = some v17 ∧ IsStream v17 (tooth c17 v17) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c17 v17) k :=
  label check17 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 18 (`S(S(S(S(SS)S))S)SSS`, path `[]`). -/
def v18 : Term := (follow [] t18).getD .S

/-- Spine 18: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label18 : follow [] t18 = some v18 ∧ IsStream v18 (tooth c18 v18) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c18 v18) k :=
  label check18 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 19 (`S(S(S(S(SS)S)S))(SS)S`, path `[]`). -/
def v19 : Term := (follow [] t19).getD .S

/-- Spine 19: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label19 : follow [] t19 = some v19 ∧ IsStream v19 (tooth c19 v19) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c19 v19) k :=
  label check19 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 20 (`S(S(S(S(SS)S)S))SSS`, path `[]`). -/
def v20 : Term := (follow [] t20).getD .S

/-- Spine 20: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label20 : follow [] t20 = some v20 ∧ IsStream v20 (tooth c20 v20) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c20 v20) k :=
  label check20 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 22 (`S(S(S(SS)(SS)S)S)SS`, path `[]`). -/
def v22 : Term := (follow [] t22).getD .S

/-- Spine 22: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label22 : follow [] t22 = some v22 ∧ IsStream v22 (tooth c22 v22) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c22 v22) k :=
  label check22 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 23 (`S(S(S(SS)(SS)S)SSS)`, path `[(0, 0)]`). -/
def v23 : Term := (follow [(0, 0)] t23).getD .S

/-- Spine 23: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label23 : follow [(0, 0)] t23 = some v23 ∧ IsStream v23 (tooth c23 v23) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c23 v23) k :=
  label check23 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 24 (`S(S(S(SS)(SS)SS))SS`, path `[]`). -/
def v24 : Term := (follow [] t24).getD .S

/-- Spine 24: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label24 : follow [] t24 = some v24 ∧ IsStream v24 (tooth c24 v24) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c24 v24) k :=
  label check24 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 25 (`S(S(S(SS))(S(SS))(SS)S)`, path `[(0, 0), (6, 0), (5, 1), (2, 1)]`). -/
def v25 : Term := (follow [(0, 0), (6, 0), (5, 1), (2, 1)] t25).getD .S

/-- Spine 25: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label25 : follow [(0, 0), (6, 0), (5, 1), (2, 1)] t25 = some v25 ∧ IsStream v25 (tooth c25 v25) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c25 v25) k :=
  label check25 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 26 (`S(S(S(SS))(S(SS))(SS)S)`, path `[(0, 0), (6, 1)]`). -/
def v26 : Term := (follow [(0, 0), (6, 1)] t26).getD .S

/-- Spine 26: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label26 : follow [(0, 0), (6, 1)] t26 = some v26 ∧ IsStream v26 (tooth c26 v26) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c26 v26) k :=
  label check26 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 27 (`S(S(S(SS)))S(S(SS))(SS)`, path `[]`). -/
def v27 : Term := (follow [] t27).getD .S

/-- Spine 27: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label27 : follow [] t27 = some v27 ∧ IsStream v27 (tooth c27 v27) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c27 v27) k :=
  label check27 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 28 (`S(S(S(SS))S)(SS)(SS)S`, path `[]`). -/
def v28 : Term := (follow [] t28).getD .S

/-- Spine 28: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label28 : follow [] t28 = some v28 ∧ IsStream v28 (tooth c28 v28) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c28 v28) k :=
  label check28 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 29 (`S(S(S(SS))SS)S(S(SS))`, path `[]`). -/
def v29 : Term := (follow [] t29).getD .S

/-- Spine 29: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label29 : follow [] t29 = some v29 ∧ IsStream v29 (tooth c29 v29) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c29 v29) k :=
  label check29 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 30 (`S(S(S(SS)S))(SS)SSS`, path `[]`). -/
def v30 : Term := (follow [] t30).getD .S

/-- Spine 30: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label30 : follow [] t30 = some v30 ∧ IsStream v30 (tooth c30 v30) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c30 v30) k :=
  label check30 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 31 (`S(S(S(SS)S))S(S(SS))S`, path `[]`). -/
def v31 : Term := (follow [] t31).getD .S

/-- Spine 31: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label31 : follow [] t31 = some v31 ∧ IsStream v31 (tooth c31 v31) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c31 v31) k :=
  label check31 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 33 (`S(S(S(SSS)))S(S(SS))S`, path `[]`). -/
def v33 : Term := (follow [] t33).getD .S

/-- Spine 33: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label33 : follow [] t33 = some v33 ∧ IsStream v33 (tooth c33 v33) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c33 v33) k :=
  label check33 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 34 (`S(S(S(SSS))S(S(SS))S)`, path `[(0, 0)]`). -/
def v34 : Term := (follow [(0, 0)] t34).getD .S

/-- Spine 34: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label34 : follow [(0, 0)] t34 = some v34 ∧ IsStream v34 (tooth c34 v34) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c34 v34) k :=
  label check34 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 35 (`S(S(S(SSS))S)S(S(SS))`, path `[]`). -/
def v35 : Term := (follow [] t35).getD .S

/-- Spine 35: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label35 : follow [] t35 = some v35 ∧ IsStream v35 (tooth c35 v35) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c35 v35) k :=
  label check35 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 37 (`S(S(SS(SS)))S(S(SS))S`, path `[]`). -/
def v37 : Term := (follow [] t37).getD .S

/-- Spine 37: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label37 : follow [] t37 = some v37 ∧ IsStream v37 (tooth c37 v37) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c37 v37) k :=
  label check37 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 38 (`S(S(SS(SS))S)S(S(SS))`, path `[]`). -/
def v38 : Term := (follow [] t38).getD .S

/-- Spine 38: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label38 : follow [] t38 = some v38 ∧ IsStream v38 (tooth c38 v38) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c38 v38) k :=
  label check38 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 39 (`S(S(SS)(SS)S)SSSS`, path `[]`). -/
def v39 : Term := (follow [] t39).getD .S

/-- Spine 39: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label39 : follow [] t39 = some v39 ∧ IsStream v39 (tooth c39 v39) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c39 v39) k :=
  label check39 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 40 (`S(S(SS)SSS)(SS)SS`, path `[]`). -/
def v40 : Term := (follow [] t40).getD .S

/-- Spine 40: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label40 : follow [] t40 = some v40 ∧ IsStream v40 (tooth c40 v40) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c40 v40) k :=
  label check40 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 41 (`S(S(SSS))(S(SS))(SS)S`, path `[]`). -/
def v41 : Term := (follow [] t41).getD .S

/-- Spine 41: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label41 : follow [] t41 = some v41 ∧ IsStream v41 (tooth c41 v41) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c41 v41) k :=
  label check41 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 42 (`S(S(SSS))S(S(SS))(SS)`, path `[]`). -/
def v42 : Term := (follow [] t42).getD .S

/-- Spine 42: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label42 : follow [] t42 = some v42 ∧ IsStream v42 (tooth c42 v42) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c42 v42) k :=
  label check42 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 43 (`S(S(SSS))S(S(SS))SS`, path `[]`). -/
def v43 : Term := (follow [] t43).getD .S

/-- Spine 43: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label43 : follow [] t43 = some v43 ∧ IsStream v43 (tooth c43 v43) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c43 v43) k :=
  label check43 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 44 (`S(SS(SS))S(S(SS))(SS)`, path `[]`). -/
def v44 : Term := (follow [] t44).getD .S

/-- Spine 44: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label44 : follow [] t44 = some v44 ∧ IsStream v44 (tooth c44 v44) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c44 v44) k :=
  label check44 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 45 (`S(SSS(S(SS))(S(SS))S)`, path `[(0, 0)]`). -/
def v45 : Term := (follow [(0, 0)] t45).getD .S

/-- Spine 45: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label45 : follow [(0, 0)] t45 = some v45 ∧ IsStream v45 (tooth c45 v45) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c45 v45) k :=
  label check45 (R := 6) (M := 4) (by decide +kernel)

/-- The node of spine 46 (`S(SSS(S(SS)))S(S(SS))`, path `[]`). -/
def v46 : Term := (follow [] t46).getD .S

/-- Spine 46: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label46 : follow [] t46 = some v46 ∧ IsStream v46 (tooth c46 v46) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c46 v46) k :=
  label check46 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 47 (`SSS(S(SS))(S(SS))(SS)`, path `[]`). -/
def v47 : Term := (follow [] t47).getD .S

/-- Spine 47: the census tested depths 3, 4, 5; the stream of the node, cut at any depth `≤ 5`, is eventually
periodic. -/
theorem label47 : follow [] t47 = some v47 ∧ IsStream v47 (tooth c47 v47) ∧
    ∀ k, k ≤ 5 → PeriodicAt (tooth c47 v47) k :=
  label check47 (R := 7) (M := 5) (by decide +kernel)

/-- The node of spine 48 (`SSS(S(SS))(S(SS))SS`, path `[]`). -/
def v48 : Term := (follow [] t48).getD .S

/-- Spine 48: the census tested depths 2, 3, 4; the stream of the node, cut at any depth `≤ 4`, is eventually
periodic. -/
theorem label48 : follow [] t48 = some v48 ∧ IsStream v48 (tooth c48 v48) ∧
    ∀ k, k ≤ 4 → PeriodicAt (tooth c48 v48) k :=
  label check48 (R := 6) (M := 4) (by decide +kernel)

end PeriodicLabels
