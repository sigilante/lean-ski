import Ski.MultiCert
open Term

/-!
# LinearCerts: round certificates for sampled LINEAR census findings

A sample of 54 findings labelled LINEAR in the census catalog `s11_catalog.json` (s_sweep.py v2.6), chosen by
the deterministic stratified rule of `notes/checks/p1/phase/linear_sample.py` (strata: leaf size x growth-rate
band x root/non-root path; evenly spaced picks; one finding per orbit).  Sample index `NN` below is the index
into `notes/checks/p1/phase/linear_sample.json`.  For each certified finding: the term `tNN`, a path into it
(`SpineLift.follow`), and a `MultiCert.MCert` certificate `cNN` at the end node (1--3 phases; the one-phase case with cY = ga = 0, yb = 1 is
`RoundCert`, by `MultiCert.check_ofRound`), proposed by `derive_multi.py` from the trace of that node and checked here by `decide +kernel`
(`checkNN`).  `spineNN : ¬ Ncfp.Normalizing tNN ∧ MultiCert.RoundLaw cNN p tNN` follows from `MultiCert.sound`.

NOT CLAIMED.  Nothing about any term other than the `tNN` below, and nothing about the census class LINEAR as a
whole or about the sample's other findings (their failure shapes are recorded, as observations, in
`notes/P1-linear-report.md`).  A missing `spineNN` does not mean no certificate exists.
-/

namespace LinearCerts
open StallLaw (Tm cl)
open SpineLift (checkPath)
open MultiCert (MCert check sound RoundLaw)

/-- Open application, for the certificate data. -/
abbrev ap (f a : Tm) : Tm := .app f a

/-- `S(S(S(SS)S))SS`, path `[(7, 1), (4, 0), (2, 1)]`. -/
def t00 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S ⬝ S

def c00 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
      blockLen := 6
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
      push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)), .x 2, ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (.x 2)] }]
  trLen := 16
  n0 := 1
  z0 := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))

theorem check00 : checkPath (fun v => check c00 v) [(7, 1), (4, 0), (2, 1)] t00 = true := by decide +kernel

/-- Sample 0 (LINEAR, size 8): `S(S(S(SS)S))SS` has no normal form; the node at path `[(7, 1), (4, 0), (2, 1)]` has the round law of
`c00` (1 phase; phase 0: block 6, frame 14 (cY 0, ga 0, yb 1); transient 16 steps to parameter 1). -/
theorem spine00 : ¬ Ncfp.Normalizing t00 ∧ RoundLaw c00 [(7, 1), (4, 0), (2, 1)] t00 := sound check00

/-- `S(SSS)S(S(SS))`, path `[(5, 1), (3, 0), (3, 0), (3, 1)]`. -/
def t01 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c01 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (.x 2)
      blockLen := 8
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))))) (.x 2), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))))) (.x 2)]
      frameLen := 4
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (.x 2)] }]
  trLen := 4
  n0 := 2
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))

theorem check01 : checkPath (fun v => check c01 v) [(5, 1), (3, 0), (3, 0), (3, 1)] t01 = true := by decide +kernel

/-- Sample 1 (LINEAR, size 8): `S(SSS)S(S(SS))` has no normal form; the node at path `[(5, 1), (3, 0), (3, 0), (3, 1)]` has the round law of
`c01` (1 phase; phase 0: block 8, frame 4 (cY 0, ga 0, yb 1); transient 4 steps to parameter 2). -/
theorem spine01 : ¬ Ncfp.Normalizing t01 ∧ RoundLaw c01 [(5, 1), (3, 0), (3, 0), (3, 1)] t01 := sound check01

/-- `S(S(SSS))(SS)S`, path `[]`. -/
def t02 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c02 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 13
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 26
  n0 := 1
  z0 := S

theorem check02 : checkPath (fun v => check c02 v) [] t02 = true := by decide +kernel

/-- Sample 2 (LINEAR, size 8): `S(S(SSS))(SS)S` has no normal form; the node at path `[]` has the round law of
`c02` (1 phase; phase 0: block 6, frame 13 (cY 0, ga 0, yb 1); transient 26 steps to parameter 1). -/
theorem spine02 : ¬ Ncfp.Normalizing t02 ∧ RoundLaw c02 [] t02 := sound check02

/-- `S(S(S(SS)))S(S(SS))`, path `[(4, 1), (2, 1), (3, 0), (3, 1)]`. -/
def t03 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c03 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
      blockLen := 14
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))]
      frameLen := 29
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))] }]
  trLen := 4
  n0 := 1
  z0 := S

theorem check03 : checkPath (fun v => check c03 v) [(4, 1), (2, 1), (3, 0), (3, 1)] t03 = true := by decide +kernel

/-- Sample 3 (LINEAR, size 9): `S(S(S(SS)))S(S(SS))` has no normal form; the node at path `[(4, 1), (2, 1), (3, 0), (3, 1)]` has the round law of
`c03` (1 phase; phase 0: block 14, frame 29 (cY 0, ga 0, yb 1); transient 4 steps to parameter 1). -/
theorem spine03 : ¬ Ncfp.Normalizing t03 ∧ RoundLaw c03 [(4, 1), (2, 1), (3, 0), (3, 1)] t03 := sound check03

/-- `S(S(SS)(SS)S)SS`, path `[]`. -/
def t04 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ S

def c04 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
      blockLen := 9
      zn := .x 2
      push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))] }]
  trLen := 12
  n0 := 1
  z0 := S

theorem check04 : checkPath (fun v => check c04 v) [] t04 = true := by decide +kernel

/-- Sample 4 (LINEAR, size 9): `S(S(SS)(SS)S)SS` has no normal form; the node at path `[]` has the round law of
`c04` (1 phase; phase 0: block 9, frame 15 (cY 0, ga 0, yb 1); transient 12 steps to parameter 1). -/
theorem spine04 : ¬ Ncfp.Normalizing t04 ∧ RoundLaw c04 [] t04 := sound check04

/-- `S(SS)S(S(S(SS)))S`, path `[(7, 0), (0, 0), (3, 1), (4, 1)]`. -/
def t05 : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S

def c05 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1))), ap (ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))) (ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))]
      frameLen := 15
      cY := 1
      ga := 0
      yb := 2
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))) (ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))] }]
  trLen := 7
  n0 := 1
  z0 := S

theorem check05 : checkPath (fun v => check c05 v) [(7, 0), (0, 0), (3, 1), (4, 1)] t05 = true := by decide +kernel

/-- Sample 5 (LINEAR, size 9): `S(SS)S(S(S(SS)))S` has no normal form; the node at path `[(7, 0), (0, 0), (3, 1), (4, 1)]` has the round law of
`c05` (1 phase; phase 0: block 8, frame 15 (cY 1, ga 0, yb 2); transient 7 steps to parameter 1). -/
theorem spine05 : ¬ Ncfp.Normalizing t05 ∧ RoundLaw c05 [(7, 0), (0, 0), (3, 1), (4, 1)] t05 := sound check05

/-- `S(S(SSS))(SSS)S`, path `[]`. -/
def t06 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S ⬝ S) ⬝ S

def c06 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))), ap (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))), ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 27
  n0 := 1
  z0 := S

theorem check06 : checkPath (fun v => check c06 v) [] t06 = true := by decide +kernel

/-- Sample 6 (LINEAR, size 9): `S(S(SSS))(SSS)S` has no normal form; the node at path `[]` has the round law of
`c06` (1 phase; phase 0: block 8, frame 14 (cY 0, ga 0, yb 1); transient 27 steps to parameter 1). -/
theorem spine06 : ¬ Ncfp.Normalizing t06 ∧ RoundLaw c06 [] t06 := sound check06

/-- `S(S(S(S(SS))))(SS)S`, path `[(5, 1)]`. -/
def t09 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S) ⬝ S

def c09 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))
      blockLen := 4
      zn := .x 2
      push := [ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))))]
      frameLen := 4
      cY := 0
      ga := 0
      yb := 1
      fz := cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 2)) (ap (.x 0) (.x 1))
      blockLen := 4
      zn := .x 1
      push := [ap (.x 2) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1))) (ap (.x 2) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)))]
      frameLen := 6
      cY := 1
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (.x 2) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))
      blockLen := 4
      zn := .x 2
      push := [ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))) (ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))))]
      frameLen := 12
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)), ap (ap .S (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))] }]
  trLen := 5
  n0 := 0
  z0 := S

theorem check09 : checkPath (fun v => check c09 v) [(5, 1)] t09 = true := by decide +kernel

/-- Sample 9 (LINEAR, size 9): `S(S(S(S(SS))))(SS)S` has no normal form; the node at path `[(5, 1)]` has the round law of
`c09` (3 phases; phase 0: block 4, frame 4 (cY 0, ga 0, yb 1); phase 1: block 4, frame 6 (cY 1, ga 0, yb 1); phase 2: block 4, frame 12 (cY 0, ga 0, yb 0); transient 5 steps to parameter 0). -/
theorem spine09 : ¬ Ncfp.Normalizing t09 ∧ RoundLaw c09 [(5, 1)] t09 := sound check09

/-- `S(S(S(SS)S))(SS)S`, path `[]`. -/
def t10 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c10 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 13
      cY := 0
      ga := 1
      yb := 1
      fz := .x 2
      fpush := [ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 14
  n0 := 0
  z0 := S

theorem check10 : checkPath (fun v => check c10 v) [] t10 = true := by decide +kernel

/-- Sample 10 (LINEAR, size 9): `S(S(S(SS)S))(SS)S` has no normal form; the node at path `[]` has the round law of
`c10` (1 phase; phase 0: block 6, frame 13 (cY 0, ga 1, yb 1); transient 14 steps to parameter 0). -/
theorem spine10 : ¬ Ncfp.Normalizing t10 ∧ RoundLaw c10 [] t10 := sound check10

/-- `S(S(SS)S)(SSS)(SS)`, path `[(6, 1)]`. -/
def t12 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S)

def c12 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S))) (.x 0)) (.x 1)
      blockLen := 10
      zn := .x 2
      push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0)))) (.x 1))]
      frameLen := 16
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S)))))) (.x 0)), ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S))))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S))))))) (.x 0))] }]
  trLen := 2
  n0 := 1
  z0 := S

theorem check12 : checkPath (fun v => check c12 v) [(6, 1)] t12 = true := by decide +kernel

/-- Sample 12 (LINEAR, size 10): `S(S(SS)S)(SSS)(SS)` has no normal form; the node at path `[(6, 1)]` has the round law of
`c12` (1 phase; phase 0: block 10, frame 16 (cY 0, ga 0, yb 1); transient 2 steps to parameter 1). -/
theorem spine12 : ¬ Ncfp.Normalizing t12 ∧ RoundLaw c12 [(6, 1)] t12 := sound check12

/-- `S(S(S(SS(SS)))S)SS`, path `[]`. -/
def t13 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S) ⬝ S ⬝ S

def c13 : MCert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))
      blockLen := 14
      zn := .x 2
      push := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 1) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))]
      frameLen := 19
      cY := 0
      ga := 1
      yb := 1
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 0) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))] }]
  trLen := 10
  n0 := 0
  z0 := S

theorem check13 : checkPath (fun v => check c13 v) [] t13 = true := by decide +kernel

/-- Sample 13 (LINEAR, size 10): `S(S(S(SS(SS)))S)SS` has no normal form; the node at path `[]` has the round law of
`c13` (1 phase; phase 0: block 14, frame 19 (cY 0, ga 1, yb 1); transient 10 steps to parameter 0). -/
theorem spine13 : ¬ Ncfp.Normalizing t13 ∧ RoundLaw c13 [] t13 := sound check13

/-- `S(S(S(SS)S))S(S(SS))`, path `[(9, 0)]`. -/
def t14 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c14 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
      blockLen := 14
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
      frameLen := 44
      cY := 0
      ga := 1
      yb := 1
      fz := ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)] }]
  trLen := 26
  n0 := 0
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))

theorem check14 : checkPath (fun v => check c14 v) [(9, 0)] t14 = true := by decide +kernel

/-- Sample 14 (LINEAR, size 10): `S(S(S(SS)S))S(S(SS))` has no normal form; the node at path `[(9, 0)]` has the round law of
`c14` (1 phase; phase 0: block 14, frame 44 (cY 0, ga 1, yb 1); transient 26 steps to parameter 0). -/
theorem spine14 : ¬ Ncfp.Normalizing t14 ∧ RoundLaw c14 [(9, 0)] t14 := sound check14

/-- `S(SSS(S(S(SS)))S)S`, path `[(0, 0), (5, 0), (4, 1)]`. -/
def t16 : Term := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S

def c16 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1))), ap (ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))) (ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)) (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (.x 1)))]
      frameLen := 15
      cY := 1
      ga := 0
      yb := 2
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))) (ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))) (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S)))) (.x 0))))] }]
  trLen := 7
  n0 := 1
  z0 := S

theorem check16 : checkPath (fun v => check c16 v) [(0, 0), (5, 0), (4, 1)] t16 = true := by decide +kernel

/-- Sample 16 (LINEAR, size 10): `S(SSS(S(S(SS)))S)S` has no normal form; the node at path `[(0, 0), (5, 0), (4, 1)]` has the round law of
`c16` (1 phase; phase 0: block 8, frame 15 (cY 1, ga 0, yb 2); transient 7 steps to parameter 1). -/
theorem spine16 : ¬ Ncfp.Normalizing t16 ∧ RoundLaw c16 [(0, 0), (5, 0), (4, 1)] t16 := sound check16

/-- `S(SS)SSSS(S(SS))`, path `[]`. -/
def t17 : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c17 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (.x 2)
      blockLen := 8
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))))) (.x 2), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))))) (.x 2)]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), .x 2, ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))))) (.x 2), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (.x 2)] }]
  trLen := 28
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))

theorem check17 : checkPath (fun v => check c17 v) [] t17 = true := by decide +kernel

/-- Sample 17 (LINEAR, size 10): `S(SS)SSSS(S(SS))` has no normal form; the node at path `[]` has the round law of
`c17` (1 phase; phase 0: block 8, frame 15 (cY 0, ga 0, yb 1); transient 28 steps to parameter 1). -/
theorem spine17 : ¬ Ncfp.Normalizing t17 ∧ RoundLaw c17 [] t17 := sound check17

/-- `S(S(S(SS)))S(S(S(SS)))`, path `[(4, 1), (3, 1), (4, 1)]`. -/
def t18 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))

def c18 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1)) (.x 2)
      blockLen := 5
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1)) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))))) (.x 2)]
      frameLen := 9
      cY := 1
      ga := 0
      yb := 2
      fz := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (.x 2)] }]
  trLen := 0
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))

theorem check18 : checkPath (fun v => check c18 v) [(4, 1), (3, 1), (4, 1)] t18 = true := by decide +kernel

/-- Sample 18 (LINEAR, size 10): `S(S(S(SS)))S(S(S(SS)))` has no normal form; the node at path `[(4, 1), (3, 1), (4, 1)]` has the round law of
`c18` (1 phase; phase 0: block 5, frame 9 (cY 1, ga 0, yb 2); transient 0 steps to parameter 1). -/
theorem spine18 : ¬ Ncfp.Normalizing t18 ∧ RoundLaw c18 [(4, 1), (3, 1), (4, 1)] t18 := sound check18

/-- `S(S(S(SS)))S(S(SSS))`, path `[(4, 1)]`. -/
def t20 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))

def c20 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)
      blockLen := 4
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)))]
      frameLen := 7
      cY := 1
      ga := 0
      yb := 2
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))] }]
  trLen := 3
  n0 := 1
  z0 := S

theorem check20 : checkPath (fun v => check c20 v) [(4, 1)] t20 = true := by decide +kernel

/-- Sample 20 (LINEAR, size 10): `S(S(S(SS)))S(S(SSS))` has no normal form; the node at path `[(4, 1)]` has the round law of
`c20` (1 phase; phase 0: block 4, frame 7 (cY 1, ga 0, yb 2); transient 3 steps to parameter 1). -/
theorem spine20 : ¬ Ncfp.Normalizing t20 ∧ RoundLaw c20 [(4, 1)] t20 := sound check20

/-- `S(S(S(S(SS(SS)))S)SS)`, path `[(0, 0)]`. -/
def t24 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S) ⬝ S ⬝ S)

def c24 : MCert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))
      blockLen := 14
      zn := .x 2
      push := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 1) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))]
      frameLen := 19
      cY := 0
      ga := 1
      yb := 1
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 0) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))] }]
  trLen := 10
  n0 := 0
  z0 := S

theorem check24 : checkPath (fun v => check c24 v) [(0, 0)] t24 = true := by decide +kernel

/-- Sample 24 (LINEAR, size 11): `S(S(S(S(SS(SS)))S)SS)` has no normal form; the node at path `[(0, 0)]` has the round law of
`c24` (1 phase; phase 0: block 14, frame 19 (cY 0, ga 1, yb 1); transient 10 steps to parameter 0). -/
theorem spine24 : ¬ Ncfp.Normalizing t24 ∧ RoundLaw c24 [(0, 0)] t24 := sound check24

/-- `S(SS)(SSS)(S(SS))(SS)`, path `[]`. -/
def t25 : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

def c25 : MCert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))
      blockLen := 14
      zn := .x 2
      push := [ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 1) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))]
      frameLen := 18
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0))) (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0))))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))), ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))), ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))), ap (ap (.x 0) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S))))] }]
  trLen := 6
  n0 := 0
  z0 := S

theorem check25 : checkPath (fun v => check c25 v) [] t25 = true := by decide +kernel

/-- Sample 25 (LINEAR, size 11): `S(SS)(SSS)(S(SS))(SS)` has no normal form; the node at path `[]` has the round law of
`c25` (1 phase; phase 0: block 14, frame 18 (cY 0, ga 0, yb 1); transient 6 steps to parameter 0). -/
theorem spine25 : ¬ Ncfp.Normalizing t25 ∧ RoundLaw c25 [] t25 := sound check25

/-- `S(SS(S(S(S(SS)S)))SS)`, path `[(0, 0), (2, 1), (7, 1), (4, 1)]`. -/
def t26 : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S))) ⬝ S ⬝ S)

def c26 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
      blockLen := 6
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
      push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)), .x 2, ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (.x 2)] }]
  trLen := 19
  n0 := 1
  z0 := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))))

theorem check26 : checkPath (fun v => check c26 v) [(0, 0), (2, 1), (7, 1), (4, 1)] t26 = true := by decide +kernel

/-- Sample 26 (LINEAR, size 11): `S(SS(S(S(S(SS)S)))SS)` has no normal form; the node at path `[(0, 0), (2, 1), (7, 1), (4, 1)]` has the round law of
`c26` (1 phase; phase 0: block 6, frame 14 (cY 0, ga 0, yb 1); transient 19 steps to parameter 1). -/
theorem spine26 : ¬ Ncfp.Normalizing t26 ∧ RoundLaw c26 [(0, 0), (2, 1), (7, 1), (4, 1)] t26 := sound check26

/-- `S(SSS)(S(SS))S(S(SS))`, path `[(10, 1)]`. -/
def t27 : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c27 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
      blockLen := 14
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
      frameLen := 40
      cY := 0
      ga := 1
      yb := 1
      fz := ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)] }]
  trLen := 15
  n0 := 0
  z0 := S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S)))))

theorem check27 : checkPath (fun v => check c27 v) [(10, 1)] t27 = true := by decide +kernel

/-- Sample 27 (LINEAR, size 11): `S(SSS)(S(SS))S(S(SS))` has no normal form; the node at path `[(10, 1)]` has the round law of
`c27` (1 phase; phase 0: block 14, frame 40 (cY 0, ga 1, yb 1); transient 15 steps to parameter 0). -/
theorem spine27 : ¬ Ncfp.Normalizing t27 ∧ RoundLaw c27 [(10, 1)] t27 := sound check27

/-- `S(S(S(S(SSS))S(S(SS))))`, path `[(0, 0), (0, 0), (7, 0), (4, 1)]`. -/
def t28 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S))))

def c28 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
      blockLen := 14
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
      frameLen := 12
      cY := 0
      ga := 1
      yb := 1
      fz := ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)] }]
  trLen := 3
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))

theorem check28 : checkPath (fun v => check c28 v) [(0, 0), (0, 0), (7, 0), (4, 1)] t28 = true := by decide +kernel

/-- Sample 28 (LINEAR, size 11): `S(S(S(S(SSS))S(S(SS))))` has no normal form; the node at path `[(0, 0), (0, 0), (7, 0), (4, 1)]` has the round law of
`c28` (1 phase; phase 0: block 14, frame 12 (cY 0, ga 1, yb 1); transient 3 steps to parameter 1). -/
theorem spine28 : ¬ Ncfp.Normalizing t28 ∧ RoundLaw c28 [(0, 0), (0, 0), (7, 0), (4, 1)] t28 := sound check28

/-- `S(SSS(S(SS)))(SS)(SS)`, path `[]`. -/
def t29 : Term := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S) ⬝ (S ⬝ S)

def c29 : MCert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ S ⬝ (S ⬝ S)))
      blockLen := 6
      zn := .x 2
      push := [ap (ap (.x 1) (cl (S ⬝ S ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ S ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ S ⬝ (S ⬝ S))))) (ap (ap (.x 1) (cl (S ⬝ S ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ S ⬝ (S ⬝ S)))))]
      frameLen := 10
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0))) (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0))))) (cl (S ⬝ S ⬝ (S ⬝ S))), ap (ap (.x 0) (cl (S ⬝ S ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ S ⬝ (S ⬝ S)))), ap (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ S ⬝ (S ⬝ S))))) (ap (ap (.x 0) (cl (S ⬝ S ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ S ⬝ (S ⬝ S)))))] }]
  trLen := 4
  n0 := 0
  z0 := S

theorem check29 : checkPath (fun v => check c29 v) [] t29 = true := by decide +kernel

/-- Sample 29 (LINEAR, size 11): `S(SSS(S(SS)))(SS)(SS)` has no normal form; the node at path `[]` has the round law of
`c29` (1 phase; phase 0: block 6, frame 10 (cY 0, ga 0, yb 1); transient 4 steps to parameter 0). -/
theorem spine29 : ¬ Ncfp.Normalizing t29 ∧ RoundLaw c29 [] t29 := sound check29

/-- `S(SS)(SS)(SS(S(SS)))S`, path `[(5, 1), (2, 1), (2, 1)]`. -/
def t30 : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S

def c30 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)))))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1))
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 1)))]
      frameLen := 20
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)), ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S))) (.x 0)))] }]
  trLen := 118
  n0 := 1
  z0 := S

theorem check30 : checkPath (fun v => check c30 v) [(5, 1), (2, 1), (2, 1)] t30 = true := by decide +kernel

/-- Sample 30 (LINEAR, size 11): `S(SS)(SS)(SS(S(SS)))S` has no normal form; the node at path `[(5, 1), (2, 1), (2, 1)]` has the round law of
`c30` (1 phase; phase 0: block 8, frame 20 (cY 0, ga 0, yb 1); transient 118 steps to parameter 1). -/
theorem spine30 : ¬ Ncfp.Normalizing t30 ∧ RoundLaw c30 [(5, 1), (2, 1), (2, 1)] t30 := sound check30

/-- `S(S(S(SS)S)S(S(SS)))S`, path `[(0, 0), (7, 1), (3, 1)]`. -/
def t31 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S

def c31 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (.x 2)
      blockLen := 8
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))))) (.x 2), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))))) (.x 2)]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), .x 2, ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))))) (.x 2), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (.x 2)] }]
  trLen := 14
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))

theorem check31 : checkPath (fun v => check c31 v) [(0, 0), (7, 1), (3, 1)] t31 = true := by decide +kernel

/-- Sample 31 (LINEAR, size 11): `S(S(S(SS)S)S(S(SS)))S` has no normal form; the node at path `[(0, 0), (7, 1), (3, 1)]` has the round law of
`c31` (1 phase; phase 0: block 8, frame 15 (cY 0, ga 0, yb 1); transient 14 steps to parameter 1). -/
theorem spine31 : ¬ Ncfp.Normalizing t31 ∧ RoundLaw c31 [(0, 0), (7, 1), (3, 1)] t31 := sound check31

/-- `SS(S(S(SS)S)S(S(SS)))`, path `[(0, 1), (7, 1), (3, 0)]`. -/
def t32 : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S)))

def c32 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (.x 2)
      blockLen := 8
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))))) (.x 2), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))))) (.x 2)]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), .x 2, ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))))) (.x 2), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (.x 2)] }]
  trLen := 7
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))

theorem check32 : checkPath (fun v => check c32 v) [(0, 1), (7, 1), (3, 0)] t32 = true := by decide +kernel

/-- Sample 32 (LINEAR, size 11): `SS(S(S(SS)S)S(S(SS)))` has no normal form; the node at path `[(0, 1), (7, 1), (3, 0)]` has the round law of
`c32` (1 phase; phase 0: block 8, frame 15 (cY 0, ga 0, yb 1); transient 7 steps to parameter 1). -/
theorem spine32 : ¬ Ncfp.Normalizing t32 ∧ RoundLaw c32 [(0, 1), (7, 1), (3, 0)] t32 := sound check32

/-- `SS(S(S(SSS)))(SSS)S`, path `[(4, 0)]`. -/
def t33 : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ S ⬝ S) ⬝ S

def c33 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))), ap (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 14
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))), ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))), ap (ap (cl (S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 27
  n0 := 1
  z0 := S

theorem check33 : checkPath (fun v => check c33 v) [(4, 0)] t33 = true := by decide +kernel

/-- Sample 33 (LINEAR, size 11): `SS(S(S(SSS)))(SSS)S` has no normal form; the node at path `[(4, 0)]` has the round law of
`c33` (1 phase; phase 0: block 8, frame 14 (cY 0, ga 0, yb 1); transient 27 steps to parameter 1). -/
theorem spine33 : ¬ Ncfp.Normalizing t33 ∧ RoundLaw c33 [(4, 0)] t33 := sound check33

/-- `S(S(S(S(S(SS)S)S)))SS`, path `[]`. -/
def t34 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S))) ⬝ S ⬝ S

def c34 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (.x 2)
      blockLen := 8
      zn := ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))
      push := [.x 2, ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)))))) (.x 2), ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))))) (.x 2)]
      frameLen := 15
      cY := 0
      ga := 0
      yb := 1
      fz := ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))
      fpush := [ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), .x 2, ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)))))) (.x 2), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (.x 2)] }]
  trLen := 18
  n0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))

theorem check34 : checkPath (fun v => check c34 v) [] t34 = true := by decide +kernel

/-- Sample 34 (LINEAR, size 11): `S(S(S(S(S(SS)S)S)))SS` has no normal form; the node at path `[]` has the round law of
`c34` (1 phase; phase 0: block 8, frame 15 (cY 0, ga 0, yb 1); transient 18 steps to parameter 1). -/
theorem spine34 : ¬ Ncfp.Normalizing t34 ∧ RoundLaw c34 [] t34 := sound check34

/-- `S(S(SSS))(SS(SS))SS`, path `[]`. -/
def t35 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S ⬝ S

def c35 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1))
      blockLen := 8
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1)))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 1)))]
      frameLen := 17
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S) ⬝ S))) (.x 0)))] }]
  trLen := 39
  n0 := 1
  z0 := S

theorem check35 : checkPath (fun v => check c35 v) [] t35 = true := by decide +kernel

/-- Sample 35 (LINEAR, size 11): `S(S(SSS))(SS(SS))SS` has no normal form; the node at path `[]` has the round law of
`c35` (1 phase; phase 0: block 8, frame 17 (cY 0, ga 0, yb 1); transient 39 steps to parameter 1). -/
theorem spine35 : ¬ Ncfp.Normalizing t35 ∧ RoundLaw c35 [] t35 := sound check35

/-- `S(SS(SS))S(S(S(S(SS))))`, path `[(7, 1)]`. -/
def t40 : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))

def c40 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (.x 2)
      blockLen := 12
      zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))))
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))), ap (ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))))))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))))), .x 2, ap (ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))))) (ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))))) (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))))))) (.x 2)]
      frameLen := 31
      cY := 0
      ga := 1
      yb := 1
      fz := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))
      fpush := [ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))), ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (ap (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))) (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))) (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))), .x 2, ap (ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))) (ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))))))) (.x 2)] }]
  trLen := 13
  n0 := 0
  z0 := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))

theorem check40 : checkPath (fun v => check c40 v) [(7, 1)] t40 = true := by decide +kernel

/-- Sample 40 (LINEAR, size 11): `S(SS(SS))S(S(S(S(SS))))` has no normal form; the node at path `[(7, 1)]` has the round law of
`c40` (1 phase; phase 0: block 12, frame 31 (cY 0, ga 1, yb 1); transient 13 steps to parameter 0). -/
theorem spine40 : ¬ Ncfp.Normalizing t40 ∧ RoundLaw c40 [(7, 1)] t40 := sound check40

/-- `S(S(S(SS)SS))SSSS`, path `[]`. -/
def t41 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S)) ⬝ S ⬝ S ⬝ S ⬝ S

def c41 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))
  phases := [
    { top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (.x 1)
      blockLen := 5
      zn := cl (S ⬝ (S ⬝ S))
      push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 1)]
      frameLen := 7
      cY := 1
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (.x 2) (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (.x 2) (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 1))
      blockLen := 5
      zn := .x 2
      push := [ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 1)), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 1))]
      frameLen := 13
      cY := 0
      ga := 0
      yb := 1
      fz := cl (S ⬝ (S ⬝ S))
      fpush := [ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)), ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))] }]
  trLen := 10
  n0 := 0
  z0 := S ⬝ (S ⬝ S)

theorem check41 : checkPath (fun v => check c41 v) [] t41 = true := by decide +kernel

/-- Sample 41 (LINEAR, size 11): `S(S(S(SS)SS))SSSS` has no normal form; the node at path `[]` has the round law of
`c41` (2 phases; phase 0: block 5, frame 7 (cY 1, ga 0, yb 1); phase 1: block 5, frame 13 (cY 0, ga 0, yb 1); transient 10 steps to parameter 0). -/
theorem spine41 : ¬ Ncfp.Normalizing t41 ∧ RoundLaw c41 [] t41 := sound check41

/-- `S(SS(SS))S(SS(S(SS)))`, path `[]`. -/
def t43 : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))

def c43 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))
      blockLen := 12
      zn := .x 2
      push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)), ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 1)))]
      frameLen := 16
      cY := 0
      ga := 1
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))))) (.x 0)))] }]
  trLen := 5
  n0 := 0
  z0 := S

theorem check43 : checkPath (fun v => check c43 v) [] t43 = true := by decide +kernel

/-- Sample 43 (LINEAR, size 11): `S(SS(SS))S(SS(S(SS)))` has no normal form; the node at path `[]` has the round law of
`c43` (1 phase; phase 0: block 12, frame 16 (cY 0, ga 1, yb 1); transient 5 steps to parameter 0). -/
theorem spine43 : ¬ Ncfp.Normalizing t43 ∧ RoundLaw c43 [] t43 := sound check43

/-- `S(S(S(SS)))(S(SS)(SS))S`, path `[(4, 1), (0, 1)]`. -/
def t45 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ S

def c45 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S))))))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 12
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 52
  n0 := 1
  z0 := S

theorem check45 : checkPath (fun v => check c45 v) [(4, 1), (0, 1)] t45 = true := by decide +kernel

/-- Sample 45 (LINEAR, size 11): `S(S(S(SS)))(S(SS)(SS))S` has no normal form; the node at path `[(4, 1), (0, 1)]` has the round law of
`c45` (1 phase; phase 0: block 6, frame 12 (cY 0, ga 0, yb 1); transient 52 steps to parameter 1). -/
theorem spine45 : ¬ Ncfp.Normalizing t45 ∧ RoundLaw c45 [(4, 1), (0, 1)] t45 := sound check45

/-- `SS(S(S(S(S(SS))))(SS))S`, path `[(1, 1), (5, 1)]`. -/
def t46 : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ S)) ⬝ S

def c46 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))
      blockLen := 4
      zn := .x 2
      push := [ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))))]
      frameLen := 4
      cY := 0
      ga := 0
      yb := 1
      fz := cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))
      fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 2)) (ap (.x 0) (.x 1))
      blockLen := 4
      zn := .x 1
      push := [ap (.x 2) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1))) (ap (.x 2) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (.x 1)))]
      frameLen := 6
      cY := 1
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (.x 2) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))] },
    { top := ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))
      blockLen := 4
      zn := .x 2
      push := [ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))) (ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 1))))]
      frameLen := 12
      cY := 0
      ga := 0
      yb := 0
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)), ap (ap .S (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (.x 0))))] }]
  trLen := 5
  n0 := 0
  z0 := S

theorem check46 : checkPath (fun v => check c46 v) [(1, 1), (5, 1)] t46 = true := by decide +kernel

/-- Sample 46 (LINEAR, size 11): `SS(S(S(S(S(SS))))(SS))S` has no normal form; the node at path `[(1, 1), (5, 1)]` has the round law of
`c46` (3 phases; phase 0: block 4, frame 4 (cY 0, ga 0, yb 1); phase 1: block 4, frame 6 (cY 1, ga 0, yb 1); phase 2: block 4, frame 12 (cY 0, ga 0, yb 0); transient 5 steps to parameter 0). -/
theorem spine46 : ¬ Ncfp.Normalizing t46 ∧ RoundLaw c46 [(1, 1), (5, 1)] t46 := sound check46

/-- `S(SS)(S(SSS)S)(SSS)`, path `[(2, 0)]`. -/
def t47 : Term := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S ⬝ S)

def c47 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 13
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 25
  n0 := 1
  z0 := S

theorem check47 : checkPath (fun v => check c47 v) [(2, 0)] t47 = true := by decide +kernel

/-- Sample 47 (LINEAR, size 11): `S(SS)(S(SSS)S)(SSS)` has no normal form; the node at path `[(2, 0)]` has the round law of
`c47` (1 phase; phase 0: block 6, frame 13 (cY 0, ga 0, yb 1); transient 25 steps to parameter 1). -/
theorem spine47 : ¬ Ncfp.Normalizing t47 ∧ RoundLaw c47 [(2, 0)] t47 := sound check47

/-- `S(S(S(SSS)))(SS)(SSS)`, path `[]`. -/
def t49 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)

def c49 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 1)))]
      frameLen := 12
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (cl (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))), ap (ap (cl (S ⬝ S ⬝ S)) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ S)))) (.x 0)))] }]
  trLen := 15
  n0 := 1
  z0 := S

theorem check49 : checkPath (fun v => check c49 v) [] t49 = true := by decide +kernel

/-- Sample 49 (LINEAR, size 11): `S(S(S(SSS)))(SS)(SSS)` has no normal form; the node at path `[]` has the round law of
`c49` (1 phase; phase 0: block 6, frame 12 (cY 0, ga 0, yb 1); transient 15 steps to parameter 1). -/
theorem spine49 : ¬ Ncfp.Normalizing t49 ∧ RoundLaw c49 [] t49 := sound check49

/-- `S(SS)S(SSS(SSS))S`, path `[]`. -/
def t51 : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ S

def c51 : MCert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)))))))
  phases := [
    { top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
      blockLen := 6
      zn := .x 2
      push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
      frameLen := 11
      cY := 0
      ga := 0
      yb := 1
      fz := .x 2
      fpush := [ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))] }]
  trLen := 53
  n0 := 1
  z0 := S

theorem check51 : checkPath (fun v => check c51 v) [] t51 = true := by decide +kernel

/-- Sample 51 (LINEAR, size 11): `S(SS)S(SSS(SSS))S` has no normal form; the node at path `[]` has the round law of
`c51` (1 phase; phase 0: block 6, frame 11 (cY 0, ga 0, yb 1); transient 53 steps to parameter 1). -/
theorem spine51 : ¬ Ncfp.Normalizing t51 ∧ RoundLaw c51 [] t51 := sound check51

end LinearCerts
