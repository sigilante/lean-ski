import Ski.RoundCert
import Ski.SpineLift
open Term

/-!
# PeriodicCerts: round certificates at nodes of listed terms

For each spine listed below: a closed pure-`S` term `tNN`, a path `p` into it (`SpineLift.follow`: head steps,
then an argument of the weak head normal form), and a round certificate `cNN : RoundCert.Cert` at the end node.
`checkNN : checkPath (fun v => check cNN v) p tNN = true` is checked by `decide +kernel`.

COMBINED LEMMA (`sound`, proved once): a checked pair gives `¬ Ncfp.Normalizing t` (by
`SpineLift.checkPath_sound` and `RoundCert.endless`) and `RoundLaw c p t`: the end node `v` with `Below t v`,
the head run of `v` for every round `r` (`RoundCert.run`), and the round law `RoundCert.Cert.round` (from counter
`m`, the frame then `m` blocks, `frameLen + blockLen * m` head steps; the rest below the live part is not read).

PER SPINE (`spineNN`): `¬ Ncfp.Normalizing tNN ∧ RoundLaw cNN p tNN`.  The certificate data (counter context,
base, live template, block, frame, transient) is specific to each term and enters
only through `checkNN`.

NOT CLAIMED.  Nothing about any term other than the `tNN` below, and nothing about the census class PERIODIC as
a whole (the census label is not formalised here).
`RoundLaw` describes the head run of the end node only; `tNN` itself may have a weak head normal form when the
path is not empty.  No statement here says that a term without a `spineNN` lacks a certificate.

-/

namespace PeriodicCerts
open ParityStack (Hd)
open StallLaw (Tm cl)
open RoundCert (Cert check)
open SpineLift (follow checkPath Below)

/-- What a checked certificate `c` at the end of the path `p` gives about `t`: the end node `v` exists and
is reached from `t` (`Below`), its head run is given for every round `r` (`RoundCert.run`), and every round
from counter `m` (any rotating entry `Z`, any rest `rs`) takes `frameLen + blockLen * m` head steps and leaves
`rs` at the bottom (`RoundCert.Cert.round`). -/
def RoundLaw (c : Cert) (p : List (Nat × Nat)) (t : Term) : Prop :=
  (∃ v, follow p t = some v ∧ Below t v ∧
    ∀ r, Hd (c.steps r) v (c.R (c.m0 + r) (c.stateAt v r).1 (c.stateAt v r).2)) ∧
  (∀ m (Z : Term) (rs : List Term),
    Hd (c.frameLen + c.blockLen * m) (c.R m Z rs) (c.R (m + 1) (c.roundOut m Z rs).1 (c.roundOut m Z rs).2))

/-- **Soundness, combined.**  If the path `p` runs in `t` and its end node passes `check c`, then `t` has no
normal form and the round law of `c` holds at that node. -/
theorem sound {c : Cert} {p : List (Nat × Nat)} {t : Term}
    (h : checkPath (fun v => check c v) p t = true) : ¬ Ncfp.Normalizing t ∧ RoundLaw c p t := by
  refine ⟨SpineLift.checkPath_sound (fun _ hv => RoundCert.endless hv) h, ?_⟩
  unfold checkPath at h
  cases hv : follow p t with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    have h' := h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨hb, hf⟩, _⟩, _⟩ := h'
    exact ⟨⟨v, hv, SpineLift.follow_sound hv, RoundCert.run h⟩, c.round hb hf⟩

/-- Open application, for the certificate data. -/
abbrev ap (f a : Tm) : Tm := .app f a

/-- `S(S(S(S(SS)S))S)SS`, path `[]`. -/
def t00 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S) ⬝ S ⬝ S

def c00 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 21
  m0 := 1
  z0 := S ⬝ S

theorem check00 : checkPath (fun v => check c00 v) [] t00 = true := by decide +kernel

/-- Spine 0: `S(S(S(S(SS)S))S)SS` has no normal form; the node at path `[]` has the round law of `c00`
(block 6 steps, frame 8 steps, transient 21 steps to counter 1). -/
theorem spine00 : ¬ Ncfp.Normalizing t00 ∧ RoundLaw c00 [] t00 := sound check00

/-- `S(S(S(S(SS)S)S))SS`, path `[]`. -/
def t01 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)) ⬝ S ⬝ S

def c01 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 31
  m0 := 1
  z0 := S ⬝ (S ⬝ S)

theorem check01 : checkPath (fun v => check c01 v) [] t01 = true := by decide +kernel

/-- Spine 1: `S(S(S(S(SS)S)S))SS` has no normal form; the node at path `[]` has the round law of `c01`
(block 6 steps, frame 8 steps, transient 31 steps to counter 1). -/
theorem spine01 : ¬ Ncfp.Normalizing t01 ∧ RoundLaw c01 [] t01 := sound check01

/-- `S(S(S(SS)S))(SS)SS`, path `[]`. -/
def t02 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ S) ⬝ S ⬝ S

def c02 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 14
  m0 := 0
  z0 := S

theorem check02 : checkPath (fun v => check c02 v) [] t02 = true := by decide +kernel

/-- Spine 2: `S(S(S(SS)S))(SS)SS` has no normal form; the node at path `[]` has the round law of `c02`
(block 6 steps, frame 19 steps, transient 14 steps to counter 0). -/
theorem spine02 : ¬ Ncfp.Normalizing t02 ∧ RoundLaw c02 [] t02 := sound check02

/-- `S(S(SS)(SS)S)SSS`, path `[]`. -/
def t03 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ S ⬝ S

def c03 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 9
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
  frameLen := 15
  fz := .x 2
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))]
  trLen := 12
  m0 := 1
  z0 := S

theorem check03 : checkPath (fun v => check c03 v) [] t03 = true := by decide +kernel

/-- Spine 3: `S(S(SS)(SS)S)SSS` has no normal form; the node at path `[]` has the round law of `c03`
(block 9 steps, frame 15 steps, transient 12 steps to counter 1). -/
theorem spine03 : ¬ Ncfp.Normalizing t03 ∧ RoundLaw c03 [] t03 := sound check03

/-- `S(S(SS))(S(SS))(SS)S`, path `[(6, 0), (5, 0), (4, 1), (2, 1)]`. -/
def t04 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c04 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))
  top := ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S) (.x 2)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (ap (.x 1) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S)) (.x 2)]
  frameLen := 21
  fz := .x 2
  fpush := [ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2)]
  trLen := 6
  m0 := 0
  z0 := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)

theorem check04 : checkPath (fun v => check c04 v) [(6, 0), (5, 0), (4, 1), (2, 1)] t04 = true := by decide +kernel

/-- Spine 4: `S(S(SS))(S(SS))(SS)S` has no normal form; the node at path `[(6, 0), (5, 0), (4, 1), (2, 1)]` has the round law of `c04`
(block 5 steps, frame 21 steps, transient 6 steps to counter 0). -/
theorem spine04 : ¬ Ncfp.Normalizing t04 ∧ RoundLaw c04 [(6, 0), (5, 0), (4, 1), (2, 1)] t04 := sound check04

/-- `S(S(SS))(S(SS))(SS)S`, path `[(6, 0), (5, 1), (2, 1)]`. -/
def t05 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c05 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S) (.x 2)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (ap (.x 1) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S)) (.x 2)]
  frameLen := 11
  fz := .x 2
  fpush := [ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2)]
  trLen := 5
  m0 := 1
  z0 := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)

theorem check05 : checkPath (fun v => check c05 v) [(6, 0), (5, 1), (2, 1)] t05 = true := by decide +kernel

/-- Spine 5: `S(S(SS))(S(SS))(SS)S` has no normal form; the node at path `[(6, 0), (5, 1), (2, 1)]` has the round law of `c05`
(block 5 steps, frame 11 steps, transient 5 steps to counter 1). -/
theorem spine05 : ¬ Ncfp.Normalizing t05 ∧ RoundLaw c05 [(6, 0), (5, 1), (2, 1)] t05 := sound check05

/-- `S(S(SS))(S(SS))(SS)S`, path `[(6, 1)]`. -/
def t06 : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c06 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))
  top := ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S) (.x 2)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (ap (.x 1) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S)) (.x 2)]
  frameLen := 16
  fz := .x 2
  fpush := [ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2)]
  trLen := 6
  m0 := 0
  z0 := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)

theorem check06 : checkPath (fun v => check c06 v) [(6, 1)] t06 = true := by decide +kernel

/-- Spine 6: `S(S(SS))(S(SS))(SS)S` has no normal form; the node at path `[(6, 1)]` has the round law of `c06`
(block 5 steps, frame 16 steps, transient 6 steps to counter 0). -/
theorem spine06 : ¬ Ncfp.Normalizing t06 ∧ RoundLaw c06 [(6, 1)] t06 := sound check06

/-- `S(S(SSS))S(S(SS))S`, path `[]`. -/
def t07 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

def c07 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 40
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 9
  m0 := 0
  z0 := S

theorem check07 : checkPath (fun v => check c07 v) [] t07 = true := by decide +kernel

/-- Spine 7: `S(S(SSS))S(S(SS))S` has no normal form; the node at path `[]` has the round law of `c07`
(block 14 steps, frame 40 steps, transient 9 steps to counter 0). -/
theorem spine07 : ¬ Ncfp.Normalizing t07 ∧ RoundLaw c07 [] t07 := sound check07

/-- `SSS(S(SS))(S(SS))S`, path `[]`. -/
def t08 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ S

def c08 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) .S
  blockLen := 3
  zn := .x 2
  push := [ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1))) .S]
  frameLen := 7
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) .S, ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) .S]
  trLen := 27
  m0 := 1
  z0 := S

theorem check08 : checkPath (fun v => check c08 v) [] t08 = true := by decide +kernel

/-- Spine 8: `SSS(S(SS))(S(SS))S` has no normal form; the node at path `[]` has the round law of `c08`
(block 3 steps, frame 7 steps, transient 27 steps to counter 1). -/
theorem spine08 : ¬ Ncfp.Normalizing t08 ∧ RoundLaw c08 [] t08 := sound check08

/-- `S(S(S(S(S(SS)S))))SSS`, path `[]`. -/
def t09 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)))) ⬝ S ⬝ S ⬝ S

def c09 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))
  top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (.x 1)
  blockLen := 5
  zn := cl (S ⬝ (S ⬝ S))
  push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 1)]
  frameLen := 6
  fz := cl (S ⬝ (S ⬝ S))
  fpush := [ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))))) (.x 0), ap (ap (.x 2) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))))) (.x 0)]
  trLen := 13
  m0 := 1
  z0 := S ⬝ (S ⬝ S)

theorem check09 : checkPath (fun v => check c09 v) [] t09 = true := by decide +kernel

/-- Spine 9: `S(S(S(S(S(SS)S))))SSS` has no normal form; the node at path `[]` has the round law of `c09`
(block 5 steps, frame 6 steps, transient 13 steps to counter 1). -/
theorem spine09 : ¬ Ncfp.Normalizing t09 ∧ RoundLaw c09 [] t09 := sound check09

/-- `S(S(S(S(S(SS)S))S)SS)`, path `[(0, 0)]`. -/
def t10 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S) ⬝ S ⬝ S)

def c10 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 21
  m0 := 1
  z0 := S ⬝ S

theorem check10 : checkPath (fun v => check c10 v) [(0, 0)] t10 = true := by decide +kernel

/-- Spine 10: `S(S(S(S(S(SS)S))S)SS)` has no normal form; the node at path `[(0, 0)]` has the round law of `c10`
(block 6 steps, frame 8 steps, transient 21 steps to counter 1). -/
theorem spine10 : ¬ Ncfp.Normalizing t10 ∧ RoundLaw c10 [(0, 0)] t10 := sound check10

/-- `S(S(S(S(S(SS)S)S))SS)`, path `[(0, 0)]`. -/
def t11 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)) ⬝ S ⬝ S)

def c11 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 31
  m0 := 1
  z0 := S ⬝ (S ⬝ S)

theorem check11 : checkPath (fun v => check c11 v) [(0, 0)] t11 = true := by decide +kernel

/-- Spine 11: `S(S(S(S(S(SS)S)S))SS)` has no normal form; the node at path `[(0, 0)]` has the round law of `c11`
(block 6 steps, frame 8 steps, transient 31 steps to counter 1). -/
theorem spine11 : ¬ Ncfp.Normalizing t11 ∧ RoundLaw c11 [(0, 0)] t11 := sound check11

/-- `S(S(S(S(SS)(SS))))SSS`, path `[]`. -/
def t12 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S ⬝ S ⬝ S

def c12 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S))
  top := ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 1)]
  frameLen := 2
  fz := .x 2
  fpush := []
  trLen := 4
  m0 := 0
  z0 := S

theorem check12 : checkPath (fun v => check c12 v) [] t12 = true := by decide +kernel

/-- Spine 12: `S(S(S(S(SS)(SS))))SSS` has no normal form; the node at path `[]` has the round law of `c12`
(block 5 steps, frame 2 steps, transient 4 steps to counter 0). -/
theorem spine12 : ¬ Ncfp.Normalizing t12 ∧ RoundLaw c12 [] t12 := sound check12

/-- `S(S(S(S(SS)))S)S(S(SS))`, path `[]`. -/
def t13 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c13 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  blockLen := 14
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))]
  frameLen := 29
  fz := .x 2
  fpush := [ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))]
  trLen := 44
  m0 := 1
  z0 := S

theorem check13 : checkPath (fun v => check c13 v) [] t13 = true := by decide +kernel

/-- Spine 13: `S(S(S(S(SS)))S)S(S(SS))` has no normal form; the node at path `[]` has the round law of `c13`
(block 14 steps, frame 29 steps, transient 44 steps to counter 1). -/
theorem spine13 : ¬ Ncfp.Normalizing t13 ∧ RoundLaw c13 [] t13 := sound check13

/-- `S(S(S(S(SS))S))(SS)SS`, path `[]`. -/
def t14 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)) ⬝ (S ⬝ S) ⬝ S ⬝ S

def c14 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 12
  m0 := 0
  z0 := S

theorem check14 : checkPath (fun v => check c14 v) [] t14 = true := by decide +kernel

/-- Spine 14: `S(S(S(S(SS))S))(SS)SS` has no normal form; the node at path `[]` has the round law of `c14`
(block 6 steps, frame 19 steps, transient 12 steps to counter 0). -/
theorem spine14 : ¬ Ncfp.Normalizing t14 ∧ RoundLaw c14 [] t14 := sound check14

/-- `S(S(S(S(SS)S))(SS))SS`, path `[]`. -/
def t15 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ S)) ⬝ S ⬝ S

def c15 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 15
  m0 := 0
  z0 := S

theorem check15 : checkPath (fun v => check c15 v) [] t15 = true := by decide +kernel

/-- Spine 15: `S(S(S(S(SS)S))(SS))SS` has no normal form; the node at path `[]` has the round law of `c15`
(block 6 steps, frame 19 steps, transient 15 steps to counter 0). -/
theorem spine15 : ¬ Ncfp.Normalizing t15 ∧ RoundLaw c15 [] t15 := sound check15

/-- `S(S(S(S(SS)S))(SS)SS)`, path `[(0, 0)]`. -/
def t16 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ S) ⬝ S ⬝ S)

def c16 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 14
  m0 := 0
  z0 := S

theorem check16 : checkPath (fun v => check c16 v) [(0, 0)] t16 = true := by decide +kernel

/-- Spine 16: `S(S(S(S(SS)S))(SS)SS)` has no normal form; the node at path `[(0, 0)]` has the round law of `c16`
(block 6 steps, frame 19 steps, transient 14 steps to counter 0). -/
theorem spine16 : ¬ Ncfp.Normalizing t16 ∧ RoundLaw c16 [(0, 0)] t16 := sound check16

/-- `S(S(S(S(SS)S))S)(SS)S`, path `[]`. -/
def t17 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S) ⬝ (S ⬝ S) ⬝ S

def c17 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 29
  m0 := 1
  z0 := S ⬝ S ⬝ S

theorem check17 : checkPath (fun v => check c17 v) [] t17 = true := by decide +kernel

/-- Spine 17: `S(S(S(S(SS)S))S)(SS)S` has no normal form; the node at path `[]` has the round law of `c17`
(block 6 steps, frame 8 steps, transient 29 steps to counter 1). -/
theorem spine17 : ¬ Ncfp.Normalizing t17 ∧ RoundLaw c17 [] t17 := sound check17

/-- `S(S(S(S(SS)S))S)SSS`, path `[]`. -/
def t18 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S) ⬝ S ⬝ S ⬝ S

def c18 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 21
  m0 := 1
  z0 := S ⬝ S

theorem check18 : checkPath (fun v => check c18 v) [] t18 = true := by decide +kernel

/-- Spine 18: `S(S(S(S(SS)S))S)SSS` has no normal form; the node at path `[]` has the round law of `c18`
(block 6 steps, frame 8 steps, transient 21 steps to counter 1). -/
theorem spine18 : ¬ Ncfp.Normalizing t18 ∧ RoundLaw c18 [] t18 := sound check18

/-- `S(S(S(S(SS)S)S))(SS)S`, path `[]`. -/
def t19 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c19 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 15
  m0 := 0
  z0 := S

theorem check19 : checkPath (fun v => check c19 v) [] t19 = true := by decide +kernel

/-- Spine 19: `S(S(S(S(SS)S)S))(SS)S` has no normal form; the node at path `[]` has the round law of `c19`
(block 6 steps, frame 19 steps, transient 15 steps to counter 0). -/
theorem spine19 : ¬ Ncfp.Normalizing t19 ∧ RoundLaw c19 [] t19 := sound check19

/-- `S(S(S(S(SS)S)S))SSS`, path `[]`. -/
def t20 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S) ⬝ S)) ⬝ S ⬝ S ⬝ S

def c20 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 31
  m0 := 1
  z0 := S ⬝ (S ⬝ S)

theorem check20 : checkPath (fun v => check c20 v) [] t20 = true := by decide +kernel

/-- Spine 20: `S(S(S(S(SS)S)S))SSS` has no normal form; the node at path `[]` has the round law of `c20`
(block 6 steps, frame 8 steps, transient 31 steps to counter 1). -/
theorem spine20 : ¬ Ncfp.Normalizing t20 ∧ RoundLaw c20 [] t20 := sound check20

/-- `S(S(S(SS)(SS)S)S)SS`, path `[]`. -/
def t22 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ S) ⬝ S ⬝ S

def c22 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 9
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
  frameLen := 15
  fz := .x 2
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))]
  trLen := 13
  m0 := 1
  z0 := S

theorem check22 : checkPath (fun v => check c22 v) [] t22 = true := by decide +kernel

/-- Spine 22: `S(S(S(SS)(SS)S)S)SS` has no normal form; the node at path `[]` has the round law of `c22`
(block 9 steps, frame 15 steps, transient 13 steps to counter 1). -/
theorem spine22 : ¬ Ncfp.Normalizing t22 ∧ RoundLaw c22 [] t22 := sound check22

/-- `S(S(S(SS)(SS)S)SSS)`, path `[(0, 0)]`. -/
def t23 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ S ⬝ S)

def c23 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 9
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
  frameLen := 15
  fz := .x 2
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))]
  trLen := 12
  m0 := 1
  z0 := S

theorem check23 : checkPath (fun v => check c23 v) [(0, 0)] t23 = true := by decide +kernel

/-- Spine 23: `S(S(S(SS)(SS)S)SSS)` has no normal form; the node at path `[(0, 0)]` has the round law of `c23`
(block 9 steps, frame 15 steps, transient 12 steps to counter 1). -/
theorem spine23 : ¬ Ncfp.Normalizing t23 ∧ RoundLaw c23 [(0, 0)] t23 := sound check23

/-- `S(S(S(SS)(SS)SS))SS`, path `[]`. -/
def t24 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S ⬝ S)) ⬝ S ⬝ S

def c24 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 9
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
  frameLen := 15
  fz := .x 2
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))]
  trLen := 13
  m0 := 1
  z0 := S

theorem check24 : checkPath (fun v => check c24 v) [] t24 = true := by decide +kernel

/-- Spine 24: `S(S(S(SS)(SS)SS))SS` has no normal form; the node at path `[]` has the round law of `c24`
(block 9 steps, frame 15 steps, transient 13 steps to counter 1). -/
theorem spine24 : ¬ Ncfp.Normalizing t24 ∧ RoundLaw c24 [] t24 := sound check24

/-- `S(S(S(SS))(S(SS))(SS)S)`, path `[(0, 0), (6, 0), (5, 1), (2, 1)]`. -/
def t25 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S)

def c25 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S) (.x 2)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (ap (.x 1) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S)) (.x 2)]
  frameLen := 11
  fz := .x 2
  fpush := [ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2)]
  trLen := 5
  m0 := 1
  z0 := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) ⬝ S)

theorem check25 : checkPath (fun v => check c25 v) [(0, 0), (6, 0), (5, 1), (2, 1)] t25 = true := by decide +kernel

/-- Spine 25: `S(S(S(SS))(S(SS))(SS)S)` has no normal form; the node at path `[(0, 0), (6, 0), (5, 1), (2, 1)]` has the round law of `c25`
(block 5 steps, frame 11 steps, transient 5 steps to counter 1). -/
theorem spine25 : ¬ Ncfp.Normalizing t25 ∧ RoundLaw c25 [(0, 0), (6, 0), (5, 1), (2, 1)] t25 := sound check25

/-- `S(S(S(SS))(S(SS))(SS)S)`, path `[(0, 0), (6, 1)]`. -/
def t26 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S)

def c26 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))
  top := ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S) (.x 2)
  blockLen := 5
  zn := .x 2
  push := [ap (ap (ap (.x 1) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) .S)) (.x 2)]
  frameLen := 16
  fz := .x 2
  fpush := [ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) .S) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2), ap (ap (ap (.x 0) .S) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) .S)) (.x 2)]
  trLen := 6
  m0 := 0
  z0 := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) ⬝ S)

theorem check26 : checkPath (fun v => check c26 v) [(0, 0), (6, 1)] t26 = true := by decide +kernel

/-- Spine 26: `S(S(S(SS))(S(SS))(SS)S)` has no normal form; the node at path `[(0, 0), (6, 1)]` has the round law of `c26`
(block 5 steps, frame 16 steps, transient 6 steps to counter 0). -/
theorem spine26 : ¬ Ncfp.Normalizing t26 ∧ RoundLaw c26 [(0, 0), (6, 1)] t26 := sound check26

/-- `S(S(S(SS)))S(S(SS))(SS)`, path `[]`. -/
def t27 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

def c27 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  blockLen := 14
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))]
  frameLen := 29
  fz := .x 2
  fpush := [ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))]
  trLen := 39
  m0 := 1
  z0 := S

theorem check27 : checkPath (fun v => check c27 v) [] t27 = true := by decide +kernel

/-- Spine 27: `S(S(S(SS)))S(S(SS))(SS)` has no normal form; the node at path `[]` has the round law of `c27`
(block 14 steps, frame 29 steps, transient 39 steps to counter 1). -/
theorem spine27 : ¬ Ncfp.Normalizing t27 ∧ RoundLaw c27 [] t27 := sound check27

/-- `S(S(S(SS))S)(SS)(SS)S`, path `[]`. -/
def t28 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S

def c28 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ S))
  top := ap (ap (ap (cl (S ⬝ S)) (.x 2)) (.x 0)) (.x 1)
  blockLen := 5
  zn := cl (S ⬝ S)
  push := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ S))) (.x 0))) (.x 1), ap (ap (.x 2) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ S)))) (.x 0))) (.x 1)]
  frameLen := 7
  fz := cl (S ⬝ S)
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 2) (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ S ⬝ (S ⬝ S))))) (.x 0)]
  trLen := 7
  m0 := 1
  z0 := S ⬝ S

theorem check28 : checkPath (fun v => check c28 v) [] t28 = true := by decide +kernel

/-- Spine 28: `S(S(S(SS))S)(SS)(SS)S` has no normal form; the node at path `[]` has the round law of `c28`
(block 5 steps, frame 7 steps, transient 7 steps to counter 1). -/
theorem spine28 : ¬ Ncfp.Normalizing t28 ∧ RoundLaw c28 [] t28 := sound check28

/-- `S(S(S(SS))SS)S(S(SS))`, path `[]`. -/
def t29 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c29 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 6
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S))) (.x 0))) (.x 1)
  push := [.x 2, ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 8
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 22
  m0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S))

theorem check29 : checkPath (fun v => check c29 v) [] t29 = true := by decide +kernel

/-- Spine 29: `S(S(S(SS))SS)S(S(SS))` has no normal form; the node at path `[]` has the round law of `c29`
(block 6 steps, frame 8 steps, transient 22 steps to counter 1). -/
theorem spine29 : ¬ Ncfp.Normalizing t29 ∧ RoundLaw c29 [] t29 := sound check29

/-- `S(S(S(SS)S))(SS)SSS`, path `[]`. -/
def t30 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S

def c30 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 14
  m0 := 0
  z0 := S

theorem check30 : checkPath (fun v => check c30 v) [] t30 = true := by decide +kernel

/-- Spine 30: `S(S(S(SS)S))(SS)SSS` has no normal form; the node at path `[]` has the round law of `c30`
(block 6 steps, frame 19 steps, transient 14 steps to counter 0). -/
theorem spine30 : ¬ Ncfp.Normalizing t30 ∧ RoundLaw c30 [] t30 := sound check30

/-- `S(S(S(SS)S))S(S(SS))S`, path `[]`. -/
def t31 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

def c31 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 44
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 6
  m0 := 0
  z0 := S

theorem check31 : checkPath (fun v => check c31 v) [] t31 = true := by decide +kernel

/-- Spine 31: `S(S(S(SS)S))S(S(SS))S` has no normal form; the node at path `[]` has the round law of `c31`
(block 14 steps, frame 44 steps, transient 6 steps to counter 0). -/
theorem spine31 : ¬ Ncfp.Normalizing t31 ∧ RoundLaw c31 [] t31 := sound check31

/-- `S(S(S(SSS)))S(S(SS))S`, path `[]`. -/
def t33 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

def c33 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  blockLen := 14
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))]
  frameLen := 26
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))]
  trLen := 40
  m0 := 1
  z0 := S

theorem check33 : checkPath (fun v => check c33 v) [] t33 = true := by decide +kernel

/-- Spine 33: `S(S(S(SSS)))S(S(SS))S` has no normal form; the node at path `[]` has the round law of `c33`
(block 14 steps, frame 26 steps, transient 40 steps to counter 1). -/
theorem spine33 : ¬ Ncfp.Normalizing t33 ∧ RoundLaw c33 [] t33 := sound check33

/-- `S(S(S(SSS))S(S(SS))S)`, path `[(0, 0)]`. -/
def t34 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S)

def c34 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 40
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 9
  m0 := 0
  z0 := S

theorem check34 : checkPath (fun v => check c34 v) [(0, 0)] t34 = true := by decide +kernel

/-- Spine 34: `S(S(S(SSS))S(S(SS))S)` has no normal form; the node at path `[(0, 0)]` has the round law of `c34`
(block 14 steps, frame 40 steps, transient 9 steps to counter 0). -/
theorem spine34 : ¬ Ncfp.Normalizing t34 ∧ RoundLaw c34 [(0, 0)] t34 := sound check34

/-- `S(S(S(SSS))S)S(S(SS))`, path `[]`. -/
def t35 : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c35 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 40
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 10
  m0 := 0
  z0 := S ⬝ (S ⬝ (S ⬝ S))

theorem check35 : checkPath (fun v => check c35 v) [] t35 = true := by decide +kernel

/-- Spine 35: `S(S(S(SSS))S)S(S(SS))` has no normal form; the node at path `[]` has the round law of `c35`
(block 14 steps, frame 40 steps, transient 10 steps to counter 0). -/
theorem spine35 : ¬ Ncfp.Normalizing t35 ∧ RoundLaw c35 [] t35 := sound check35

/-- `S(S(SS(SS)))S(S(SS))S`, path `[]`. -/
def t37 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

def c37 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  blockLen := 14
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))]
  frameLen := 27
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))]
  trLen := 21
  m0 := 1
  z0 := S

theorem check37 : checkPath (fun v => check c37 v) [] t37 = true := by decide +kernel

/-- Spine 37: `S(S(SS(SS)))S(S(SS))S` has no normal form; the node at path `[]` has the round law of `c37`
(block 14 steps, frame 27 steps, transient 21 steps to counter 1). -/
theorem spine37 : ¬ Ncfp.Normalizing t37 ∧ RoundLaw c37 [] t37 := sound check37

/-- `S(S(SS(SS))S)S(S(SS))`, path `[]`. -/
def t38 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c38 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 38
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 17
  m0 := 0
  z0 := S ⬝ (S ⬝ (S ⬝ S))

theorem check38 : checkPath (fun v => check c38 v) [] t38 = true := by decide +kernel

/-- Spine 38: `S(S(SS(SS))S)S(S(SS))` has no normal form; the node at path `[]` has the round law of `c38`
(block 14 steps, frame 38 steps, transient 17 steps to counter 0). -/
theorem spine38 : ¬ Ncfp.Normalizing t38 ∧ RoundLaw c38 [] t38 := sound check38

/-- `S(S(SS)(SS)S)SSSS`, path `[]`. -/
def t39 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S) ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S

def c39 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S)
  top := ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (.x 1)
  blockLen := 9
  zn := .x 2
  push := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 1), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1), ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (.x 1))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (.x 1))]
  frameLen := 15
  fz := .x 2
  fpush := [ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0)), ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ S) ⬝ (S ⬝ S))))) (.x 0))]
  trLen := 12
  m0 := 1
  z0 := S

theorem check39 : checkPath (fun v => check c39 v) [] t39 = true := by decide +kernel

/-- Spine 39: `S(S(SS)(SS)S)SSSS` has no normal form; the node at path `[]` has the round law of `c39`
(block 9 steps, frame 15 steps, transient 12 steps to counter 1). -/
theorem spine39 : ¬ Ncfp.Normalizing t39 ∧ RoundLaw c39 [] t39 := sound check39

/-- `S(S(SS)SSS)(SS)SS`, path `[]`. -/
def t40 : Term := S ⬝ (S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S) ⬝ (S ⬝ S) ⬝ S ⬝ S

def c40 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))
  top := ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))
  blockLen := 6
  zn := .x 2
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 1)))]
  frameLen := 19
  fz := .x 2
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))), ap (ap .S (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S ⬝ S))) (.x 0)))]
  trLen := 27
  m0 := 0
  z0 := S

theorem check40 : checkPath (fun v => check c40 v) [] t40 = true := by decide +kernel

/-- Spine 40: `S(S(SS)SSS)(SS)SS` has no normal form; the node at path `[]` has the round law of `c40`
(block 6 steps, frame 19 steps, transient 27 steps to counter 0). -/
theorem spine40 : ¬ Ncfp.Normalizing t40 ∧ RoundLaw c40 [] t40 := sound check40

/-- `S(S(SSS))(S(SS))(SS)S`, path `[]`. -/
def t41 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S) ⬝ S

def c41 : Cert where
  ctx := ap (cl (S ⬝ S)) (.x 0)
  base := S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))
  top := ap (ap (ap (cl (S ⬝ S)) (.x 1)) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (ap (.x 0) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))
  blockLen := 12
  zn := .x 2
  push := [ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))), ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))) (ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (.x 1) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (.x 1))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))]
  frameLen := 37
  fz := .x 2
  fpush := [ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))), ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))) (ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (ap (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (ap (cl (S ⬝ S)) (.x 0)) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (ap (ap (cl (S ⬝ S)) (.x 0)) (ap (cl (S ⬝ S)) (ap (cl (S ⬝ S)) (.x 0)))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))), ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))) (ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (.x 0) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))), ap (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))), ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))) (ap (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ S)) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))))), ap (ap (.x 0) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)))) (ap (cl (S ⬝ S)) (.x 0))) (cl (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ S))))))]
  trLen := 7
  m0 := 0
  z0 := S

theorem check41 : checkPath (fun v => check c41 v) [] t41 = true := by decide +kernel

/-- Spine 41: `S(S(SSS))(S(SS))(SS)S` has no normal form; the node at path `[]` has the round law of `c41`
(block 12 steps, frame 37 steps, transient 7 steps to counter 0). -/
theorem spine41 : ¬ Ncfp.Normalizing t41 ∧ RoundLaw c41 [] t41 := sound check41

/-- `S(S(SSS))S(S(SS))(SS)`, path `[]`. -/
def t42 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

def c42 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 40
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 9
  m0 := 0
  z0 := S ⬝ S

theorem check42 : checkPath (fun v => check c42 v) [] t42 = true := by decide +kernel

/-- Spine 42: `S(S(SSS))S(S(SS))(SS)` has no normal form; the node at path `[]` has the round law of `c42`
(block 14 steps, frame 40 steps, transient 9 steps to counter 0). -/
theorem spine42 : ¬ Ncfp.Normalizing t42 ∧ RoundLaw c42 [] t42 := sound check42

/-- `S(S(SSS))S(S(SS))SS`, path `[]`. -/
def t43 : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S

def c43 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 40
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)), ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (cl (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 9
  m0 := 0
  z0 := S

theorem check43 : checkPath (fun v => check c43 v) [] t43 = true := by decide +kernel

/-- Spine 43: `S(S(SSS))S(S(SS))SS` has no normal form; the node at path `[]` has the round law of `c43`
(block 14 steps, frame 40 steps, transient 9 steps to counter 0). -/
theorem spine43 : ¬ Ncfp.Normalizing t43 ∧ RoundLaw c43 [] t43 := sound check43

/-- `S(SS(SS))S(S(SS))(SS)`, path `[]`. -/
def t44 : Term := S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

def c44 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)
  base := S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (.x 2)
  blockLen := 14
  zn := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))
  push := [ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))), ap (ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))))) (ap (ap (.x 1) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)))), .x 2, ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 1))))) (.x 2)]
  frameLen := 38
  fz := ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))
  fpush := [ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))))) (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))), ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))), ap (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))) (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))))) (ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)))), .x 2, ap (ap (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (ap (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0)) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S)))))) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S))))) (.x 0))))) (.x 2)]
  trLen := 14
  m0 := 0
  z0 := S ⬝ S

theorem check44 : checkPath (fun v => check c44 v) [] t44 = true := by decide +kernel

/-- Spine 44: `S(SS(SS))S(S(SS))(SS)` has no normal form; the node at path `[]` has the round law of `c44`
(block 14 steps, frame 38 steps, transient 14 steps to counter 0). -/
theorem spine44 : ¬ Ncfp.Normalizing t44 ∧ RoundLaw c44 [] t44 := sound check44

/-- `S(SSS(S(SS))(S(SS))S)`, path `[(0, 0)]`. -/
def t45 : Term := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ S)

def c45 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) .S
  blockLen := 3
  zn := .x 2
  push := [ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1))) .S]
  frameLen := 7
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) .S, ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) .S]
  trLen := 27
  m0 := 1
  z0 := S

theorem check45 : checkPath (fun v => check c45 v) [(0, 0)] t45 = true := by decide +kernel

/-- Spine 45: `S(SSS(S(SS))(S(SS))S)` has no normal form; the node at path `[(0, 0)]` has the round law of `c45`
(block 3 steps, frame 7 steps, transient 27 steps to counter 1). -/
theorem spine45 : ¬ Ncfp.Normalizing t45 ∧ RoundLaw c45 [(0, 0)] t45 := sound check45

/-- `S(SSS(S(SS)))S(S(SS))`, path `[]`. -/
def t46 : Term := S ⬝ (S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ (S ⬝ (S ⬝ S))

def c46 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 3
  zn := .x 2
  push := [ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 7
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 18
  m0 := 1
  z0 := S ⬝ (S ⬝ (S ⬝ S))

theorem check46 : checkPath (fun v => check c46 v) [] t46 = true := by decide +kernel

/-- Spine 46: `S(SSS(S(SS)))S(S(SS))` has no normal form; the node at path `[]` has the round law of `c46`
(block 3 steps, frame 7 steps, transient 18 steps to counter 1). -/
theorem spine46 : ¬ Ncfp.Normalizing t46 ∧ RoundLaw c46 [] t46 := sound check46

/-- `SSS(S(SS))(S(SS))(SS)`, path `[]`. -/
def t47 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ S)

def c47 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) (.x 2)
  blockLen := 3
  zn := .x 2
  push := [ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1))) (.x 2)]
  frameLen := 7
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) (.x 2), ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) (.x 2)]
  trLen := 15
  m0 := 1
  z0 := S ⬝ S

theorem check47 : checkPath (fun v => check c47 v) [] t47 = true := by decide +kernel

/-- Spine 47: `SSS(S(SS))(S(SS))(SS)` has no normal form; the node at path `[]` has the round law of `c47`
(block 3 steps, frame 7 steps, transient 15 steps to counter 1). -/
theorem spine47 : ¬ Ncfp.Normalizing t47 ∧ RoundLaw c47 [] t47 := sound check47

/-- `SSS(S(SS))(S(SS))SS`, path `[]`. -/
def t48 : Term := S ⬝ S ⬝ S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ S

def c48 : Cert where
  ctx := ap (cl (S ⬝ (S ⬝ S))) (.x 0)
  base := S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))
  top := ap (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1)) .S
  blockLen := 3
  zn := .x 2
  push := [ap (ap (.x 1) (ap (ap (cl (S ⬝ (S ⬝ S))) (.x 0)) (.x 1))) .S]
  frameLen := 7
  fz := .x 2
  fpush := [ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S)))) (.x 0))) .S, ap (ap (.x 0) (ap (cl (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ S))))) (.x 0))) .S]
  trLen := 27
  m0 := 1
  z0 := S

theorem check48 : checkPath (fun v => check c48 v) [] t48 = true := by decide +kernel

/-- Spine 48: `SSS(S(SS))(S(SS))SS` has no normal form; the node at path `[]` has the round law of `c48`
(block 3 steps, frame 7 steps, transient 27 steps to counter 1). -/
theorem spine48 : ¬ Ncfp.Normalizing t48 ∧ RoundLaw c48 [] t48 := sound check48

end PeriodicCerts
