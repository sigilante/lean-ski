import Ski.FinBTSlaw
import Ski.FinBTSem
open Term

/-!
# Half (A) of the FIN_BT structure theorem

For every closed pure-S term `t`: if the 226-state S-algebra `M_d` rejects `t`
(`isAcc (foldM t) = false`), then the Böhm tree of `t` is not finite (`¬ FinBT t`).  So rejection by
`M_d` is a decidable, sound certificate of an infinite Böhm tree.  Pencil proof:
`notes/UNIV-STRUCT-AUTO.md` §5; table `notes/checks/univ/au_logs/lstar_d.json`, generator
`notes/checks/univ/lean_gen_md.py`.

The table conditions are kernel-checked (`FinBTK/`, `FinBTSlaw`); the argument is in `FinBTSem`.
Premises: S1 (`HnfSound.sound`).  Scope: the converse, half (B) (`M_d` accepts ⇒ finite Böhm tree),
is open; see `notes/UNIV-STRUCT.md`.
-/

namespace MD
open HnfS

/-- All table conditions hold (kernel-checked in `FinBTK/`). -/
theorem checks : Checks :=
  ⟨slawChunk_all, colsRow_all, closedRow_all, homRow_all, acc2Row_all⟩

/-- `M_d` is an S-model: `s·a·b·c = a·c·(b·c)` on all 226³ triples. -/
theorem md_slaw {a b c : Nat} (ha : a < 226) (hb : b < 226) (hc : c < 226) :
    τ (τ (τ 0 a) b) c = τ (τ a c) (τ b c) := slaw checks ha hb hc

/-- The fold into `M_d` is invariant under weak reduction. -/
theorem md_wsteps {t u : Term} (ht : PureS t) (h : WSteps t u) : foldM u = foldM t :=
  wsteps_foldM checks h ht

/-- S1's 38-block model is a quotient of `M_d`. -/
theorem md_block {t : Term} (ht : PureS t) : fold t = φM (foldM t) := fold_eq checks ht

/-- **Half (A) of the FIN_BT structure theorem.**  If `M_d` rejects a closed pure-S term, its Böhm
tree is infinite. -/
theorem half_a {t : Term} (ht : PureS t) (hr : isAcc (foldM t) = false) : ¬ FinBT t :=
  half_a_of checks ht hr

end MD
