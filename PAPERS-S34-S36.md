# Lean index for papers S34, S35, S36

Branch `pure-s-launch`, tag `pure-s-return-2026-12-11` (commit `486f91d`).

All theorems below are in `#audit_clean` (`Ski/Audit.lean`), which admits only `propext` and `Quot.sound`.
Reproduce with `lake build` and read the log.

Conventions: `Hd n t u` is exactly `n` S-rule head steps from `t` to `u`, every earlier term having head `S`
(`ParityStack`). `K` and `I` have no rule in these runs. `on h l` is the head `h` applied to the entries `l`.
`un P = S (S (S S)) (S P)` is the unit and `tw e k` the tower of `k` units over `e` (`PausedCounter`).

## S34 — A Pure S Term Is Not Reborn in a Head Run on Opaque Inputs

| Paper | Lean |
|---|---|
| Lemma 1 (the prefix condition is preserved) | `Taint.good_step`, `Taint.good_hd` (`Good` with the taint `tb`: contains `K` or `I`) |
| Theorem 2 (Waldmann, Cor. 17) | `HeadRec.no_ground_loop` |
| the new terms of a step; the only new argument is `b c` | `Adjacency.occ_step`, `Adjacency.aocc_step`, `Adjacency.born` |
| Theorem 3 (1) | `NoQuine.never_arg` |
| Theorem 3 (2) | `NoQuine.no_pure_birth` |
| Corollary 4 (opaque inputs) | `NoQuine.opaqueArgs` |
| Without (ii): `S S S S` | `NoQuine.pure_parts_needed` |
| Without (ii), tainted inputs: `S S K (S S S S K) I` | `NoQuine.opaque_needed` |
| Without (i): `S K S S` | `NoQuine.prefix_needed` |

Not used in the paper: `NoQuine.no_open_piece`, `no_step7`, `hW_const`.

## S35 — A Two-Outcome Test in Pure S

| Paper | Lean |
|---|---|
| Lemma 1 (one unit against a handle) | `SlotLaw.lay`, `SlotLaw.lay_exit` |
| Lemma 2 (the compare) | `ReaderCompare.compare_le`, `ReaderCompare.compare_gt` |
| Lemma 3 (rebase); the unit layer `L` | `Rebase.rebase`; `Rebase.ul`, `Rebase.al` |
| Theorem 4 (the rebase conditional) | `Rebase.cond_lt`, `Rebase.cond_ge`, `Rebase.cond_zero` (`Rebase.ct`) |
| Theorem 5 (the slot law) | `SlotLaw.slot_law`, `SlotLaw.exit_law` |
| Theorem 6 (the round); the lead `Z_U(w)` | `SlotRound.round`, `SlotRound.exit`; `SlotRound.Zl` |
| Corollary 7 (rounds; the bounded search) | `SlotRound.rounds`, `SlotRound.search_r` (`SlotRound.Zn`, `SlotRound.st`) |
| the open paragraph's negative remark | `NoQuine.no_open_piece`, `NoQuine.no_step7` |

Calculations in the paper that are not Lean theorems: the rules (T) and (A) for arbitrary terms (Lean has (T) for
units, `PausedCounter.fire`); the closed form `17 j² + 64 j + 34`; the leaf count of the search's start; the remark
that more leads than `n − 2` change nothing.

## S36 — The Arrival Set of S with One Inert Atom Is Not Regular

| Paper | Lean |
|---|---|
| Definition 1 (arrival set, sink) | `ArrNotRegular.Arr`, `ArrNotRegular.Sink` |
| Definition 2 (automaton, recognises, regular) | `ArrNotRegular.FinAlg`, `FinAlg.eval`, `FinAlg.Rec` |
| rules (R1)–(R4) | `ReaderCompare.r1_take`, `r1_unit`, `r1_handle`, `r1_bottom_handle` |
| Lemma 3 (comparison) | `ReaderCompare.compare_le`, `compare_gt` (the claim in its proof: `ReaderCompare.walk`) |
| Lemma 4 (the witness family) | `ArrNotRegular.arr_iff` (`arr_le`, `not_arr_gt`, `fam`) |
| `Ω = F_8` | `ArrNotRegular.F`, `ArrNotRegular.om_eq` |
| Lemma 5 (sinks) | `ArrNotRegular.sink_I`, `sink_of_no_hnf`, `sink_om` |
| Theorem 6 | `ArrNotRegular.arr_not_regular_SK`, `arr_not_regular'`; with `I` as the sink: `arr_not_regular` |

"Regular" is defined by a finite deterministic bottom-up tree automaton (`FinAlg`); the textbook equivalence with
other definitions is not formalised and not used.

S37 (the backward chain of predecessor sets) is backed by `Ski/Koopman.lean`, which uses `ArrNotRegular.arr_not_regular`; see its row in `README.md`.

## What these modules do not say

No claim of universality. No loop by a fixed program: `SlotRound.search_r` is a search whose bound is paid for in the
start term. The self-reproducing continuation for the arguments the rounds actually supply (pure terms that may be
fired) is neither built nor excluded; `NoQuine` excludes it only for opaque inputs.
