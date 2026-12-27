# papermap: papers S1–S54 and their Lean declarations

| file | what it is |
|---|---|
| `theorem-map.json` | the data: per paper, each numbered statement, its status, and the declarations the paper cites for it |
| `errata.json` | defects found in the papers' citations of Lean |
| `render.py` | renders the two files above into `../PAPERS.md` and `../Ski/PaperMap.lean`; reads nothing else |
| `extract/` | how `theorem-map.json` was produced (see below) |

## What enforces what

- `lake build` elaborates `Ski/PaperMap.lean`, which the root module imports. It fails if a cited
  declaration no longer resolves or depends on an axiom other than `propext` and `Quot.sound`.
- `scripts/gates.sh` re-runs `render.py` into a scratch directory and fails if `PAPERS.md` or
  `Ski/PaperMap.lean` differs from its output, or if `Ski.lean` stops importing the module.

Neither check says that a declaration states what the paper's statement says. `PAPERS.md` lists
what the map does not claim.

## Changing the map

Edit `theorem-map.json` (or `errata.json`), run `python3 papermap/render.py`, and commit the three
files together. When a cited declaration is renamed, the build fails at its line in
`Ski/PaperMap.lean`: update the name in `theorem-map.json` and add a line to `errata.json` saying
what the paper still calls it. Do not repoint a paper's citation silently.

## How the data was produced (2026-12-27)

The extraction was run once, from a snapshot of `Ski/` at the commit named in `theorem-map.json`
and the paper sources at the commit named there. It is recorded so that it can be repeated and
audited; it is not part of any gate.

1. `extract/index.py` lists the declarations of `Ski/*.lean` with their namespaces, and the names
   and modules covered by the gate files (`*Audit.lean`). Its parser is approximate; the kernel
   check in `Ski/PaperMap.lean`, not this index, is what establishes that a name exists.
2. `extract/papers.py` collects from each paper the tokens inside `\lean{…}` and `\texttt{…}` and
   in `%%` header comments, and resolves them to declarations: by full name, or by a unique
   suffix. A bare English word in a header comment is not counted. `extract/overrides.json` holds
   the hand decisions: names with several candidates, false matches to drop, and names that are
   not in the repository.
3. `extract/stmt.py` attaches names to statements: those inside a statement environment or on its
   row of the paper's header map, then those in the proof that follows it or in a sentence or
   table row that refers to it. Theorem numbers come from the `.aux` file of a build of each paper.
4. `extract/readings/*.json`: for the 169 theorem-like statements left without a name, a reader
   went through the paper and recorded what the paper says (linked, partial, not mechanized, or
   silent), with the line and a quotation for each. One reading was downgraded by hand where the
   link was indirect.
5. `extract/generate.py` merges these into `theorem-map.json`.

The scripts take the snapshot directory as an argument and expect its layout (`lean/Ski`,
`papers/*.tex`, `aux/*.aux`); they are kept as a record of method and would need the same layout
to run again.
