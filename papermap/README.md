# papermap: papers S1–S54 and their Lean declarations

| file | what it is |
|---|---|
| `theorem-map.json` | the data: per paper, each numbered statement, its status, and the declarations the paper cites for it |
| `errata.json` | defects found in the papers' citations of Lean |
| `expect.json` | the counts the map must have; the renderer refuses to run if they differ |
| `render.py` | renders the three files above into `../PAPERS.md` and `../Ski/PaperMap.lean`; reads nothing else |
| `extract/` | how `theorem-map.json` was produced (see below); a record, not a gate |

## What enforces what

- `lake build` elaborates `Ski/PaperMap.lean`, which the root module imports. It fails if a cited
  declaration no longer resolves or depends on an axiom other than `propext` and `Quot.sound`.
- `render.py` refuses to render if a row marked linked has no declaration, or if the counts of
  papers, statements, declarations, theorems or any status differ from `expect.json`. So the map
  cannot lose rows or declarations unless `expect.json` is edited in the same change.
- `scripts/gates.sh` and the workflow `.github/workflows/papermap.yml` re-run `render.py` into a
  scratch directory and fail if `PAPERS.md` or `Ski/PaperMap.lean` differs from its output. The
  workflow exists because the main CI skips a change that touches only `.md` files.

What nothing enforces:

- that a declaration states what the paper's statement says;
- that a status or a link in `theorem-map.json` is right: that rests on the readings recorded in
  `extract/` and on review of the diff;
- that the import in `Ski.lean` is live: `gates.sh` looks for the line `import Ski.PaperMap` as
  text and would be fooled by a block comment around it.

## Changing the map

Edit `theorem-map.json` (and `errata.json`, `expect.json` as needed), run
`python3 papermap/render.py`, and commit the generated files with the data. When a cited
declaration is renamed, the build fails at its line in `Ski/PaperMap.lean`: update the name in
`theorem-map.json` and add a line to `errata.json` saying what the paper still calls it. Do not
repoint a paper's citation silently.

## How the data was produced (2026-12-27)

The extraction was run once, on a snapshot of `Ski/` and of the paper sources at the commits named
in `theorem-map.json`. Its scripts are kept so that the method can be audited. They expect the
snapshot's layout (`lean/Ski`, `papers/*.tex` with `\input` files appended, `aux/*.aux`,
`assign/` = `extract/readings/`, `verify/` = `extract/verified/`, `overrides.json`) and are not
run by any gate.

1. `extract/index.py` lists the declarations of `Ski/*.lean` with their namespaces and kinds, and
   the names covered by the gate files: those named in a `#…audit_clean` command of a
   `*Audit.lean` file, and the theorems of the modules those files audit whole (four of these
   module names are written into the script). The parser is approximate. It is used to resolve
   names and to mark with a dagger the declarations no gate file named; the kernel check in
   `Ski/PaperMap.lean`, not this index, establishes that a name exists.
2. `extract/papers.py` collects from each paper the tokens inside `\lean{…}` and `\texttt{…}`
   (after expanding the paper's own macros that stand for names) and in `%%` header comments. A
   token is resolved to a declaration by its full name or by a unique suffix; when several
   declarations match, the one in a namespace or module the paper mentions is taken if it is the
   only such one. Dropped without a record: a short list of stop words (tactic and axiom names,
   `Nat`, `Term`, …), tokens under three characters, and bare words that occur only in a header
   comment. Recorded per paper as *not mapped*, with the reason: a token written as a Lean name
   that is not found, or that has several candidates. `extract/overrides.json` holds the hand
   decisions: which candidate an ambiguous name means, false matches to exclude, and names that
   are not in the repository.
3. `extract/stmt.py` finds the statements: every environment the paper declares with
   `\newtheorem` (starred ones included) whose printed name begins with Theorem, Lemma,
   Proposition, Corollary, Definition, Conjecture or Question. A definition, conjecture or
   question appears in the map only if a declaration is attached to it. Numbers come from the
   `.aux` file of a build of each paper. A name is attached mechanically when it stands inside
   the statement environment, on the statement's row of the header-comment map, or inside a
   `proof` environment that immediately follows the statement. Names that merely stand in a
   sentence or table row after a reference to the statement are only *candidates*.
4. `extract/verified/*.json`: every candidate of step 3 (351 names on 125 statements) was checked
   against the paper by a reader, who recorded for each whether the paper attaches it to that
   statement, to another one, or to none, with the line and a quotation, and added links the same
   passage makes that the mechanical pass had missed. Only verified links enter the map. For S10
   the reader session failed; its 69 candidates come from a description list with one item per
   statement and were checked against that list directly.
5. `extract/readings/*.json`: for the theorem-like statements that had no name after the first
   mechanical pass, a reader recorded what the paper says: linked, partial, not mechanized, or
   silent. Every entry except the silent ones has a line and a quotation. A reading is used only
   for a statement that still has no link after steps 3 and 4, and a name that step 4 rejected for
   a statement is not taken from a reading either.
6. `extract/generate.py` merges these into `theorem-map.json`. It changes a reading's status in
   two cases: "linked" or "partial" with no declaration in `Ski/` becomes "claimed, unnamed", or
   "cited, missing" if the paper names declarations that are not in `Ski/`. Two judgments were
   changed by hand where a reader's link was indirect (S33 `lem:empty`, S20 `HnfS.fold_wsteps`).
   By the rule of step 5, S18 `cor:nohnf` lost three names that the paper lists without tying them
   to the corollary.

The readers were language-model sessions working from a written brief. Their judgments are
recorded with their evidence so that each can be checked; they are not proofs.
