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
- `render.py` refuses to render if a statement has no evidence or an unknown status, or if the
  counts of papers, statements, declarations, theorems or any status differ from `expect.json`.
  So the map cannot lose rows or declarations, or change a total, unless `expect.json` is edited
  in the same change.
- `scripts/gates.sh` and the workflow `.github/workflows/papermap.yml` re-run `render.py` into a
  scratch directory and fail if `PAPERS.md` or `Ski/PaperMap.lean` differs from its output. The
  workflow exists because the main CI skips a change that touches only `.md` files.

What nothing enforces:

- that a declaration states what the paper's statement says;
- that a status or a role in `theorem-map.json` is right: that rests on the readings recorded in
  `extract/status/` and on review of the diff;
- that the import in `Ski.lean` is live: `gates.sh` looks for the line `import Ski.PaperMap` as
  text and would be fooled by a block comment around it.

## Changing the map

Edit `theorem-map.json` (and `errata.json`, `expect.json` as needed), run
`python3 papermap/render.py`, and commit the generated files with the data. When a cited
declaration is renamed, the build fails at its line in `Ski/PaperMap.lean`: update the name in
`theorem-map.json` and add a line to `errata.json` saying what the paper still calls it. Do not
repoint a paper's citation silently.

## How the data was produced (December 2026)

The extraction was run once, on a snapshot of `Ski/` and of the paper sources at the commits named
in `theorem-map.json`. Its scripts and the readers' records are kept so that the method can be
audited. The scripts expect the snapshot's layout (`lean/Ski`, `papers/*.tex` with `\input` files
appended, `aux/*.aux`, `assign/` = `extract/readings/`, `verify/` = `extract/verified/`,
`status/` = `extract/status/`, `overrides.json`) and are not run by any gate.

The rule of the map: **the status of a statement comes from what the paper says about it, never from
the presence of a Lean name.** Steps 1–5 only propose candidate names; step 6 decides.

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
   `Nat`, `Term`, …), tokens under three characters, bare words that occur only in a header
   comment, and header-comment tokens that match no declaration. Recorded per paper as *not
   mapped*, with the reason: a token written as a Lean name in the paper's text that is not found
   or has several candidates. `extract/overrides.json` holds the hand decisions: which candidate
   an ambiguous name means, false matches to exclude, and names that are not in the repository.
3. `extract/stmt.py` finds the statements: every environment the paper declares with
   `\newtheorem` (starred ones included) whose printed name begins with Theorem, Lemma,
   Proposition, Corollary, Definition, Conjecture or Question. A definition, conjecture or
   question appears in the map only if a declaration is attached to it. Numbers come from the
   `.aux` file of a build of each paper. Candidate names for a statement: those inside the
   statement environment, on its row of the header-comment map, inside a `proof` environment that
   immediately follows it, or in a sentence or table row after a reference to it.
4. `extract/readings/*.json` and `extract/verified/*.json` are two earlier rounds of reading, kept
   as a record: the first asked what the paper says of statements that had no candidate, the
   second checked each of 351 sentence-or-table candidates against the paper (189 belonged to
   the statement proposed, 99 to another statement, 63 to none). For S10 the reader session
   failed; its candidates come from a description list with one item per statement and were
   checked against that list directly.
5. `extract/generate.py` merges steps 1–4 into a list of candidates per statement.
6. `extract/status/*.json`: a reader went through every paper and recorded, for every statement,
   what the paper says (in Lean; in part, and which part; not in Lean; machine-checked outside
   the repository; not said), the role of each candidate (states the result; cited in support;
   mentioned only to disclaim it; wrong), names the paper attaches that the candidates lacked,
   and a line and a quotation as evidence. The brief told the readers to read the paper's scope
   passages first, not to link by similarity of names, and to choose the weaker claim when
   unsure. `extract/final.py` takes status, roles, evidence and notes from these records alone
   (the list of statements, their numbers and titles, and the names attached to no statement
   come from step 5). A statement without a record is an error. A name marked disclaimed is
   attached to no statement; a name marked wrong that no statement uses is dropped from the map.
   The README shipped with a paper (S18–S50 have one) counts as the paper's word; a first pass
   did not read them, and the eight papers it affected were read again with them.

Limits of the method, stated plainly:

- The readers were language-model sessions working from a written brief. Their judgments are
  recorded with evidence so that each can be checked; they are not proofs, and an independent
  hostile review of an earlier draft found a status column that contradicted its sources, which
  is why step 6 exists.
- Where a paper lists several names for a statement without telling them apart, in some papers
  the reader read the Lean statements to decide which state the result and which support it;
  elsewhere they are listed together as stating the result. The note on the row says which.
  Where a paper lists names for several statements together, they are given as support.
- "In part" is used both where the paper says so and where the reader, having read the Lean
  statement the paper names, found it narrower than the printed statement; the note says which.
- A header comment (`%%`) in a paper's source counts as the paper's word; the evidence says when
  a link rests on a comment alone. Where the header and the printed text disagree (S6), the
  printed text was followed and the disagreement is in `errata.json`.
