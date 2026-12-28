#!/usr/bin/env bash
# Repository discipline gates, after lean-nock's.  Exits nonzero on the first
# violation.  Ski/Audit.lean enforces the axiom footprints at build time; these
# gates catch what elaboration cannot see.
set -uo pipefail
fail=0
note() { printf '  %s\n' "$*"; }
bad()  { printf 'GATE FAILURE: %s\n' "$*"; fail=1; }

# Every Lean source in the three projects: the core, coverage/ and zk/.
SRC="Ski/ Main.lean Ski.lean coverage/SkiCoverage coverage/SkiCoverage.lean zk/SkiZk zk/SkiZk.lean"

echo "== gate 1: no sorry, no axiom declarations, no native_decide =="
if grep -rnE '(^|[^`[:alnum:]_])sorry([^[:alnum:]_]|$)' $SRC 2>/dev/null \
     | grep -v '`' | grep -vE '^[^:]+:[0-9]+: *--' | grep -q .; then
  bad "sorry found"
fi
if grep -rn '^axiom' $SRC 2>/dev/null | grep -q .; then bad "axiom declaration found"; fi
if grep -rn 'native_decide' $SRC 2>/dev/null | grep -v '`' | grep -q .; then
  bad "native_decide found (no bridge module exists yet)"
fi
[ $fail -eq 0 ] && note "ok"

echo "== gate 2: no panic!, no partial def =="
if grep -rn 'panic!' $SRC 2>/dev/null | grep -v '`' | grep -q .; then bad "panic! found"; fi
if grep -rnE '^[[:space:]]*(private |protected )?partial def' $SRC 2>/dev/null | grep -q .; then
  bad "partial def found"
fi
[ $fail -eq 0 ] && note "ok — every function is total"

echo "== gate 3: generated modules match the generator =="
# The generated set: four core modules and the coverage project's sources.
# The generator runs into a scratch copy of the tree's generated files;
# the committed files are compared against its output and always restored,
# so a gate never rewrites the tree.
gen_core="Ski/Scott.lean Ski/Corpus.lean Ski/Table.lean Ski/Source.lean"
# SKILARK_PY names SKIlark's Python, as in release/produce.sh; emit.py finds
# the checkout through SKILARK, default the directory two levels above it.
SKILARK_PY=${SKILARK_PY:-$HOME/SKIlark/.venv/bin/python}
SKILARK=${SKILARK:-$(dirname "$(dirname "$(dirname "$SKILARK_PY")")")}
if [ -x "$SKILARK_PY" ]; then
  tmp=$(mktemp -d)
  mkdir -p "$tmp/committed/Ski" "$tmp/committed/coverage"
  for f in $gen_core; do /bin/cp "$f" "$tmp/committed/$f"; done
  /bin/cp -R coverage/SkiCoverage coverage/SkiCoverage.lean "$tmp/committed/coverage/"
  if SKILARK="$SKILARK" "$SKILARK_PY" scripts/emit.py >/dev/null 2>&1; then
    mkdir -p "$tmp/emitted/Ski" "$tmp/emitted/coverage"
    for f in $gen_core; do /bin/cp "$f" "$tmp/emitted/$f"; done
    /bin/cp -R coverage/SkiCoverage coverage/SkiCoverage.lean "$tmp/emitted/coverage/"
    if diff -r -q "$tmp/committed" "$tmp/emitted" >/dev/null; then
      note "ok — Scott, Corpus, Table, Source and the coverage project are what emit.py emits"
    else
      diff -r -q "$tmp/committed" "$tmp/emitted" | sed 's/^/  /'
      bad "generated modules differ from scripts/emit.py's output"
    fi
  else
    bad "scripts/emit.py failed"
  fi
  # restore the committed files exactly
  for f in $gen_core; do /bin/cp "$tmp/committed/$f" "$f"; done
  /bin/rm -rf coverage/SkiCoverage
  /bin/cp -R "$tmp/committed/coverage/SkiCoverage" coverage/
  /bin/cp "$tmp/committed/coverage/SkiCoverage.lean" coverage/SkiCoverage.lean
  /bin/rm -rf "$tmp"
else
  note "skipped — skijack not available here; generated modules taken as committed"
fi

echo "== gate 4: every jetted corpus table passes the jet checker =="
# lake exe jetcost runs each corpus term jetted at the licensed roots and
# checks the table with Air.checkJA; it exits nonzero on any rejection or
# a value whose head and arity differ from the plain run's.
if lake exe jetcost >/dev/null 2>&1; then
  note "ok — Air.checkJA accepts every jetted corpus table"
else
  bad "lake exe jetcost failed"
fi

echo "== gate 5: the Rust corpus circuit is the Lean circuit =="
# ski-air export-base prints the three AIRs the verifier builds for a term,
# as Plonky3's symbolic builder records them; lake exe circuit compare checks
# they have the normal forms of Circuit.baseAirs, the hypothesis of
# Circuit.export_sound and Circuit.export_complete.  A doctored export must
# be refused.
# Its inputs are generated here, not read from the gitignored bench
# directories: the corpus terms (ski-air's own `IK` and `SKKS`, and
# `sumto_us` from the corpus dump), and the Sudoku and hidden-term
# statements (`lake exe sudoku emit`, `lake exe witness emit`, which write
# the files bench/plonky3/sudoku and bench/plonky3/witness hold).
ski=bench/plonky3/target/release/ski-air
gen=$(mktemp -d)
if command -v cargo >/dev/null 2>&1 \
   && (cd bench/plonky3 && cargo build --release >/dev/null 2>&1) \
   && lake build circuit sudoku witness jets composed skilark entropy >/dev/null 2>&1; then
  if ! { lake env lean --run bench/Dump.lean > "$gen/corpus.txt" \
         && lake exe sudoku emit "$gen/sudoku" >/dev/null \
         && lake exe witness emit "$gen/witness" >/dev/null \
         && mkdir -p "$gen/p2" && lake exe composed emit-p2 "$gen/p2" >/dev/null \
         && lake exe composed emit-handoff "$gen/p2" >/dev/null \
         && lake exe composed emit-p2chain "$gen/p2" >/dev/null \
         && mkdir -p "$gen/c" && lake exe composed emit "$gen/c" >/dev/null \
         && lake exe skilark emit release/skilark/split8/source.ski 8 200 123 77 17 18 "$gen/sk" >/dev/null; }; then
    bad "gate 5's inputs could not be generated"
  fi
  exp=$(mktemp)
  for f in skks ik sumto_us; do
    case $f in
      skks) t='```SKKS' ;;
      ik) t='`IK' ;;
      *) t=$(awk -v n="$f" '$1 == n { print $3 }' "$gen/corpus.txt") ;;
    esac
    if [ -n "$t" ] && "$ski" export-base "$t" > "$exp" && .lake/build/bin/circuit compare "$exp" | tail -1 | grep -q '^MATCH'; then
      note "ok — $f: the Rust circuit is Circuit.baseAirs"
    else
      bad "$f: the Rust circuit differs from Circuit.baseAirs"
    fi
  done
  for f in or and; do
    if "$ski" export-composed "release/composed/$f/public.txt" > "$exp.c" \
       && .lake/build/bin/circuit compare-composed "$exp.c" | tail -1 | grep -q '^MATCH'; then
      note "ok — composed $f: the Rust circuit is Circuit.compAirs"
    else
      bad "composed $f: the Rust circuit differs from Circuit.compAirs"
    fi
  done
  for f in neg sat; do
    if "$ski" export-witness "$gen/witness/$f/public.txt" > "$exp.c" \
       && .lake/build/bin/circuit compare-witness "$exp.c" | tail -1 | grep -q '^MATCH'; then
      note "ok — witness $f: the Rust circuit is Circuit.witAirs"
    else
      bad "witness $f: the Rust circuit differs from Circuit.witAirs"
    fi
  done
  if "$ski" export-sudoku "$gen/sudoku/public.txt" > "$exp.c" \
     && .lake/build/bin/circuit compare-sudoku "$exp.c" | tail -1 | grep -q '^MATCH'; then
    note "ok — sudoku: the Rust circuit is Circuit.sudAirs"
  else
    bad "sudoku: the Rust circuit differs from Circuit.sudAirs"
  fi
  if "$ski" export-p2 > "$exp.c" && .lake/build/bin/circuit compare-p2 "$exp.c" | tail -1 | grep -q '^MATCH'; then
    note "ok — p2: the Rust Poseidon2 table is P2Air.p2Air"
  else
    bad "p2: the Rust Poseidon2 table differs from P2Air.p2Air"
  fi
  if "$ski" export-compp "$gen/p2/p2pre.public.txt" > "$exp.c" \
     && .lake/build/bin/circuit compare-compp "$exp.c" | tail -1 | grep -q '^MATCH'; then
    note "ok — composed p2pre: the Rust circuit is Circuit.compPAirs"
  else
    bad "composed p2pre: the Rust circuit differs from Circuit.compPAirs"
  fi
  for f in handoff1 handoff2; do
    if "$ski" export-compp "$gen/p2/$f.public.txt" > "$exp.c" \
       && .lake/build/bin/circuit compare-compp "$exp.c" | tail -1 | grep -q '^MATCH'; then
      note "ok — composed $f (p2commit): the Rust circuit is Circuit.compPAirsG"
    else
      bad "composed $f (p2commit): the Rust circuit differs from Circuit.compPAirsG"
    fi
  done
  if "$ski" export-compp "$gen/p2/p2chain.public.txt" > "$exp.c" \
     && .lake/build/bin/circuit compare-compp "$exp.c" | tail -1 | grep -q '^MATCH'; then
    note "ok — composed p2chain (two jet calls): the Rust circuit is Circuit.compPAirsG"
  else
    bad "composed p2chain (two jet calls): the Rust circuit differs from Circuit.compPAirsG"
  fi
  if lake exe composed chain-p2 "$gen/p2/handoff1.public.txt" "$gen/p2/handoff2.public.txt" | grep -q '^CHAIN OK'; then
    note "ok — the hand-off's two statements meet P2Commit.chainB"
  else
    bad "the hand-off's two statements fail P2Commit.chainB"
  fi
  # The provers' traces against Lean's honest tables, as each circuit's
  # completeness proof builds them, and their blinding against each
  # transcript theorem's view (Ski/ZK/Blocks.lean).  Each statement's dump
  # and checks are a lane of their own, writing to their own directory; the
  # lanes run at once (each peaks under 1.5 GiB) and their reports print in
  # order.  They call the built executables, not `lake exe`, so no two Lake
  # processes contend for the build.
  B=.lake/build/bin
  # compp.rs's unblinded traces of each run agree with Lean's model of the
  # honest tables (Ski/Circuit/CompPHonest.lean): the shapes, and every row
  # of the CPU, the Poseidon2, witness and memory tables; its blinded
  # traces are those blinded as Circuit.compPViewN blinds them; and no
  # private table's published terminal matches a guess from the true
  # witness, while each does unblinded.  The hand-off's two runs share one
  # witness.
  lane_p2() {
    local n=$1 w=$2
    if "$ski" compp-dump "$gen/p2/$n.public.txt" "$gen/p2/$w.witness.txt" "$gen/p2/dump-$n" > /dev/null \
       && "$B/composed" check-p2-tables "$gen/p2/$n.public.txt" "$gen/p2/dump-$n" | grep -q '^OK'; then
      note "ok — $n: compp.rs's traces are Lean's model of the honest tables"
    else
      bad "$n: compp.rs's traces differ from Lean's model of the honest tables"
    fi
    if [ -d "$gen/p2/dump-$n" ] \
       && "$B/composed" check-p2-blind "$gen/p2/dump-$n" | grep -q '^OK'; then
      note "ok — $n: compp.rs's blinded traces are its honest ones blinded as compPViewN blinds them"
    else
      bad "$n: compp.rs's blinded traces are not compPViewN's blinding"
    fi
    if "$ski" compp-guess "$gen/p2/$n.public.txt" "$gen/p2/$w.witness.txt" 2>&1 \
         | grep -q '^the guess test passes'; then
      note "ok — $n: every private table's terminal hides the witness (compp-guess)"
    else
      bad "$n: the guess test fails"
    fi
  }
  # The composed circuit, the hidden-term circuit and Sudoku.
  lane_c() {
    local f
    for f in or and; do
      if "$ski" composed-dump "$gen/c/$f/public.txt" "$gen/c/$f/witness.txt" "$gen/dump-c-$f" > /dev/null \
         && "$B/composed" check-c-tables "$gen/c/$f/public.txt" "$gen/dump-c-$f" | grep -q '^OK' \
         && "$B/composed" check-c-blind "$gen/dump-c-$f" | grep -q '^OK'; then
        note "ok — composed $f: composed.rs's traces agree with Lean's honest tables, blinded as compViewN blinds them"
      else
        bad "composed $f: composed.rs's traces or blinding differ from Lean's"
      fi
    done
  }
  lane_w() {
    local f
    for f in neg sat; do
      if "$ski" witness-dump "$gen/witness/$f/public.txt" "$gen/witness/$f/witness.txt" "$gen/dump-w-$f" > /dev/null \
         && "$B/witness" check-tables "$gen/witness/$f/public.txt" "$gen/dump-w-$f" | grep -q '^OK' \
         && "$B/witness" check-blind "$gen/dump-w-$f" | grep -q '^OK'; then
        note "ok — witness $f: witness.rs's traces agree with Lean's honest tables, blinded as witView blinds them"
      else
        bad "witness $f: witness.rs's traces or blinding differ from Lean's"
      fi
    done
  }
  lane_s() {
    if "$ski" sudoku-dump "$gen/sudoku/public.txt" "$gen/sudoku/witness.txt" "$gen/dump-s" > /dev/null \
       && "$B/sudoku" check-tables "$gen/sudoku/public.txt" "$gen/dump-s" | grep -q '^OK' \
       && "$B/sudoku" check-blind "$gen/dump-s" | grep -q '^OK'; then
      note "ok — sudoku: sudoku.rs's traces agree with Lean's honest tables, blinded as sudView blinds them"
    else
      bad "sudoku: sudoku.rs's traces or blinding differ from Lean's"
    fi
  }
  # split8 with jets, then the same traces from the run read back from its
  # table, the path compj-prove-table takes for Avon's tables.
  lane_j() {
    local j=release/skilark/split8
    if "$ski" compj-dump "$j/jets/public.txt" "$j/jets/split8.jets" "$j/source.ski" "$gen/sk/witness.txt" "$gen/dump-j" > /dev/null \
       && "$B/composed" check-cj-tables "$j/source.ski" "$j/jets/public.txt" "$gen/dump-j" | grep -q '^OK' \
       && "$B/composed" check-cj-blind "$gen/dump-j" | grep -q '^OK'; then
      note "ok — split8 with jets: compj.rs's traces agree with Lean's honest tables, blinded as compJViewN blinds them"
    else
      bad "split8 with jets: compj.rs's traces or blinding differ from Lean's"
    fi
    if "$ski" compj-dump-table "$j/jets/public.txt" "$j/jets/split8.jets" "$j/source.ski" "$gen/dump-j/run.txt" \
         "$gen/dump-jt" > /dev/null \
       && (for n in run mem cpu wit pop instw tmpl hdr roots; do cmp -s "$gen/dump-j/$n.txt" "$gen/dump-jt/$n.txt" || exit 1; done); then
      note "ok — split8 with jets: the run read from its table gives the same traces"
    else
      bad "split8 with jets: the run read from its table gives other traces"
    fi
  }
  # An interrupted run takes its lanes with it.
  trap 'kill $(jobs -p) 2>/dev/null' INT TERM
  # The longest lane first.  A lane runs in a subshell, so its failures
  # reach this shell through its report and its exit status.
  lanes="j p2pre handoff1 handoff2 p2chain s c w"
  for l in $lanes; do
    case $l in
      j) ( lane_j; exit $fail ) ;;
      p2pre) ( lane_p2 p2pre p2pre; exit $fail ) ;;
      handoff1|handoff2) ( lane_p2 "$l" handoff; exit $fail ) ;;
      p2chain) ( lane_p2 p2chain p2chain; exit $fail ) ;;
      s) ( lane_s; exit $fail ) ;;
      c) ( lane_c; exit $fail ) ;;
      w) ( lane_w; exit $fail ) ;;
    esac > "$gen/lane-$l.log" 2>&1 &
    eval "pid_$l=$!"
  done
  for l in p2pre handoff1 handoff2 p2chain c w s j; do
    eval "wait \$pid_$l"; rc=$?
    cat "$gen/lane-$l.log"
    [ $rc -eq 0 ] || fail=1
  done
  if lake exe composed chain-p2 "$gen/p2/handoff1.public.txt" "$gen/p2/p2pre.public.txt" | grep -q '^CHAIN OK'; then
    bad "P2Commit.chainB accepts a p2commit statement paired with a p2pre statement"
  else
    note "ok — P2Commit.chainB refuses a p2commit statement paired with a p2pre statement"
  fi
  if "$ski" export-jets "$(cat release/sumto/sumto_us.term)" release/sumto/jets/sumto_us.jets > "$exp.c" \
     && .lake/build/bin/circuit compare-jets "$exp.c" | tail -1 | grep -q '^MATCH'; then
    note "ok — jets sumto_us: the Rust circuit is Circuit.jetAirs"
  else
    bad "jets sumto_us: the Rust circuit differs from Circuit.jetAirs"
  fi
  # export-probe asks `lake exe jets plan` for the outcome's plan, so the
  # jets executable is built above.
  if "$ski" export-probe "$(cat release/sumto/sumto_us.term)" release/sumto/jets/sumto_us.jets val 6 \
       > "$exp.p" 2> "$exp.perr" \
     && .lake/build/bin/circuit compare-probe "$exp.p" > "$exp.pout" 2>&1 \
     && tail -1 "$exp.pout" | grep -q '^MATCH'; then
    note "ok — probes sumto_us: the Rust circuit is Circuit.probeAirs"
  else
    bad "probes sumto_us: the Rust circuit differs from Circuit.probeAirs"
    tail -5 "$exp.perr" "$exp.pout" 2>/dev/null | sed 's/^/    /'
  fi
  # another outcome's plan: the circuit must differ
  sed 's/^outcome val 6$/outcome val 5/' "$exp.p" > "$exp.pbad"
  if .lake/build/bin/circuit compare-probe "$exp.pbad" | tail -1 | grep -q '^MATCH'; then
    bad "another outcome's plan was accepted"
  else
    note "ok — another outcome's plan is refused"
  fi
  /bin/rm -f "$exp.p" "$exp.pbad" "$exp.perr" "$exp.pout"
  # doctor one template row's tag: the jet table must differ
  awk '/^air tmpl/ { t = 1 } t && /^pretrace/ { p = 1; print; next } p && !d { $3 = $3 + 1; d = 1 } { print }' \
    "$exp.c" > "$exp.cbad"
  if .lake/build/bin/circuit compare-jets "$exp.cbad" | tail -1 | grep -q '^MATCH'; then
    bad "a doctored jet table was accepted"
  else
    note "ok — a doctored jet table is refused"
  fi
  /bin/rm -f "$exp.c" "$exp.cbad"
  # doctor one constant in the CPU's constraints: it must differ
  awk '!d && / c1$/ { sub(/ c1$/, " c2"); d = 1 } { print }' "$exp" > "$exp.bad"
  if .lake/build/bin/circuit compare "$exp.bad" | tail -1 | grep -q '^MATCH'; then
    bad "a doctored export was accepted"
  else
    note "ok — a doctored export is refused"
  fi
  /bin/rm -f "$exp" "$exp.bad"
elif [ -n "${CI:-}" ]; then
  bad "cargo or the circuit exe failed to build, so the circuit gates did not run"
else
  note "skipped — cargo or the circuit exe unavailable"
fi
/bin/rm -rf "$gen"

echo "== gate: the paper map is in step with its data =="
# PAPERS.md and Ski/PaperMap.lean are generated from papermap/theorem-map.json.  The renderer
# runs into a scratch directory and its output is compared with the committed files.
if grep -q '^import Ski.PaperMap$' Ski.lean; then :; else bad "Ski.lean does not import Ski.PaperMap"; fi
if command -v python3 >/dev/null 2>&1; then
  pm=$(mktemp -d); mkdir -p "$pm/Ski"
  if python3 papermap/render.py "$pm" >/dev/null \
       && cmp -s "$pm/PAPERS.md" PAPERS.md && cmp -s "$pm/Ski/PaperMap.lean" Ski/PaperMap.lean; then
    note "ok"
  else
    bad "PAPERS.md or Ski/PaperMap.lean differs from the output of papermap/render.py"
  fi
  /bin/rm -rf "$pm"
elif [ -n "${CI:-}" ]; then
  bad "python3 unavailable, so the paper-map gate did not run"
else
  note "skipped — python3 unavailable"
fi

if [ $fail -ne 0 ]; then echo; echo "GATES FAILED"; exit 1; fi
echo "ALL GATES PASSED"
