#!/bin/zsh
# From-scratch replay of the Lean results in this directory. Writes REPLAY.log.
#   ./replay.sh            delete this project's build output, rebuild, check axioms
# Needs elan (Lean 4.37.1) and Mathlib's prebuilt files: run `lake exe cache get` once first.
set -eu
setopt pipefail
cd ${0:A:h}
export PATH=$HOME/.elan/bin:$PATH
L=REPLAY.log
{
echo "Replay of the O62Width Lean results"
echo "date: $(date -u +%Y-%m-%dT%H:%MZ)"
echo "toolchain: $(cat lean-toolchain)   $(lean --version)"
echo "dependencies (lake-manifest.json):"
python3 -I -c "import json;[print('  ',p['name'],p['rev']) for p in json.load(open('lake-manifest.json'))['packages']]"
echo "dependency sources modified: $(for d in .lake/packages/*/; do git -C $d status --porcelain --untracked-files=no; done | wc -l | tr -d ' ') files"
echo; echo "line counts:"; wc -l O62Width/*.lean O62Width/Pure/*.lean | sed 's/^/  /'; echo "  Owen (vendored, see Owen/README.md): $(cat $(find Owen -name '*.lean') | wc -l | tr -d ' ') lines"
echo; echo "lines using sorry/admit/axiom/native_decide in .lean files (docstrings saying \"no native_decide\" excluded): $(grep -rnE --include='*.lean' '\b(sorry|admit)\b|^\s*axiom\b|native_decide' O62Width Owen O62Width.lean | grep -v 'no `native_decide`' | wc -l | tr -d ' ')"
echo; echo "\$ rm -rf .lake/build && lake build O62Width"
rm -rf .lake/build
start=$(date +%s)
# Lake repeats the same Mathlib import warning for multiple importers.
lake build O62Width 2>&1 | awk '
  /^✔ \[[0-9]+\/[0-9]+\] (Replayed|Built) (Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient|Cli)/ {next}
  /^warning: .*imports .Mathlib. from package/ && seen[$0]++ {next}
  {print}
'
echo "build seconds: $(( $(date +%s) - start ))"
echo; echo "\$ lake env lean AxiomsCheck.lean"
checks=$(lake env lean AxiomsCheck.lean) || { print -r -- "$checks"; exit 1; }
print -r -- "$checks"
for theorem in width_lower width_upper fitsConst_seven Pure.pure_width Pure.mixed_both_sides Pure.mixed_of_minimal Pure.mixed_indispensable Pure.pure_satisfiable Pure.pure_nontrivial; do
    grep -Fxq "'O62Width.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$checks" ||
        { echo "Missing theorem or unexpected axioms for O62Width.$theorem" >&2; exit 1; }
done
} > $L 2>&1
python3 -I - "$L" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
log = p.read_text().replace(str(Path.cwd()) + '/', '').replace(str(Path.home()), '~')
p.write_text(''.join(line.rstrip() + '\n' for line in log.splitlines()))
PY
tail -8 $L
