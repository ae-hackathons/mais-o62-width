#!/bin/zsh
# From-scratch replay of the Lean results in this directory. Writes REPLAY.log.
#   ./replay.sh            delete this project's build output, rebuild, check axioms
# Needs elan (Lean 4.33.0) and Mathlib's prebuilt files: run `lake exe cache get` once first.
set -u
cd ${0:A:h}
export PATH=$HOME/.elan/bin:$PATH
L=REPLAY.log
{
echo "Replay of the O62Width Lean results"
echo "date: $(date -u +%Y-%m-%dT%H:%MZ)"
echo "toolchain: $(cat lean-toolchain)   $(lean --version)"
echo "dependencies (lake-manifest.json):"
python3 -c "import json;[print('  ',p['name'],p['rev']) for p in json.load(open('lake-manifest.json'))['packages']]"
echo "dependency sources modified: $(for d in .lake/packages/*/; do git -C $d status --porcelain --untracked-files=no; done | wc -l | tr -d ' ') files"
echo; echo "line counts:"; wc -l O62Width/*.lean | sed 's/^/  /'; echo "  Owen (vendored, see Owen/README.md): $(cat $(find Owen -name '*.lean') | wc -l | tr -d ' ') lines"
echo; echo "lines using sorry/admit/axiom/native_decide in .lean files (docstrings saying \"no native_decide\" excluded): $(grep -rnE --include='*.lean' '\b(sorry|admit)\b|^\s*axiom\b|native_decide' O62Width Owen O62Width.lean | grep -v 'no `native_decide`' | wc -l | tr -d ' ')"
echo; echo "\$ rm -rf .lake/build && lake build O62Width"
rm -rf .lake/build
start=$(date +%s)
lake build O62Width 2>&1 | grep -vE "^✔ \[[0-9]+/[0-9]+\] (Replayed|Built) (Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient|Cli)"
echo "build seconds: $(( $(date +%s) - start ))"
echo; echo "\$ lake env lean AxiomsCheck.lean"
lake env lean AxiomsCheck.lean
} > $L 2>&1
sed -i '' "s#${PWD}/##g; s#$HOME#~#g" $L
tail -8 $L
