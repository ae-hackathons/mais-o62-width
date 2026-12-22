#!/bin/sh
# Replay with Lean 4.37.1 and the mathlib 4.37.1 checkout. No network by default.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
cache=${PROOF_CACHE:-"$root/.proof-cache/v4.37.1"}
mathlib="$cache/mathlib"
if [ -x "$cache/lean/bin/lean" ]; then
    export PATH="$cache/lean/bin:$PATH"
fi
pin=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
if [ "${1:-}" = "--prepare" ]; then
    mkdir -p "$cache"
    if [ ! -d "$mathlib" ]; then
        git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git "$mathlib"
    fi
fi
if [ ! -d "$mathlib" ]; then
    echo 'Install Lean 4.37.1 or elan, then run this script with --prepare to download mathlib.' >&2
    exit 1
fi
cd "$mathlib"
test "$(git rev-parse HEAD)" = "$pin" || { echo "Expected mathlib $pin" >&2; exit 1; }
lean --version | grep 'version 4\.37\.1,'
if [ "${1:-}" = "--prepare" ]; then
    lake exe cache get Mathlib/Analysis/Real/Sqrt.lean Mathlib/Tactic/FinCases.lean \
      Mathlib/Tactic/Ring.lean Mathlib/Tactic/NormNum.lean Mathlib/Tactic/LinearCombination.lean \
      Mathlib/Data/Fin/VecNotation.lean Mathlib/Algebra/BigOperators/Fin.lean \
      Mathlib/LinearAlgebra/Complex/FiniteDimensional.lean \
      Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean \
      Mathlib/LinearAlgebra/Dimension/Constructions.lean Mathlib/Tactic/Linarith.lean
fi
exps="$root/lab/homes/phase/experiments"
# Rebuild local imports from source on every run, including the witness.
build=$(mktemp -d "${TMPDIR:-/tmp}/phase-lean.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
mathpath=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$mathpath"
verify() {
    source_dir=$(dirname "$1")
    module=$(basename "$1" .lean)
    echo "Checking $module"
    output=$(lean -DwarningAsError=true -R "$source_dir" -o "$build/$module.olean" "$1") ||
      { echo "$output" >&2; exit 1; }
    if [ -n "$output" ]; then echo "$output"; fi
    shift
    for thm in "$@"; do
        echo "$output" | grep -Fxq "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" ||
          { echo "Missing theorem or unexpected axioms for $thm" >&2; exit 1; }
    done
}
verify "$exps/E002-eight/Eight.lean" WidthFive.width_eight WidthFive.remove_constant
verify "$exps/E003-seven/Obstruction.lean" Phase.noThreeDirections
verify "$exps/E004-mixing/Cubic.lean" Mixing.four_lines
minimum="$exps/E005-minimum"
verify "$minimum/Fourier.lean"
verify "$minimum/Reduction.lean"
verify "$minimum/Rigidity.lean" Lower.rigid
verify "$minimum/Harmonics.lean"
verify "$minimum/Minimum.lean" Lower.no_seven Lower.minimum
sides="$exps/E007-sides"
verify "$sides/SideDefs.lean"
verify "$sides/Characters.lean" Sides.pure_iff_character
verify "$sides/SideFourier.lean" Sides.equations
verify "$sides/Directions.lean" Sides.square_rank Sides.profile_rank
verify "$sides/SideRank.lean" Sides.no_blocks
verify "$sides/Nine.lean" Sides.nine
verify "$sides/BothSides.lean" Sides.both_sides Sides.pure_minimum
overlap="$exps/E012-overlap"
verify "$overlap/OverlapDefs.lean"
verify "$overlap/CountWitness.lean" Overlap.witness_three
verify "$overlap/FullFourier.lean" Overlap.coefficients_full
verify "$overlap/Sampling.lean"
verify "$overlap/JointRank.lean" Overlap.kernel_dim Overlap.joint_rank Overlap.sample_six Overlap.exclusive_exists
verify "$overlap/ProductLines.lean" Overlap.support_column Overlap.good_on_line Overlap.good_on_line_right Overlap.pure_on_line
verify "$overlap/Crossing.lean"
verify "$overlap/Exclusive.lean" Overlap.exclusive_sample
verify "$overlap/Remainder.lean" Overlap.remainder
verify "$overlap/Overlap.lean" Overlap.escapes Overlap.positive_three
sharp="$exps/E013-sharp"
verify "$sharp/SharpDefs.lean"
verify "$sharp/RestrictionDefs.lean"
verify "$sharp/StrongFourier.lean" Sharp.strong_full
verify "$sharp/Separation.lean"
verify "$sharp/Restricted.lean" Sharp.trim_squares Sharp.cut_bound Sharp.local_bound
verify "$sharp/Axes.lean" Sharp.one_side
verify "$sharp/Sharp.lean" Sharp.must_overlap Sharp.shared Sharp.count_lower Sharp.count_witness Sharp.sharp_count
verify "$root/lab/proofs/Scope.lean" PhaseAudit.width PhaseAudit.pure_width PhaseAudit.sharp
lift="$exps/E025-lift"
verify "$lift/VectorGrid.lean" VectorFive.grids
verify "$lift/VectorCircuit.lean" VectorFive.Grid.width VectorFive.Grid.fit VectorFive.Grid.delete
verify "$lift/VectorMix.lean" VectorFive.Grid.which VectorFive.Grid.count_mix
verify "$lift/VectorWitness.lean" VectorFive.construction VectorFive.checks
