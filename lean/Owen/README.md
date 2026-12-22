# Owen’s Fourier lemmas and width-12 fit at `p = 7`

The Lean files under `Philos/MAIS/` are by **Mitchell Owen (@magfrump) and Claude Opus**, October 2026,
from the Lean project in their follow-up archive on MAIS issue #2
(<https://github.com/Math-for-AI-Safety/MAIS/issues/2>; the comment Seinari's `mais-lean` cites is
<https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666>). They are used under
**CC BY 4.0** (<https://creativecommons.org/licenses/by/4.0/>), the licence of the MAIS repository.

They prove `Philos.MAIS.O62Width12.exists_exact_fit_width12`: an exact width-12 fit of addition mod 7.
This project uses it only in `O62Width/Upper.lean` (`fitsConst_seven`), for the divisor `7` in the
upper bound of Theorem B.

## Files

The width-12 fit uses the following sixteen modules from the original project.

* `Philos/MAIS/O62/PackedPoly.lean`, `Philos/MAIS/O62/EulerJacobi.lean`
* `Philos/MAIS/O62Width12Data.lean` (generated data), `O62Width12Formula.lean`
* `Philos/MAIS/O62Width12Check0.lean` … `O62Width12Check6.lean`, `O62Width12CheckE.lean`
  (kernel checks by `decide +kernel`; no `native_decide`)
* `Philos/MAIS/O62Width12Sound.lean`, `O62Width12Intervals.lean`, `O62Width12Roots.lean`
* `Philos/MAIS/O62Width12.lean`

The seventeenth file, [O62LowerBound.lean](Philos/MAIS/O62LowerBound.lean), contains the exact-fit predicate and Fourier lemmas needed by Theorem A and the width-12 fit. It comes from Owen’s [corrected archive](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6281260096), under the same license.

## Changes for Lean 4.37.1

Owen used Lean and Mathlib 4.33.1. This project pins Lean and Mathlib 4.37.1 (`58f6e1a`) and keeps `autoImplicit = false` for the Owen library.

- Fifteen width-12 modules are unchanged.
- In `O62Width12.lean`, the `open` command uses the same namespace for `IsExactFitP` as #94. The final delta calculation uses `ite_eq_left` and `ite_eq_right`.
- In `O62LowerBound.lean`, we kept the exact-fit and Fourier definitions, frequency indexing, restriction to a subtype, the identities through `fit_z_data` and the convolution formula. We updated the conditional rewrite names and used the namespace `MAIS.O62.LowerBound` to preserve both public theorem statements.

The complete `MAIS.O62.LowerBound` module at `a06426c` times out in `fit_P_real` on Lean 4.37.1. Neither width bound uses that step. Import `Philos.MAIS.O62LowerBound` for this excerpt. Loading both copies together would define the same names twice. Once the full module builds on this toolchain, it can replace the excerpt. The upper bound still imports `MAIS.O62.O62Upper` directly from the pinned dependency.
