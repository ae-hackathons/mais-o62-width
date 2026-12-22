# Owen's width-12 fit at `p = 7` (vendored)

The Lean files under `Philos/MAIS/` are by **Mitchell Owen (@magfrump) and Claude Opus**, October 2026,
from the Lean project in their follow-up archive on MAIS issue #2
(<https://github.com/Math-for-AI-Safety/MAIS/issues/2>; the comment Seinari's `mais-lean` cites is
<https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666>). They are used under
**CC BY 4.0** (<https://creativecommons.org/licenses/by/4.0/>), the licence of the MAIS repository.

They prove `Philos.MAIS.O62Width12.exists_exact_fit_width12`: an exact width-12 fit of addition mod 7.
This project uses it only in `O62Width/Upper.lean` (`fitsConst_seven`), for the divisor `7` in the
upper bound of Theorem B.

## Files

Sixteen of Owen's modules, at the same paths and under the same module names as in his project:

* `Philos/MAIS/O62/PackedPoly.lean`, `Philos/MAIS/O62/EulerJacobi.lean`
* `Philos/MAIS/O62Width12Data.lean` (generated data), `O62Width12Formula.lean`
* `Philos/MAIS/O62Width12Check0.lean` … `O62Width12Check6.lean`, `O62Width12CheckE.lean`
  (kernel checks by `decide +kernel`; no `native_decide`)
* `Philos/MAIS/O62Width12Sound.lean`, `O62Width12Intervals.lean`, `O62Width12Roots.lean`
* `Philos/MAIS/O62Width12.lean`

Owen's other modules (`O62LowerBound`, `O62Width8`, `O62Width8Sqrt5`, `O62Hmin7`, `O62Width8Optimal`,
`O62Width12Optimal`, `O62/FitTools`, `O62/CMulRank`, …) are not included. The header of
`O62Width12.lean` still mentions `O62Hmin7` and `O62Width12Optimal`; those references are to Owen's
project.

## What was changed

1. Fifteen files are byte-for-byte copies.
2. `Philos/MAIS/O62Width12.lean`, two lines, so that the fit is stated with the same exact-fit predicate
   as Theorem A (Seinari's `MAIS.O62.LowerBound.IsExactFitP`, itself a renamed copy of Owen's
   definition, with identical text) instead of importing Owen's 1070-line `O62LowerBound`:
   * line 30: `import Philos.MAIS.O62LowerBound` → `import MAIS.O62.LowerBound`
   * line 41: `open Philos.MAIS.O62LowerBound (IsExactFitP)` → `open MAIS.O62.LowerBound (IsExactFitP)`

Nothing else was edited. Owen built these files with Lean 4.33.1 and Mathlib `v4.33.1`; this project
pins Lean 4.33.0 and Mathlib `db584cd`, and they compile here unchanged. The library `Owen` in
`../lakefile.toml` builds them with `autoImplicit = false`, as Owen's `lakefile.lean` did.
