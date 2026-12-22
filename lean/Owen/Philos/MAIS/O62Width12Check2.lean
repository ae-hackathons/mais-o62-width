/-
# MAIS-O62 at `p = 7`: kernel check of the 49 equations with first input `a = 2`

Generated alongside `Philos.MAIS.O62Width12Data`; see `Philos.MAIS.O62Width12Formula` for what is checked.
The proof is a single kernel reduction (`decide +kernel`, no `native_decide`).
-/
import Philos.MAIS.O62Width12Formula

namespace Philos.MAIS.O62Width12Formula

set_option maxRecDepth 100000 in
theorem checkA_2 : checkA 2 = true := by decide +kernel

end Philos.MAIS.O62Width12Formula
