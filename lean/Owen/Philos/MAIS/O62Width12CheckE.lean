/-
# MAIS-O62 at `p = 7`: kernel check of the recurrence for the `E_k`

See `Philos.MAIS.O62Width12Formula`. The proof is a single kernel reduction (`decide +kernel`).
-/
import Philos.MAIS.O62Width12Formula

namespace Philos.MAIS.O62Width12Formula

set_option maxRecDepth 100000 in
theorem checkE_ok : checkE = true := by decide +kernel

end Philos.MAIS.O62Width12Formula
