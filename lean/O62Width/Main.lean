import O62Width.Core

/-!
# Theorem A: exact modular addition needs about `7p/4` quadratic neurons

For odd `p = 2m + 1 ≥ 3`, every exact fit of addition mod `p` by `H` neurons
(`IsExactFitP`, the definition in Owen's and Seinari's Lean work) has
`H ≥ 1 + 4m − ⌊(m + f)/2⌋`, where `f = 1` if `3 ∣ p` and `0` otherwise.

This is the lab's experiment E021. Its method generalizes Mitchell Owen and Claude Opus's
proof that `H_min(7) = 12` (MAIS issue #2).
-/

namespace O62Width

open MAIS.O62.LowerBound

theorem width_lower (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (H : ℕ)
    (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) (h : IsExactFitP p H x y V) :
    1 + 4 * ((p - 1) / 2) ≤ H + ((p - 1) / 2 + if 3 ∣ p then 1 else 0) / 2 := by
  obtain ⟨m, rfl⟩ := hodd
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  obtain ⟨ι, _, X, Y, W, hcard, hred⟩ := reduce h
  have hc := core rfl (by omega) hred
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  omega

end O62Width
