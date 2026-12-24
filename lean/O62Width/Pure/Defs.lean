import O62Width.Upper

/-!
# E031: pure tables and active units

Definitions for E031 (lab experiment `E031-lean-check-e006-single-frequency`), fixed in its
step 0 on 2026-12-23. Plan: `lean/BLUEPRINT-E031.md`. The definitions and the
statements in `Pure/Main.lean` are frozen once proving starts (`AGENTS.md` rule 2).

`IsExactFitP` and `F` are Owen's (`Owen/Philos/MAIS/O62LowerBound.lean`), unchanged.
-/

namespace O62Width.Pure

open MAIS.O62.LowerBound

/-- A table is **pure**: its Fourier transform vanishes at every nonzero frequency other than
one pair `±k`. So it is a constant plus one cosine-sine pair. `k = 0` gives the constant tables.
A table that is not pure is **mixed**. -/
def PureTable (p : ℕ) [NeZero p] (f : ZMod p → ℝ) : Prop :=
  ∃ k : ZMod p, ∀ t : ZMod p, t ≠ 0 → t ≠ k → t ≠ -k → F f t = 0

/-- A unit is **active**: its readout column is not zero. `V` has the type `IsExactFitP`
gives it (`ZMod p`, not `Fin p`). -/
def Active {p H : ℕ} (V : ZMod p → Fin H → ℝ) (j : Fin H) : Prop := ∃ c, V c j ≠ 0

/-- L1. Swapping the two inputs keeps a fit exact, since `a + b = b + a`.
Copied from Seinari's `MAIS.O62.LowerBound.fit_swap` (mais-lean `MAIS/O62/LowerBound.lean:974`),
which cannot be imported here because of a namespace clash. Adapted from Seinari (`seinari-ai/mais-lean`
at `1ca40978`, https://github.com/seinari-ai/mais-lean/commit/1ca40978d29df5654ca05202a302017e07a25796),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/); Seinari adapted it from Mitchell
Owen's `Philos.MAIS.O62LowerBound` (MAIS issue #2, CC BY 4.0). -/
lemma fit_swap {p H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
    (h : IsExactFitP p H x y V) : IsExactFitP p H y x V := by
  intro a b c
  have := h b a c
  rw [add_comm b a] at this
  simpa [add_comm] using this

end O62Width.Pure
