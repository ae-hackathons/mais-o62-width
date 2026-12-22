import VectorMix

/-! The verified vector result concerns the exhibited network. It gives
an upper bound on width and counts simultaneous mixers in that network.
There is no assumption on a character grid in the final statement. -/
namespace VectorFive

/-- Row 'none' is the one paid constant. All other neurons are
indexed by a direction and one of seven scalar rows. -/
def Witness (r n k : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (u v : V r → Row D → ℝ) (W : Row D → V r → ℝ),
    Fintype.card (Row D) = n ∧
    (∀ a b c : V r, ∑ i : Row D, W i c * (u a i + v b i)^2 =
      if a + b = c then 1 else 0) ∧
    mixedCount u v W = k ∧
    (∀ a b : V r, u a none + v b none = 1) ∧
    (∀ a b : V r, ∑ j : D × Fin 7, W (some j) 0 * (u a (some j) + v b (some j))^2 =
      (if a + b = 0 then 1 else 0) - 1 / 5^r)

theorem construction (r : ℕ) :
    Witness r (1 + 7 * ((5^r - 1) / 4)) (3 * ((5^r - 1) / 4)) := by
  obtain ⟨D, inst, ⟨g⟩⟩ := grids r
  exact ⟨D, inst, g.u, g.v, g.W, g.width, g.fit, g.count_mix,
    fun _ _ => by simp [Grid.u, Grid.v], g.delete⟩

theorem checks : Witness 0 1 0 ∧ Witness 1 8 3 ∧ Witness 2 43 18 ∧ Witness 3 218 93 :=
  ⟨construction 0, construction 1, construction 2, construction 3⟩

#print axioms construction
#print axioms checks
end VectorFive
