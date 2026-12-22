import Mathlib

/-!
# A triangular minor bounds the rank (E021, Section 3)

If `s` chosen entries of a matrix are nonzero and every entry in a chosen row and a later
chosen column is zero, the matrix has rank at least `s`.
Blueprint: `BLUEPRINT-A.md`, Section 2d.
-/

namespace O62Width

theorem rank_ge_of_triangular {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] (E : Matrix R C ℂ) {s : ℕ} (r : Fin s → R) (q : Fin s → C)
    (hdiag : ∀ t, E (r t) (q t) ≠ 0)
    (htri : ∀ t t', t < t' → E (r t) (q t') = 0) :
    s ≤ E.rank := by
  -- The chosen `s × s` submatrix is lower triangular with nonzero diagonal.
  have hlow : (E.submatrix r q).IsLowerTriangular := by
    intro t t' h
    exact htri t t' (OrderDual.toDual_lt_toDual.mp h)
  have hdet : (E.submatrix r q).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hdiag t
  calc s = Fintype.card (Fin s) := (Fintype.card_fin s).symm
    _ = (E.submatrix r q).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ E.rank := Matrix.rank_submatrix_le E r q

end O62Width
