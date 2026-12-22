import Mathlib

/-!
# Re-expressing outputs in a basis of row tensors (E021, Section 1)

`exists_basis_subset`: some set `B` of rows has linearly independent tensors spanning all of
them.

`error_rank`: suppose new coefficients `Wnew` give the same outputs as the network's own
coefficients `Wold`, and the network's coefficients kill the single-input terms `L`. Then the
single-input error of the new coefficients has rank at most the number of rows minus the rank
of the row tensors. This is inequality (3) of E021.
Blueprint: `BLUEPRINT-A.md`, Section 2a.
-/

namespace O62Width

open Module

theorem exists_basis_subset {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℂ M] (T : ι → M) :
    ∃ B : Finset ι, LinearIndependent ℂ (fun j : B => T (j : ι)) ∧
      Submodule.span ℂ (Set.range T) = Submodule.span ℂ (T '' (B : Set ι)) := by
  classical
  -- extend the empty set to a maximal independent set of rows `b`; it spans every `T j`
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (K := ℂ) (v := T) (linearIndepOn_empty ℂ T)
      (Set.empty_subset (Set.univ : Set ι))
  refine ⟨b.toFinset, ?_, ?_⟩
  · have : ((b.toFinset : Set ι)) = b := Set.coe_toFinset b
    rw [← this] at hli
    exact hli
  · rw [Set.coe_toFinset]
    apply le_antisymm
    · rw [Submodule.span_le, ← Set.image_univ]
      exact hspan
    · exact Submodule.span_mono (Set.image_subset_range _ _)

theorem error_rank {ι M O C : Type*} [Fintype ι] [Fintype O] [Fintype C] [DecidableEq O]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (T : ι → M) (L : ι → C → ℂ) (Wold Wnew : O → ι → ℂ)
    (hsame : ∀ o, ∑ j, Wnew o j • T j = ∑ j, Wold o j • T j)
    (hmarg : ∀ o k, ∑ j, Wold o j * L j k = 0) :
    (Matrix.of fun o k => ∑ j, Wnew o j * L j k).rank +
      finrank ℂ (Submodule.span ℂ (Set.range T)) ≤ Fintype.card ι := by
  classical
  -- `f w = ∑ j, w j • T j`; its range is `span (range T)`, its kernel `N` has the complement.
  let f := Fintype.linearCombination ℂ T
  -- the rows `Wnew o − Wold o` of `D` lie in `N` (by `hsame`), and the error is `D * L` (`hmarg`)
  let D : Matrix O ι ℂ := Matrix.of fun o j => Wnew o j - Wold o j
  have hE : (Matrix.of fun o k => ∑ j, Wnew o j * L j k) = D * Matrix.of L := by
    ext o k
    simp only [Matrix.of_apply, Matrix.mul_apply, D, sub_mul, Finset.sum_sub_distrib, hmarg,
      sub_zero]
  have hrow : Submodule.span ℂ (Set.range D.row) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, f, Fintype.linearCombination_apply,
      Matrix.row, D, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib, hsame, sub_self]
  have hD_le : D.rank ≤ finrank ℂ (LinearMap.ker f) := by
    rw [← Matrix.finrank_span_range_row]
    exact Submodule.finrank_mono hrow
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card] at hrn
  rw [hE]
  have := Matrix.rank_mul_le_left D (Matrix.of L)
  omega

end O62Width
