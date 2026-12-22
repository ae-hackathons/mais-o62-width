/-
# The Euler–Jacobi identity for distinct nodes

For distinct nodes `τ₀, …, τₙ₋₁` in a field and a polynomial `P` of degree `< n`,

  `∑ᵢ P(τᵢ) / ∏_(j ≠ i) (τᵢ - τⱼ) = [Xⁿ⁻¹] P`.

This is the leading coefficient of the Lagrange interpolant, and Mathlib has it as
`Lagrange.coeff_eq_sum`; this module restates it in the forms the O62 certificates use.

* `sum_div_prod_sub_eq_coeff`: the identity above, over `Fin n`.
* `sum_div_derivative_eq_coeff`: the same with `q'(τᵢ)` in the denominator, `q = ∏ⱼ (X - τⱼ)`.
* `sum_pow_div_prod_sub`: the moments `εₖ = ∑ᵢ τᵢᵏ / ∏_(j ≠ i) (τᵢ - τⱼ)` are `0` for `k < n - 1` and `1`
  for `k = n - 1`.
* `moment_recurrence`: if every `τᵢ` is a root of the monic `tⁿ + ∑ₘ aₘ tᵐ`, then
  `εₖ = -∑ₘ aₘ εₖ₋ₙ₊ₘ` for `k ≥ n`. Together with the base case this computes every moment from the
  coefficients alone, without the roots.

A width-`H` quadratic-network fit whose units sit at the `n` roots of a polynomial `q` (the "mixed
quintet" of the `p = 7`, width-12 fit has `n = 5`) contributes `∑ᵢ W(τᵢ) L(τᵢ)² / q'(τᵢ)` to each
equation. Expanding the numerator in powers of `τ` turns that into a combination of the `εₖ`, so the
contribution is computed from `q`'s coefficients, and the splitting field of `q` is never needed.
-/
import Mathlib

namespace Philos.MAIS.O62.EulerJacobi

open Polynomial Finset

variable {F : Type*} [Field F]

/-- **Euler–Jacobi.** For distinct nodes `τ` and `deg P < n`,
`∑ᵢ P(τᵢ) / ∏_(j ≠ i) (τᵢ - τⱼ) = [Xⁿ⁻¹] P`. (Mathlib's `Lagrange.coeff_eq_sum`.) -/
theorem sum_div_prod_sub_eq_coeff {n : ℕ} (τ : Fin n → F) (hτ : Function.Injective τ) {P : F[X]}
    (hP : P.degree < n) :
    ∑ i, P.eval (τ i) / ∏ j ∈ univ.erase i, (τ i - τ j) = P.coeff (n - 1) := by
  have h := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin n))) (v := τ) hτ.injOn
    (P := P) (by simpa using hP)
  simpa using h.symm

/-- **Euler–Jacobi, derivative form.** With `q = ∏ⱼ (X - τⱼ)`, `∑ᵢ P(τᵢ) / q'(τᵢ) = [Xⁿ⁻¹] P` for
`deg P < n`. -/
theorem sum_div_derivative_eq_coeff {n : ℕ} (τ : Fin n → F) (hτ : Function.Injective τ) {P : F[X]}
    (hP : P.degree < n) :
    ∑ i, P.eval (τ i) / (derivative (Lagrange.nodal univ τ)).eval (τ i) = P.coeff (n - 1) := by
  rw [← sum_div_prod_sub_eq_coeff τ hτ hP]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]

/-- The moments `∑ᵢ τᵢᵏ / ∏_(j ≠ i) (τᵢ - τⱼ)` for `k < n`: `1` at `k = n - 1`, else `0`. -/
theorem sum_pow_div_prod_sub {n : ℕ} (τ : Fin n → F) (hτ : Function.Injective τ) {k : ℕ}
    (hk : k < n) :
    ∑ i, τ i ^ k / ∏ j ∈ univ.erase i, (τ i - τ j) = if k = n - 1 then 1 else 0 := by
  have h := sum_div_prod_sub_eq_coeff τ hτ (P := X ^ k) (by
    rw [degree_X_pow]; exact_mod_cast hk)
  simp only [eval_pow, eval_X, coeff_X_pow] at h
  rw [h]
  by_cases hkn : k = n - 1
  · simp [hkn]
  · simp [hkn, Ne.symm hkn]

/-- **The moment recurrence.** If every node is a root of `tⁿ + ∑_(m<n) aₘ tᵐ`, the moments satisfy
`εₖ = -∑_(m<n) aₘ εₖ₋ₙ₊ₘ` for `k ≥ n`. -/
theorem moment_recurrence {N n : ℕ} (τ : Fin N → F) (D : Fin N → F) (a : ℕ → F)
    (hroot : ∀ i, τ i ^ n + ∑ m ∈ range n, a m * τ i ^ m = 0) {k : ℕ} (hk : n ≤ k) :
    ∑ i, τ i ^ k / D i = -∑ m ∈ range n, a m * ∑ i, τ i ^ (k - n + m) / D i := by
  have hτ : ∀ i, τ i ^ k = -∑ m ∈ range n, a m * τ i ^ (k - n + m) := by
    intro i
    have h1 : τ i ^ k = τ i ^ (k - n) * τ i ^ n := by rw [← pow_add]; congr 1; omega
    have h2 : τ i ^ n = -∑ m ∈ range n, a m * τ i ^ m := by linear_combination hroot i
    rw [h1, h2, mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl (fun m _ => ?_)
    rw [pow_add]; ring
  simp_rw [hτ, neg_div, sum_neg_distrib, sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl (fun m _ => sum_congr rfl (fun i _ => ?_))
  ring

end Philos.MAIS.O62.EulerJacobi
