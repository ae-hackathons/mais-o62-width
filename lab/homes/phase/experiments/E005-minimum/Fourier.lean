import Eight
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Real Fourier coordinates for the five input symbols.

In the augmented space ℝ × (ℂ × ℂ), the vectors (1, X i) are a basis.
The inverse coordinate functionals are exactly the delta identity already
used to check the eight-unit witness. Hence the grid affinely spans both
frequency planes, even though it has only five points.
-/

noncomputable section
namespace Lower
open WidthFive

abbrev A := ℂ × ℂ
def X (a : R) : A := (⟨C a, S a⟩, ⟨C (D a), S (D a)⟩)

theorem Xadd (a b : R) : X (a+b) = X a * X b := by
  apply Prod.ext <;> apply Complex.ext <;> simp [X, dadd, cadd, sadd] <;> ring

private def coord (a b c d : ℝ) : A →ₗ[ℝ] ℝ where
  toFun x := a * x.1.re + b * x.1.im + c * x.2.re + d * x.2.im
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- The coordinate functional dual to (1, X i). -/
private def read (i : R) : ℝ × A →ₗ[ℝ] ℝ where
  toFun p := (p.1 + 2*C i*p.2.1.re + 2*S i*p.2.1.im +
    2*C (D i)*p.2.2.re + 2*S (D i)*p.2.2.im) / 5
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

private theorem read_on_grid (i j : R) :
    read i (1, X j) = if j = i then 1 else 0 :=
  WidthFive.delta j i

private def liftGrid : (R → ℝ) →ₗ[ℝ] ℝ × A where
  toFun u := ∑ i, u i • ((1 : ℝ), X i)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.smul_sum, smul_smul]

private theorem recover (u : R → ℝ) (i : R) : read i (liftGrid u) = u i := by
  change read i (∑ j, u j • ((1 : ℝ), X j)) = u i
  simp only [map_sum, map_smul, read_on_grid, smul_eq_mul]
  simp [mul_ite]

/-- Five independent augmented vectors span a real space of dimension five. -/
private theorem onto : Function.Surjective liftGrid := by
  have dim : Module.finrank ℝ (R → ℝ) = Module.finrank ℝ (ℝ × A) := by
    simp [R, A, Module.finrank_prod]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
  intro u v h
  funext i
  rw [← recover u i, ← recover v i, h]

/-- Every real lookup table is affine in the two complex coordinates. -/
theorem expand (u : R → ℝ) : ∃ (t : ℝ) (f : A →ₗ[ℝ] ℝ), ∀ a, u a = t + f (X a) := by
  let L : ℝ × A →ₗ[ℝ] ℝ := ∑ i, u i • read i
  refine ⟨L (1, 0), L.comp (LinearMap.inr ℝ ℝ A), fun a => ?_⟩
  change u a = L (1, 0) + L (0, X a)
  rw [← map_add, show ((1 : ℝ), (0 : A)) + (0, X a) = (1, X a) by simp]
  simp [L, LinearMap.sum_apply, read_on_grid, mul_ite]

/-- A linear map constant on the grid vanishes everywhere. -/
theorem affine_ext {M : Type} [AddCommGroup M] [Module ℝ M] (T : A →ₗ[ℝ] M) (t : M)
    (h : ∀ a : R, T (X a) = t) : ∀ x, T x = 0 := by
  intro x
  obtain ⟨u, hu⟩ := onto (0, x)
  change (∑ i, u i • ((1 : ℝ), X i)) = (0, x) at hu
  have hs := congrArg Prod.fst hu
  have hx := congrArg Prod.snd hu
  simp [Prod.fst_sum] at hs
  simp [Prod.snd_sum] at hx
  rw [← hx, map_sum]
  simp only [map_smul, h, ← Finset.sum_smul, hs, zero_smul]

/-- A vanishing table has all five Fourier coefficients zero. -/
theorem unique (t a b c d : ℝ)
    (h : ∀ i : R, t + a * C i + b * S i + c * C (D i) + d * S (D i) = 0) :
    t = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hz := affine_ext (coord a b c d) (-t) (fun i => by
    change a * C i + b * S i + c * C (D i) + d * S (D i) = -t
    linear_combination h i)
  have ht : t = 0 := by
    have hx := hz (X 0)
    simp only [coord, X, LinearMap.coe_mk, AddHom.coe_mk] at hx
    linear_combination h 0 - hx
  exact ⟨ht, by simpa [coord] using hz (1,0), by simpa [coord] using hz (Complex.I,0),
    by simpa [coord] using hz (0,1), by simpa [coord] using hz (0,Complex.I)⟩

end Lower
