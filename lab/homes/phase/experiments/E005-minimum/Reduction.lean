import Fourier

/-! Removing a column and extracting a six-product algorithm. -/
noncomputable section
namespace Lower

open WidthFive Finset

/-- Same input, hidden and output indices as the witness, generalized in width. -/
def Fit (n : ℕ) : Prop :=
  ∃ (u v : R → Fin n → ℝ) (V : Fin n → R → ℝ), ∀ a b c : R,
    ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0

/-- A smaller fit can always be embedded by adding an ignored unit. -/
theorem pad {m n : ℕ} (hm : Fit m) (hle : m ≤ n) : Fit n := by
  induction n, hle using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    obtain ⟨u,v,V,h⟩ := ih
    refine ⟨fun a => Fin.cons (α := fun _ => ℝ) 0 (u a),
      fun b => Fin.cons (α := fun _ => ℝ) 0 (v b),
      Fin.cons (α := fun _ => R → ℝ) 0 V, fun a b c => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul, zero_add]
    exact h a b c

-- The image of a one-hot answer under any choice of output columns.
private lemma read (u v : R → Fin 7 → ℝ) (V : Fin 7 → R → ℝ)
    (h : ∀ a b c : R, ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0)
    (W : R → A) (a b : R) :
    ∑ j, (u a j + v b j)^2 • (∑ c, V j c • W c) = W (a+b) := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  have flipMul (j : Fin 7) (c : R) : (u a j + v b j)^2 * V j c =
      V j c * (u a j + v b j)^2 := mul_comm _ _
  simp_rw [flipMul, ← sum_smul, h]
  simp [ite_smul]

/-- The sum of the output coordinates of the target is one, so some
output column has nonzero sum. Subtracting a multiple of this functional
annihilates that entire column, whatever its input tables were. -/
theorem project (hf : Fit 7) :
    ∃ (u v : R → Fin 6 → ℝ) (q : Fin 6 → A) (d : A), ∀ a b,
      ∑ j, (u a j + v b j)^2 • q j = X a * X b - d := by
  obtain ⟨u,v,V,h⟩ := hf
  have hex : ∃ e, ∑ c, V e c ≠ 0 := by
    by_contra! hz
    have he := congrArg (fun w : R → ℝ => ∑ c, w c) (funext (h 0 0))
    dsimp at he
    rw [sum_comm] at he
    simp_rw [← sum_mul, hz, zero_mul] at he
    simp at he
  obtain ⟨e, he⟩ := hex
  let d : A := (∑ c, V e c)⁻¹ • (∑ c, V e c • X c)
  let Q (j : Fin 7) : A := ∑ c, V j c • (X c - d)
  have hzero : Q e = 0 := by
    simp only [Q, smul_sub, sum_sub_distrib, ← sum_smul, d, smul_inv_smul₀ he, sub_self]
  refine ⟨fun a j => u a (e.succAbove j), fun b j => v b (e.succAbove j),
    fun j => Q (e.succAbove j), d, fun a b => ?_⟩
  have hp : ∑ j, (u a j + v b j)^2 • Q j = X (a+b) - d :=
    read u v V h (fun c => X c - d) a b
  rw [Fin.sum_univ_succAbove _ e, hzero, smul_zero, zero_add, Xadd] at hp
  exact hp


/-- Subtract two rows and two columns. The pure squares and constant
correction drop out, leaving just a product of differences. -/
private theorem rectangle (u v : R → Fin 6 → ℝ) (q : Fin 6 → A) (d : A)
    (h : ∀ a b, ∑ j, (u a j + v b j)^2 • q j = X a * X b - d) (a b : R) :
    ∑ j, ((u a j - u 0 j) * (2 * (v b j - v 0 j))) • q j =
      (X a - X 0) * (X b - X 0) := by
  have sq (r s t w : ℝ) :
      (r-s)*(2*(t-w)) = (r+t)^2 - (s+t)^2 - ((r+w)^2 - (s+w)^2) := by ring
  simp only [sq, sub_smul, sum_sub_distrib, h]
  ring

-- A linear map vanishing on the differences is constant on the grid.
private lemma extend (T : A →ₗ[ℝ] A)
    (h : ∀ a, T (X a - X 0) = 0) : ∀ x, T x = 0 := by
  apply affine_ext T (T (X 0))
  intro a
  exact sub_eq_zero.mp ((map_sub T _ _).symm.trans (h a))

/-- The grid differences span both copies of the four-dimensional space.
Use linearity separately on the two sides of the product. -/
theorem bilinear (u v : R → Fin 6 → ℝ) (q : Fin 6 → A) (d : A)
    (h : ∀ a b, ∑ j, (u a j + v b j)^2 • q j = X a * X b - d)
    (s t : Fin 6 → ℝ) (f g : Fin 6 → A →ₗ[ℝ] ℝ)
    (hu : ∀ j a, u a j = s j + f j (X a))
    (hv : ∀ j b, v b j = t j + g j (X b)) :
    ∀ x y : A, ∑ j, (f j x * (2 * g j y)) • q j = x * y := by
  have grid (a b : R) :
      ∑ j, (f j (X a - X 0) * (2 * g j (X b - X 0))) • q j =
        (X a - X 0) * (X b - X 0) := by
    simpa only [hu, hv, add_sub_add_left_eq_sub, map_sub] using rectangle u v q d h a b
  have left (x : A) (b : R) :
      ∑ j, (f j x * (2 * g j (X b - X 0))) • q j = x * (X b - X 0) := by
    let y := X b - X 0
    let T := (∑ j, (f j).smulRight ((2 * g j y) • q j)) - LinearMap.mulRight ℝ y
    have eval (w : A) : T w = (∑ j, (f j w * (2 * g j y)) • q j) - w * y := by
      simp only [T, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        smul_smul, LinearMap.mulRight_apply]
    apply sub_eq_zero.mp
    rw [← eval]
    apply extend
    intro a
    rw [eval, sub_eq_zero]
    exact grid a b
  intro x y
  let T := (∑ j, (g j).smulRight ((f j x * 2) • q j)) - LinearMap.mulLeft ℝ x
  have eval (w : A) : T w = (∑ j, (f j x * (2 * g j w)) • q j) - x * w := by
    simp only [T, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      smul_smul, LinearMap.mulLeft_apply]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [mul_comm (g j w), mul_assoc]
  apply sub_eq_zero.mp
  rw [← eval]
  apply extend
  intro b
  rw [eval, sub_eq_zero]
  exact left x b

end Lower
