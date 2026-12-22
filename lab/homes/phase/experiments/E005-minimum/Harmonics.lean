import Fourier
import Obstruction

/-!
The second harmonic in the first output plane. Fixing the right input at
zero absorbs its entire contribution into a constant for each neuron.
This avoids any further assumptions about the right lookup tables.
-/
noncomputable section
namespace Lower
open WidthFive Finset

/-- The doubled cosine and sine are independent of the first harmonic
and the intercept. The factor of two clears all denominators. -/
private lemma square (t a b w : ℝ) (i : R) :
    2 * (w * (t + a*C i + b*S i)^2) =
      w*(2*t^2 + a^2 + b^2) + (4*w*t*a)*C i + (4*w*t*b)*S i +
      (w*(a*a-b*b))*C (D i) + (2*(w*(a*b)))*S (D i) := by
  rw [D, cadd, sadd]
  linear_combination w*(a^2+b^2) * circle i

private lemma vanish (s : Finset (Fin 6)) (w t a b : Fin 6 → ℝ) (r c e : ℝ)
    (h : ∀ i, ∑ j ∈ s, w j * (t j + a j*C i + b j*S i)^2 = r + c*C i + e*S i) :
    (∑ j ∈ s, w j * (a j*a j-b j*b j)) = 0 ∧ (∑ j ∈ s, w j * (a j*b j)) = 0 := by
  have hu := unique
    ((∑ j ∈ s, w j*(2*(t j)^2 + (a j)^2 + (b j)^2)) - 2*r)
    ((∑ j ∈ s, 4*w j*t j*a j) - 2*c)
    ((∑ j ∈ s, 4*w j*t j*b j) - 2*e)
    (∑ j ∈ s, w j*(a j*a j-b j*b j))
    (2 * ∑ j ∈ s, w j*(a j*b j)) (by
      intro i
      have hh := congrArg (fun z : ℝ => 2*z) (h i)
      dsimp only at hh
      rw [mul_sum] at hh
      simp only [square, sum_add_distrib, ← sum_mul, ← mul_sum] at hh
      linear_combination hh)
  exact ⟨hu.2.2.2.1, (mul_eq_zero.mp hu.2.2.2.2).resolve_left (by norm_num)⟩

private lemma coords (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp

private lemma first_eval (f : A →ₗ[ℝ] ℝ) (z : ℂ) :
    f (z,0) = f (1,0)*z.re + f (Complex.I,0)*z.im := by
  have h : ((z,0) : A) = z.re • ((1,0) : A) + z.im • ((Complex.I,0) : A) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    exact congrArg (fun w : ℂ => ((w,0) : A)) (coords z)
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Each of the two output coordinates separately kills both signed
second-harmonic components. -/
private lemma cancellation (s : Finset (Fin 6)) (u v : R → Fin 6 → ℝ)
    (q : Fin 6 → A) (d : A) (t : Fin 6 → ℝ) (f : Fin 6 → A →ₗ[ℝ] ℝ)
    (h : ∀ a b, ∑ j, (u a j + v b j)^2 • q j = X a * X b - d)
    (hu : ∀ j a, u a j = t j + f j (X a))
    (hp : ∀ j ∈ s, ∀ x : A, f j x = f j (x.1,0))
    (hq : ∀ j ∉ s, (q j).1 = 0) (L : ℂ →ₗ[ℝ] ℝ) :
    (∑ j ∈ s, L (q j).1 * (f j (1,0)*f j (1,0) - f j (Complex.I,0)*f j (Complex.I,0))) = 0 ∧
    (∑ j ∈ s, L (q j).1 * (f j (1,0)*f j (Complex.I,0))) = 0 := by
  apply vanish s (fun j => L (q j).1) (fun j => t j + v 0 j)
    (fun j => f j (1,0)) (fun j => f j (Complex.I,0)) (-L d.1) (L 1) (L Complex.I)
  intro i
  let P := L.comp (LinearMap.fst ℝ ℂ ℂ)
  have hi := congrArg P (h i 0)
  rw [← Xadd, add_zero, map_sub, map_sum] at hi
  simp only [map_smul, smul_eq_mul] at hi
  have he : P (X i) - P d = -L d.1 + L 1*C i + L Complex.I*S i := by
    change L (X i).1 - L d.1 = _
    rw [coords (X i).1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [X]
    ring
  rw [← he, ← hi]
  apply sum_subset_zero_on_sdiff (subset_univ s)
  · intro j hj
    change _ * L (q j).1 = 0
    rw [hq j (mem_sdiff.mp hj).2, map_zero, mul_zero]
  · intro j hj
    change _ = (u i j + v 0 j)^2 * L (q j).1
    rw [hu, hp j hj (X i), first_eval (f j) (X i).1]
    simp only [X]
    ring

/-- Under the forced split, only three terms contribute to the first
plane. Their left directions and output columns have nonzero pairwise
determinants. Apply the four real cancellation equations to E003. -/
theorem impossible (s : Finset (Fin 6)) (u v : R → Fin 6 → ℝ)
    (q : Fin 6 → A) (d : A) (t : Fin 6 → ℝ) (f : Fin 6 → A →ₗ[ℝ] ℝ)
    (h : ∀ a b, ∑ j, (u a j + v b j)^2 • q j = X a * X b - d)
    (hu : ∀ j a, u a j = t j + f j (X a))
    (hs : s.card = 3)
    (hp : ∀ j ∈ s, ∀ x : A, f j x = f j (x.1,0))
    (hq : ∀ j ∉ s, (q j).1 = 0)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      f i (1,0)*f j (Complex.I,0) - f i (Complex.I,0)*f j (1,0) ≠ 0)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (q i).1.re*(q j).1.im - (q i).1.im*(q j).1.re ≠ 0) : False := by
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp hs
  have hi : i ∈ s := by simp [he]
  have hj : j ∈ s := by simp [he]
  have hk : k ∈ s := by simp [he]
  obtain ⟨rc,rs⟩ := cancellation s u v q d t f h hu hp hq Complex.reLm
  obtain ⟨ic,isn⟩ := cancellation s u v q d t f h hu hp hq Complex.imLm
  have hn : i ∉ ({j,k} : Finset (Fin 6)) := by simp [hij, hik]
  have hn' : j ∉ ({k} : Finset (Fin 6)) := by simp [hjk]
  simp only [he, sum_insert hn, sum_insert hn', sum_singleton, ← add_assoc] at rc rs ic isn
  exact Phase.noThreeDirections
    (f i (1,0)) (f i (Complex.I,0)) (f j (1,0)) (f j (Complex.I,0))
    (f k (1,0)) (f k (Complex.I,0))
    (q i).1.re (q i).1.im (q j).1.re (q j).1.im (q k).1.re (q k).1.im
    (hf i hi j hj hij) (hf i hi k hk hik) (hf j hj k hk hjk)
    (ho i hi j hj hij) (ho i hi k hk hik) rc ic rs isn

end Lower
