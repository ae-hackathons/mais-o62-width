import VectorGrid

/-! One constant is shared by all directions. The other rows are the
seven nonconstant scalar rows, indexed separately in each direction. -/
noncomputable section
namespace VectorFive

abbrev Row (D : Type) := Option (D × Fin 7)

variable {r : ℕ} {D : Type} [Fintype D]

namespace Grid

def u (g : Grid r D) (a : V r) : Row D → ℝ
  | none => 1
  | some (d,j) => WidthFive.left ((g.form d).p a) j.succ

def v (g : Grid r D) (b : V r) : Row D → ℝ
  | none => 0
  | some (d,j) => WidthFive.right ((g.form d).p b) j.succ

def coeff (g : Grid r D) (c : V r) : Row D → ℝ
  | none => 1 + ∑ d : D, (5 * WidthFive.weight 0 ((g.form d).p c) - 1)
  | some (d,j) => 5 * WidthFive.weight j.succ ((g.form d).p c)

def W (g : Grid r D) (i : Row D) (c : V r) : ℝ := g.coeff c i / 5^r

def term (g : Grid r D) (a b c : V r) (i : Row D) : ℝ :=
  g.W i c * (g.u a i + g.v b i)^2

theorem width (g : Grid r D) :
    Fintype.card (Row D) = 1 + 7 * ((5^r - 1) / 4) := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ← g.size]
  omega

private theorem scalar (x y z : R) :
    (5 * WidthFive.weight 0 z - 1) +
      ∑ j : Fin 7, 5 * WidthFive.weight j.succ z * WidthFive.hidden x y j.succ =
    score (x + y - z) := by
  have h := (WidthFive.readout (WidthFive.hidden x y) z).trans (WidthFive.correct x y z)
  rw [Fin.sum_univ_succ, show WidthFive.hidden x y 0 = 1 by
    simp [WidthFive.hidden, WidthFive.left, WidthFive.right], mul_one] at h
  simp only [score, sub_eq_zero, ← h, mul_assoc, ← Finset.mul_sum]
  ring

theorem fit (g : Grid r D) (a b c : V r) :
    ∑ i : Row D, g.term a b c i = if a + b = c then 1 else 0 := by
  have hp : (5 : ℝ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hp
  rw [Finset.mul_sum]
  have scale (i : Row D) :
      5^r * g.term a b c i = g.coeff c i * (g.u a i + g.v b i)^2 := by
    rw [term, W, ← mul_assoc, mul_div_cancel₀ _ hp]
  simp only [scale]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [u, v, coeff, add_zero, one_pow, mul_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have local_eq (d : D) :
      (5 * WidthFive.weight 0 ((g.form d).p c) - 1) +
        (∑ j : Fin 7, 5 * WidthFive.weight j.succ ((g.form d).p c) *
          (WidthFive.left ((g.form d).p a) j.succ +
           WidthFive.right ((g.form d).p b) j.succ)^2) =
      score ((g.form d).p (a + b - c)) := by
    rw [map_sub, map_add]
    exact scalar _ _ _
  simp only [local_eq, g.count, sub_eq_zero]
  split <;> simp

theorem delete (g : Grid r D) (a b : V r) :
    ∑ j : D × Fin 7, g.term a b 0 (some j) =
      (if a + b = 0 then 1 else 0) - 1 / 5^r := by
  have hw : WidthFive.weight 0 0 = 1/5 := by
    norm_num [WidthFive.weight, WidthFive.decode, WidthFive.cosine1, WidthFive.sine1,
      WidthFive.cosine2, WidthFive.sine2, WidthFive.M, WidthFive.N, WidthFive.C, WidthFive.S,
      WidthFive.D, Fin.add_def, show (2:WidthFive.J) ≠ 0 by decide,
      show (3:WidthFive.J) ≠ 0 by decide, show (4:WidthFive.J) ≠ 0 by decide]
  have h0 : g.term a b 0 none = 1 / 5^r := by
    norm_num [term, W, coeff, u, v, hw]
  rw [← g.fit a b 0, Fintype.sum_option, h0]
  ring

#print axioms width
#print axioms fit
#print axioms delete
end Grid
end VectorFive
