import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation

/-! A real, eight-neuron witness for MAIS-O62 at modulus five.
    No approximation or classification rule. The last theorem quantifies over
    the two inputs and the output coordinate, and exhibits actual weights. -/

noncomputable section
namespace WidthFive

def t : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 2)

lemma quartic : t^4 = 5*t^2 - 5 := by
  have h : t^2 = (5 + Real.sqrt 5) / 2 :=
    Real.sq_sqrt (div_nonneg (add_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by norm_num))
  rw [show t^4 = (t^2)^2 by ring, h]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

abbrev R := Fin 5

-- Exact tables for cos and sin. Only their algebraic identities are needed.
def C : R → ℝ := ![1, (t^2-3)/2, (2-t^2)/2, (2-t^2)/2, (t^2-3)/2]
def S : R → ℝ := ![0, t/2, (t^3-3*t)/2, (3*t-t^3)/2, -t/2]

lemma fifth : t^5 = 5*t^3 - 5*t := by linear_combination t * quartic
lemma sixth : t^6 = 20*t^2 - 25 := by linear_combination (t^2+5) * quartic

set_option maxHeartbeats 2000000 in
lemma cadd (a b : R) : C (a+b) = C a * C b - S a * S b := by
  fin_cases a <;> fin_cases b <;> norm_num [C, S, Fin.add_def] <;>
    ring_nf <;> simp only [sixth, quartic] <;> ring

set_option maxHeartbeats 2000000 in
lemma sadd (a b : R) : S (a+b) = S a * C b + C a * S b := by
  fin_cases a <;> fin_cases b <;> norm_num [C, S, Fin.add_def] <;>
    ring_nf <;> simp only [fifth] <;> ring

lemma cneg (a : R) : C (-a) = C a := by
  fin_cases a <;> rfl

lemma sneg (a : R) : S (-a) = -S a := by
  fin_cases a <;> norm_num [S, Fin.neg_def] <;> ring

def D (a : R) := a+a

lemma twice (a : R) : D (D a) = -a := by revert a; decide
lemma dadd (a b : R) : D (a+b) = D a + D b := by revert a b; decide
lemma dsub (a b : R) : D (a-b) = D a - D b := by revert a b; decide

lemma circle (a : R) : C a ^ 2 + S a ^ 2 = 1 := by
  have h := cadd a (-a)
  rw [add_neg_cancel, cneg, sneg, show C 0 = 1 by rfl] at h
  linear_combination -h

lemma kernel (a : R) : 1 + 2*C a + 2*C (D a) = if a = 0 then 5 else 0 := by
  fin_cases a <;> norm_num [C, D, Fin.add_def] <;> ring

lemma delta (a c : R) :
    (1 + 2*C c*C a + 2*S c*S a + 2*C (D c)*C (D a) + 2*S (D c)*S (D a)) / 5 =
    if a = c then 1 else 0 := by
  have h := kernel (a-c)
  rw [dsub, sub_eq_add_neg, sub_eq_add_neg, cadd, cadd, cneg, cneg, sneg, sneg, ← sub_eq_add_neg] at h
  split
  · next he => rw [ite_eq_left (sub_eq_zero.mpr he)] at h; linear_combination h/5
  · next he => rw [ite_eq_right (mt sub_eq_zero.mp he)] at h; linear_combination h/5

abbrev J := Fin 8
def Z (a : R) := C a - S a

-- The first neuron is a paid constant. Each affine offset goes in the left table.
def left (a : R) : J → ℝ :=
  ![1, S a, C a, C (D a), S (D a),
    Z a + Z (D a) + 3/4, Z a - 2*Z (D a) + 3/2, Z a + Z (D a)/2 + 1/4]
def right (b : R) : J → ℝ :=
  ![0, S b, -C b, C (D b), -S (D b),
    Z b + Z (D b), Z b - 2*Z (D b), Z b + Z (D b)/2]

def hidden (a b : R) (j : J) := (left a j + right b j)^2

def M (h : J → ℝ) := -2/3*h 5 + 1/15*h 6 + 8/5*h 7 + h 0/8
def N (h : J → ℝ) := 2/3*h 5 + 2/15*h 6 - 4/5*h 7 - 5/8*h 0

lemma mix1 (a b : R) : M (hidden a b) = (Z a + Z b)^2 - (Z (D a) + Z (D b)) := by
  simp [M, hidden, left, right]
  ring

lemma mix2 (a b : R) : N (hidden a b) = (Z (D a) + Z (D b))^2 + (Z a + Z b) := by
  simp [N, hidden, left, right]
  ring

def cosine1 (h : J → ℝ) := 2*h 0 - h 1 - h 2
def cosine2 (h : J → ℝ) := h 3 + h 4 - 2*h 0
def sine1 (h : J → ℝ) := 2*h 0 - M h + h 1 - h 2
def sine2 (h : J → ℝ) := 2*h 0 - N h + h 3 - h 4

lemma readC (a b : R) : cosine1 (hidden a b) = 2*C (a+b) := by
  rw [cadd]
  simp [cosine1, hidden, left, right]
  linear_combination -circle a - circle b

lemma readC2 (a b : R) : cosine2 (hidden a b) = 2*C (D (a+b)) := by
  rw [dadd, cadd]
  simp [cosine2, hidden, left, right]
  linear_combination circle (D a) + circle (D b)

lemma readS (a b : R) : sine1 (hidden a b) = 2*S (a+b) := by
  rw [sine1, mix1, sadd]
  simp [hidden, left, right, Z]
  rw [D, D, cadd, cadd, sadd, sadd]
  linear_combination -circle a - circle b

lemma readS2 (a b : R) : sine2 (hidden a b) = 2*S (D (a+b)) := by
  rw [sine2, mix2, dadd, sadd]
  have hc (x : R) : C x = C (D x)*C (D x) - S (D x)*S (D x) := by
    rw [← cadd, show D x + D x = -x from twice x, cneg]
  have hs (x : R) : -S x = S (D x)*C (D x) + C (D x)*S (D x) := by
    rw [← sadd, show D x + D x = -x from twice x, sneg]
  simp [hidden, left, right, Z]
  linear_combination -circle (D a) - circle (D b) - hc a - hc b - hs a - hs b

def decode (c : R) (h : J → ℝ) :=
  (h 0 + C c*cosine1 h + S c*sine1 h + C (D c)*cosine2 h + S (D c)*sine2 h) / 5

lemma correct (a b c : R) : decode c (hidden a b) = if a+b = c then 1 else 0 := by
  rw [decode, readC, readC2, readS, readS2, ← delta]
  simp [hidden, left, right]
  ring

-- Readout column j is the decoder applied to basis vector j.
def weight (j : J) (c : R) := decode c (fun i => if i = j then 1 else 0)

set_option maxHeartbeats 1500000 in
lemma readout (h : J → ℝ) (c : R) : ∑ j : J, weight j c * h j = decode c h := by
  simp [Fin.sum_univ_succ, weight, decode, cosine1, sine1, cosine2, sine2, M, N, J]
  ring

theorem width_eight :
    ∃ (u v : R → J → ℝ) (V : J → R → ℝ), ∀ a b c : R,
      ∑ j : J, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0 := by
  refine ⟨left, right, weight, fun a b c => ?_⟩
  exact (readout (hidden a b) c).trans (correct a b c)

-- Negative control. Zeroing only the constant neuron's readout changes
-- coordinate zero by exactly 1/5 at every input pair.
theorem remove_constant (a b : R) :
    (∑ j : J, (if j = 0 then 0 else weight j 0) * hidden a b j) =
      (if a+b = 0 then 1 else 0) - 1/5 := by
  rw [← correct, ← readout]
  have hw : weight 0 0 = 1/5 := by
    norm_num [weight, decode, cosine1, sine1, cosine2, sine2, M, N, C, S, D, Fin.add_def,
      show (2:J) ≠ 0 by decide, show (3:J) ≠ 0 by decide, show (4:J) ≠ 0 by decide]
  have hu : hidden a b 0 = 1 := by simp [hidden, left, right]
  simp [Fin.sum_univ_succ, hw, hu, J]

#print axioms width_eight
#print axioms remove_constant
end WidthFive
