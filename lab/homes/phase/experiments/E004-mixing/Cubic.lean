import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Section 3 of PROOF.md, the homogeneous cubic step over the reals.
This file does not assume or prove the preceding dimension count. -/
namespace Mixing
noncomputable section
abbrev Plane := ℝ × ℝ
def det (p q : Plane) := p.1 * q.2 - p.2 * q.1

-- The real matrix [a b; c d] acts on the real and imaginary parts of z².
def sqMap (a b c d : ℝ) (p : Plane) : Plane :=
  (a*(p.1^2 - p.2^2) + b*(2*p.1*p.2), c*(p.1^2 - p.2^2) + d*(2*p.1*p.2))

def Q (a b c d : ℝ) (p : Plane) := det (sqMap a b c d p) p

-- Homogeneous cubic interpolation cleared of denominators.
set_option maxHeartbeats 8000000 in
lemma interpolate (a b c d : ℝ) (p q r s t : Plane) :
    Q a b c d t * (det p q * det p r * det p s * det q r * det q s * det r s) =
      Q a b c d p * (det t q * det t r * det t s * det q r * det q s * det r s)
    - Q a b c d q * (det t p * det t r * det t s * det p r * det p s * det r s)
    + Q a b c d r * (det t p * det t q * det t s * det p q * det p s * det q s)
    - Q a b c d s * (det t p * det t q * det t r * det p q * det p r * det q r) := by
  simp only [Q, det, sqMap]
  ring

theorem four_lines (a b c d : ℝ) (p q r s : Plane)
    (pq : det p q ≠ 0) (pr : det p r ≠ 0) (ps : det p s ≠ 0)
    (qr : det q r ≠ 0) (qs : det q s ≠ 0) (rs : det r s ≠ 0)
    (hp : Q a b c d p = 0) (hq : Q a b c d q = 0)
    (hr : Q a b c d r = 0) (hs : Q a b c d s = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h (t : Plane) : Q a b c d t = 0 := by
    have eq := interpolate a b c d p q r s t
    rw [hp, hq, hr, hs] at eq
    simp only [zero_mul, sub_zero, add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero pq pr) ps) qr) qs) rs)
  have h1 := h (1,0)
  have hi := h (0,1)
  have hu := h (1,1)
  have hv := h (1,-1)
  norm_num [Q, det, sqMap] at h1 hi hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hi
  · linear_combination hu/4 + hv/4
  · exact h1
  · linear_combination hv/4 - hu/4

#print axioms four_lines
end
end Mixing
