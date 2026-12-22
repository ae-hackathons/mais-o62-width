/-
Algebraic obstruction from Section 3 of PROOF.md, in a field.
The Fourier reduction and the tensor-rank rigidity lemma remain on paper.
-/
import Std

namespace Phase
open Lean.Grind

variable {K : Type} [Field K]

private theorem orthogonal (a b c d s t : K)
    (hs : s ≠ 0) (hdet : a*d - b*c ≠ 0)
    (hR : s*(a*a-b*b) + t*(c*c-d*d) = 0)
    (hI : s*(a*b) + t*(c*d) = 0) : a*c + b*d = 0 := by
  have h : s*((a*d-b*c)*(a*c+b*d)) = 0 := by
    have h₁ := congrArg (fun x => x*(c*d)) hR
    have h₂ := congrArg (fun x => x*(c*c-d*d)) hI
    dsimp at h₁ h₂
    grind
  exact (Field.of_mul_eq_zero ((Field.of_mul_eq_zero h).resolve_left hs)).resolve_left hdet

/-- Three real plane vectors (a,b), (c,d), (e,f) and three output vectors
(u,v), (w,x), (y,z). Inputs are pairwise independent and the first output
is independent of each other output. Both the real part
and half the imaginary part of each square cannot sum to zero under both
output rows. These are the four equations from the two signed harmonics. -/
theorem noThreeDirections (a b c d e f u v w x y z : K)
    (h12 : a*d-b*c ≠ 0) (h13 : a*f-b*e ≠ 0) (h23 : c*f-d*e ≠ 0)
    (q12 : u*x-v*w ≠ 0) (q13 : u*z-v*y ≠ 0)
    (hR : u*(a*a-b*b) + w*(c*c-d*d) + y*(e*e-f*f) = 0)
    (kR : v*(a*a-b*b) + x*(c*c-d*d) + z*(e*e-f*f) = 0)
    (hI : u*(a*b) + w*(c*d) + y*(e*f) = 0)
    (kI : v*(a*b) + x*(c*d) + z*(e*f) = 0) : False := by
  have h₁ : a*c + b*d = 0 := by
    apply orthogonal a b c d (u*z-v*y) (w*z-x*y) q13 h12
    · have l := congrArg (fun r => r*z) hR
      have r := congrArg (fun r => r*y) kR
      dsimp at l r
      grind
    · have l := congrArg (fun r => r*z) hI
      have r := congrArg (fun r => r*y) kI
      dsimp at l r
      grind
  have h₂ : a*e + b*f = 0 := by
    apply orthogonal a b e f (u*x-v*w) (y*x-z*w) q12 h13
    · have l := congrArg (fun r => r*x) hR
      have r := congrArg (fun r => r*w) kR
      dsimp at l r
      grind
    · have l := congrArg (fun r => r*x) hI
      have r := congrArg (fun r => r*w) kI
      dsimp at l r
      grind
  have ha : (c*f-d*e)*a = 0 := by
    have l := congrArg (fun r => r*f) h₁
    have r := congrArg (fun r => r*d) h₂
    dsimp at l r
    grind
  have hb : (c*f-d*e)*b = 0 := by
    have l := congrArg (fun r => r*e) h₁
    have r := congrArg (fun r => r*c) h₂
    dsimp at l r
    grind
  have := (Field.of_mul_eq_zero ha).resolve_left h23
  have := (Field.of_mul_eq_zero hb).resolve_left h23
  grind

#print axioms noThreeDirections
end Phase
