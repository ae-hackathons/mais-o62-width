import Overlap

/-! Same network, both input orientations and their marginal terms.
A Tilt column is linear on the first block and quadratic on the other.
Its orientation depends on which doubled frequency crosses the sign. -/
namespace Sharp
open Overlap Sides LinearMap

def rev (B : Block) : Block := ⟨B.w,B.z,B.t⟩

def Tilt (K : Space) (B E : Block) : Prop :=
  ∃ x : Z, memC K x ∧
    (∀ i, E.z i = 0 → x i = ((4 * B.t i : ℝ) : ℂ) * B.z i) ∧
    ((∀ i, B.z i = 0 → x i = E.z i ^ 2) ∨
     (∀ i, B.z i = 0 → x i = star (E.z i ^ 2)))

structure Strong (V : Readout) (B E : Block) : Prop where
  base : Coeff V B E
  flip : Coeff V (rev B) (rev E)
  bt : Tilt (ker V) B E
  et : Tilt (ker V) E B
  brt : Tilt (ker V) (rev B) (rev E)
  ert : Tilt (ker V) (rev E) (rev B)

end Sharp
