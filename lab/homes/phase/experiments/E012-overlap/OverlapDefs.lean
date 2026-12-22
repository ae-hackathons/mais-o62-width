import BothSides

/-! Coefficient data for two unrestricted input tables. -/
noncomputable section
namespace Overlap
open Sides LinearMap

abbrev Z := Fin 8 → ℂ

def Common (u v : Fin 5 → H) (W : Fin 8 → Y) (j : Fin 8) : Prop :=
  Active u v W j ∧ ¬ Pure (fun i => u i j) ∧ ¬ Pure (fun i => v i j)

def Hit (B : Block) (j : Fin 8) : Prop := B.z j ≠ 0 ∧ B.w j ≠ 0

def memC (K : Space) (x : Z) : Prop :=
  (fun j => (x j).re) ∈ K ∧ (fun j => (x j).im) ∈ K

def Tensor (K : Space) (z w : Z) : Prop :=
  memC K (fun j => z j * w j) ∧ memC K (fun j => z j * star (w j))

def Marginal (K : Space) (B E : Block) : Prop :=
  ∃ x : Z, memC K x ∧ ∀ j, E.z j = 0 → x j = B.z j ^ 2

structure Coeff (V : Readout) (B E : Block) : Prop where
  onto : Function.Surjective V
  bm : B.Match V false
  em : E.Match V true
  br : B.Reject V
  er : E.Reject V
  cross : Tensor (ker V) B.z E.w
  other : Tensor (ker V) E.z B.w
  left : Marginal (ker V) B E
  right : Marginal (ker V) E B

end Overlap
