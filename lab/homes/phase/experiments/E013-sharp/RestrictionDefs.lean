import SharpDefs

noncomputable section
namespace Sharp
open Sides Overlap LinearMap Submodule

def Axis (V : Readout) (B E : Block) : Prop :=
  ∃ (t : H) (x : Z), memC (ker V) x ∧
    (∀ i, E.z i = 0 → x i = (t i : ℂ) * B.z i) ∧
    ∃ i, E.z i = 0 ∧ x i ≠ 0

def Thin (B : Block) : Prop :=
  Module.finrank ℝ (span ℝ ({B.badR,B.badI} : Set H)) ≤ 1

def cut (P : Rows) : H →ₗ[ℝ] H := by
  classical
  exact {
    toFun := fun x i => if P i then x i else 0
    map_add' := by intros; funext i; by_cases h : P i <;> simp [h]
    map_smul' := by intros; funext i; by_cases h : P i <;> simp [h] }

def trim (B : Block) (P : Rows) (t : H) : Block := by
  classical
  exact ⟨fun i => if P i then B.z i else 0, B.w, cut P t⟩


end Sharp
