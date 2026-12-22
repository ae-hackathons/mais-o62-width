import Mathlib

/-!
# Shared definitions for the proof of Theorem A (lab experiment E021)

Rows of a network give rank-one tensors `x j ⊗ y j` on a coordinate type `K`.
The target of an output coordinate `o` is the single diagonal entry `(o, o)`.
-/

namespace O62Width

/-- The rank-one tensor of row `j`, as a function on `K × K`. -/
def tens {ι K : Type*} (x y : ι → K → ℂ) (j : ι) : K × K → ℂ :=
  fun kl => x j kl.1 * y j kl.2

/-- The tensor with a single `1` at `(o, o)`. -/
def diagT {K : Type*} [DecidableEq K] (o : K) : K × K → ℂ :=
  fun kl => if kl.1 = o ∧ kl.2 = o then 1 else 0

/-- Outputs `o` and `o'` use a common row of `I` under the coefficients `c`. -/
def Shares {ι K : Type*} (I : Finset ι) (c : K → ι → ℂ) (o o' : K) : Prop :=
  ∃ j ∈ I, c o j ≠ 0 ∧ c o' j ≠ 0

/-- `O` is connected under `Shares`: its only nonempty subset closed under sharing
a row with an element of `O` is `O` itself. -/
def SharesConnected {ι K : Type*} (I : Finset ι) (c : K → ι → ℂ) (O : Finset K) : Prop :=
  ∀ S ⊆ O, S.Nonempty → (∀ o ∈ S, ∀ o' ∈ O, Shares I c o o' → o' ∈ S) → S = O

end O62Width
