import Fourier
import Cubic
import Mathlib.Tactic.Linarith

/-! Single-frequency tables and the coefficients that survive projection
onto one input. The right table has no support restriction. -/
noncomputable section
namespace Sides
open WidthFive

abbrev H := Fin 8 → ℝ
abbrev Y := Fin 5 → ℝ
abbrev Readout := H →ₗ[ℝ] Y
abbrev Space := Submodule ℝ H
abbrev OutSpace := Submodule ℝ Y

def arg (k : Bool) (i : Fin 5) : Fin 5 := if k then D i else i
def PureAt (k : Bool) (u : Fin 5 → ℝ) : Prop :=
  ∃ t a b : ℝ, ∀ i, u i = t + a * C (arg k i) + b * S (arg k i)
def Pure (u : Fin 5 → ℝ) : Prop := ∃ k, PureAt k u

def Fits {n : ℕ} (u v : Fin 5 → Fin n → ℝ) (V : Fin n → Fin 5 → ℝ) : Prop :=
  ∀ a b c : Fin 5, ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0

def cosOut (k : Bool) : Y := fun c => 2/5 * C (arg k c)
def sinOut (k : Bool) : Y := fun c => 2/5 * S (arg k c)

structure Block where
  z : Fin 8 → ℂ
  w : Fin 8 → ℂ
  t : H

namespace Block
variable (B : Block)
def goodR : H := fun j => (B.z j * B.w j).re
def goodI : H := fun j => (B.z j * B.w j).im
def badR : H := fun j => (B.z j * star (B.w j)).re
def badI : H := fun j => (B.z j * star (B.w j)).im
def sqR : H := fun j => (B.z j ^ 2).re
def sqI : H := fun j => (B.z j ^ 2).im
def linR : H := fun j => B.t j * (B.z j).re
def linI : H := fun j => B.t j * (B.z j).im
def squares : Space := Submodule.span ℝ {B.sqR, B.sqI}
def products : Space := Submodule.span ℝ {B.goodR, B.goodI}
def Reject (V : Readout) : Prop := V B.badR = 0 ∧ V B.badI = 0
def Match (V : Readout) (k : Bool) : Prop :=
  V B.goodR = cosOut k ∧ V B.goodI = sinOut k
end Block

/-- The two blocks use frequencies one and two, respectively. The sign
in the last equation reflects doubling frequency two to minus one. -/
structure Equations (V : Readout) (B E : Block) : Prop where
  onto : Function.Surjective V
  split : ∀ j, B.z j = 0 ∨ E.z j = 0
  bmatch : B.Match V false
  ematch : E.Match V true
  breject : B.Reject V
  ereject : E.Reject V
  bcos : V (B.sqR + (4 : ℝ) • E.linR) = 0
  bsin : V (B.sqI + (4 : ℝ) • E.linI) = 0
  ecos : V (E.sqR + (4 : ℝ) • B.linR) = 0
  esin : V (E.sqI - (4 : ℝ) • B.linI) = 0
end Sides
