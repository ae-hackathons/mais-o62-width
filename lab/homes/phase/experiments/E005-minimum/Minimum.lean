import Reduction
import Rigidity
import Harmonics

/-! Exact minimum width for one-hot quadratic addition modulo five. -/

namespace Lower
open WidthFive

/-- There is no frequency or non-degeneracy assumption on the weights. -/
theorem no_seven :
    ¬ ∃ (u v : Fin 5 → Fin 7 → ℝ) (V : Fin 7 → Fin 5 → ℝ), ∀ a b c : Fin 5,
      ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0 := by
  intro hf
  obtain ⟨u,v,q,d,h⟩ := project hf
  choose s f hu using fun j => expand (fun a => u a j)
  choose t g hv using fun j => expand (fun b => v b j)
  have hm := bilinear u v q d h s t f g hu hv
  obtain ⟨block, hc, hp, hq, hi, ho⟩ := rigid q f (fun j y => 2 * g j y) hm
  exact impossible block u v q d s f h hu hc hp hq hi ho

/-- This includes width zero. Larger networks can pad the checked witness. -/
theorem width_iff (n : ℕ) : Fit n ↔ 8 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact no_seven (pad h (show n ≤ 7 by omega))
  · exact pad (m := 8) WidthFive.width_eight

/-- Expose both sides with all quantifiers and the target spelled out. -/
theorem minimum (n : ℕ) :
    (∃ (u v : Fin 5 → Fin n → ℝ) (V : Fin n → Fin 5 → ℝ), ∀ a b c : Fin 5,
      ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0) ↔ 8 ≤ n :=
  width_iff n

#print axioms no_seven
#print axioms minimum
end Lower
