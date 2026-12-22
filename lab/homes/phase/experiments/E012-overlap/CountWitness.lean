import OverlapDefs

/-! The exact eight-unit construction has three common mixed neurons. -/
namespace Overlap
open Sides WidthFive

private lemma mixed {u : Y} (s r : ℝ) (hr : r ≠ 0)
    (h : ∀ i, u i = WidthFive.Z i + r * WidthFive.Z (D i) + s) : ¬ Sides.Pure u := by
  rintro ⟨k, v, a, b, hk⟩
  cases k
  · apply hr
    refine (Lower.unique (s - v) (1 - a) (-1 - b) r (-r) ?_).2.2.2.1
    intro i
    have he := (h i).symm.trans (hk i)
    simp [WidthFive.Z, arg] at he
    linear_combination he
  · apply one_ne_zero (α := ℝ)
    refine (Lower.unique (s - v) 1 (-1) (r - a) (-r - b) ?_).2.1
    intro i
    have he := (h i).symm.trans (hk i)
    simp [WidthFive.Z, arg] at he
    linear_combination he

theorem witness_three : Fits WidthFive.left WidthFive.right WidthFive.weight ∧
    ∀ j, Common WidthFive.left WidthFive.right WidthFive.weight j ↔
      j = 5 ∨ j = 6 ∨ j = 7 := by
  have hf : Fits left right weight := fun a b c =>
    (readout (hidden a b) c).trans (correct a b c)
  refine ⟨hf, fun j => ⟨?_, ?_⟩⟩
  · intro h
    fin_cases j
    · exact (h.2.1 ⟨false, 1, 0, 0, fun i => by simp [left, arg]⟩).elim
    · exact (h.2.1 ⟨false, 0, 0, 1, fun i => by simp [left, arg]⟩).elim
    · exact (h.2.1 ⟨false, 0, 1, 0, fun i => by simp [left, arg]⟩).elim
    · exact (h.2.1 ⟨true, 0, 1, 0, fun i => by simp [left, arg]⟩).elim
    · exact (h.2.1 ⟨true, 0, 0, 1, fun i => by simp [left, arg]⟩).elim
    · decide
    · decide
    · decide
  · rintro (rfl | rfl | rfl)
    · refine ⟨all_active hf _, mixed (3/4) 1 (by norm_num) ?_, mixed 0 1 (by norm_num) ?_⟩ <;>
        intro i <;> simp [left, right]
    · refine ⟨all_active hf _, mixed (3/2) (-2) (by norm_num) ?_, mixed 0 (-2) (by norm_num) ?_⟩ <;>
        intro i <;> simp [left, right] <;> ring
    · refine ⟨all_active hf _, mixed (1/4) (1/2) (by norm_num) ?_, mixed 0 (1/2) (by norm_num) ?_⟩ <;>
        intro i <;> simp [left, right] <;> ring

#print axioms witness_three
end Overlap
