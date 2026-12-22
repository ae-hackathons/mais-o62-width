import Sampling

/-! Each nonzero tensor needs two directions whenever one of its
factors participates in a matched product of rank two. -/
noncomputable section
namespace Overlap
open Sides Module LinearMap Submodule

variable {V : Readout} {B E : Block} {k : Bool} {P : Rows} {r s : H}

def Meet (z w : Z) : Rows := fun i => z i ≠ 0 ∧ w i ≠ 0

lemma tensor_pick {K : Space} {z w : Z} (T : Tensor K z w) {i : Ix} (hi : Meet z w i) :
    ∃ x ∈ K, x i ≠ 0 ∧ ∀ j, ¬ Meet z w j → x j = 0 := by
  have hz (j) (h : ¬ Meet z w j) : z j * w j = 0 := by
    by_cases hw : w j = 0
    · simp [hw]
    · simp [not_not.mp (fun hh => h ⟨hh,hw⟩)]
  by_cases hr : (z i * w i).re = 0
  · have hn : (z i * w i).im ≠ 0 := fun h =>
      mul_ne_zero hi.1 hi.2 (Complex.ext hr h)
    exact ⟨_, T.1.2, hn, fun j h => by simp [hz j h]⟩
  · exact ⟨_, T.1.1, hr, fun j h => by simp [hz j h]⟩

lemma cannot_scale (hm : B.Match V k) (hr : B.Reject V) (a b : ℝ)
    (h : ∀ i, (B.z i * B.w i).re =
      a * (B.z i * star (B.w i)).re + b * (B.z i * star (B.w i)).im) : False := by
  have he : B.goodR = a • B.badR + b • B.badI := funext h
  have hz : V B.goodR = 0 := by rw [he,map_add,map_smul,map_smul,hr.1,hr.2]; simp
  exact one_ne_zero (Block.product_injective hm 1 0 (by simpa using hz)).1

lemma lift_tensor {K : Space} {z w : Z} (T : Tensor K z w)
    (h : ∀ x ∈ K, (∀ j, P j → x j = 0) → ∃ c : ℝ, ∀ j, x j = c * s j)
    (hz : ∀ j, P j → ¬ Meet z w j) :
    ∃ a b : ℂ, (∀ j, z j * w j = (s j : ℂ) * a) ∧
      (∀ j, z j * star (w j) = (s j : ℂ) * b) := by
  have he (j) (hj : P j) : z j = 0 ∨ w j = 0 := by
    by_cases h' : z j = 0
    · exact Or.inl h'
    · exact Or.inr (not_not.mp fun hn => hz j hj ⟨h',hn⟩)
  obtain ⟨a,ha⟩ := h _ T.1.1 (by intro j hj; rcases he j hj with e|e <;> simp [e])
  obtain ⟨b,hb⟩ := h _ T.1.2 (by intro j hj; rcases he j hj with e|e <;> simp [e])
  obtain ⟨c,hc⟩ := h _ T.2.1 (by intro j hj; rcases he j hj with e|e <;> simp [e])
  obtain ⟨d,hd⟩ := h _ T.2.2 (by intro j hj; rcases he j hj with e|e <;> simp [e])
  refine ⟨⟨a,b⟩,⟨c,d⟩,fun j => ?_,fun j => ?_⟩
  · apply Complex.ext
    · simpa [mul_comm] using ha j
    · simpa [mul_comm] using hb j
  · apply Complex.ext
    · simpa [mul_comm] using hc j
    · simpa [mul_comm] using hd j

/-- If the complementary block sees two dimensions of the kernel, both
off-diagonal tensors must occur there. -/
lemma both_meet (hm : E.Match V k) (hr : E.Reject V)
    (hs : Supported s (Hit E))
    (h : ∀ x ∈ ker V, (∀ j, P j → x j = 0) → ∃ c : ℝ, ∀ j, x j = c * s j)
    (hd : Tensor (ker V) B.z E.w) (he : Tensor (ker V) E.z B.w)
    (ho : SomeRow (Both B E)) :
    (∃ j, P j ∧ Meet B.z E.w j) ∧ (∃ j, P j ∧ Meet E.z B.w j) := by
  obtain ⟨i,hi⟩ := ho
  constructor
  · by_contra! hn
    obtain ⟨a,b,ha,hb⟩ := lift_tensor hd h hn
    have hbn : b ≠ 0 := fun h0 => mul_ne_zero hi.1.1 (star_ne_zero.mpr hi.2.2)
      ((hb i).trans (by rw [h0,mul_zero]))
    have hh (j : Ix) : E.z j * E.w j = a/b * (E.z j * star (E.w j)) := by
      by_cases hj : Hit E j
      · have hw : E.w j * b = a * star (E.w j) := by
          apply mul_left_cancel₀ (show (s j : ℂ) ≠ 0 by exact_mod_cast (hs j).mpr hj)
          calc
            _ = E.w j * ((s j : ℂ) * b) := by ring
            _ = ((s j : ℂ) * a) * star (E.w j) := by rw [← ha, ← hb]; ring
            _ = _ := by ring
        rw [div_mul_eq_mul_div, eq_div_iff hbn]
        linear_combination E.z j * hw
      · rw [good_zero hj]
        rcases mul_eq_zero.mp (good_zero hj) with hz|hz <;> simp [hz]
    exact cannot_scale hm hr (a/b).re (-(a/b).im) (fun j => by
      rw [hh j,Complex.mul_re]; ring)
  · by_contra! hn
    obtain ⟨a,b,ha,hb⟩ := lift_tensor he h hn
    have hbn : star b ≠ 0 := star_ne_zero.mpr (fun h0 =>
      mul_ne_zero hi.2.1 (star_ne_zero.mpr hi.1.2) ((hb i).trans (by rw [h0,mul_zero])))
    have hh (j : Ix) : E.z j * E.w j = a / star b * star (E.z j * star (E.w j)) := by
      by_cases hj : Hit E j
      · have hz : E.z j * star b = a * star (E.z j) := by
          apply mul_left_cancel₀ (show (s j : ℂ) ≠ 0 by exact_mod_cast (hs j).mpr hj)
          have hc := congrArg star (hb j)
          rw [star_mul, star_star, star_mul, show star (s j : ℂ) = (s j : ℂ) by simp] at hc
          calc
            _ = E.z j * (star b * (s j : ℂ)) := by ring
            _ = ((s j : ℂ) * a) * star (E.z j) := by rw [← ha, ← hc]; ring
            _ = _ := by ring
        rw [div_mul_eq_mul_div, eq_div_iff hbn, star_mul, star_star]
        linear_combination E.w j * hz
      · rw [good_zero hj]
        rcases mul_eq_zero.mp (good_zero hj) with hz|hz <;> simp [hz]
    exact cannot_scale hm hr (a / star b).re (a / star b).im (fun j => by
      rw [hh j, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring)

end Overlap
