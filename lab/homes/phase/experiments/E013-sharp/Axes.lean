import Separation
import Restricted

/-! The cubic needs a nonzero column parallel to the local left
frequencies. We obtain it from an interaction, or from the offset
when neither interaction occurs. -/
noncomputable section
namespace Sharp
open Overlap Sides LinearMap Module Submodule
variable {V : Readout} {B E : Block} {k k' : Bool} {s : H}

lemma tensor_axis (t : Tensor (ker V) B.z E.w) (i : Ix)
    (hz : B.z i ≠ 0) (he : E.z i = 0) (hw : E.w i ≠ 0) : Axis V B E := by
  let K := ker V
  by_cases hr : (E.w i).re = 0
  · let f : H := fun j => 2 * (E.w j).im
    let x : Z := fun j => (f j : ℂ) * B.z j
    have hn : (E.w i).im ≠ 0 := fun hh => hw (Complex.ext hr hh)
    have hne : f i ≠ 0 := mul_ne_zero two_ne_zero hn
    refine ⟨f,x,⟨?_,?_⟩,fun _ _ => rfl,i,he,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) hz⟩
    · convert K.sub_mem t.1.2 t.2.2 using 1
      funext j
      simp [x,f]
      ring
    · convert K.sub_mem t.2.1 t.1.1 using 1
      funext j
      simp [x,f]
      ring
  · let f : H := fun j => 2 * (E.w j).re
    let x : Z := fun j => (f j : ℂ) * B.z j
    have hne : f i ≠ 0 := mul_ne_zero two_ne_zero hr
    refine ⟨f,x,⟨?_,?_⟩,fun _ _ => rfl,i,he,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) hz⟩
    · convert K.add_mem t.1.1 t.2.1 using 1
      funext j
      simp [x,f]
      ring
    · convert K.add_mem t.1.2 t.2.2 using 1
      funext j
      simp [x,f]
      ring

lemma offset_axis (em : E.Match V k') (thin : Thin E) (sb : Supported s (Hit E))
    (ha : Away V B s) (bt : Tilt (ker V) B E)
    (bs : ∀ i, Hit B i → E.z i = 0) (es : ∀ i, Hit E i → B.z i = 0) : Axis V B E := by
  classical
  obtain ⟨x,hx,hl,hq⟩ := bt
  refine ⟨fun i => 4 * B.t i, x, hx, hl, ?_⟩
  by_contra! hn
  obtain ⟨a,ha'⟩ := ha _ hx.1 (fun i hi => congrArg Complex.re (hn i (bs i hi)))
  obtain ⟨b,hb'⟩ := ha _ hx.2 (fun i hi => congrArg Complex.im (hn i (bs i hi)))
  let T := trim E (Hit E) 0
  have hr : finrank ℝ T.squares = 2 := trim_squares em thin (fun _ h => h) 0
  have hzero (i) (hi : ¬ Hit E i) : s i = 0 := not_not.mp (mt (sb i).mp hi)
  have hs : T.sqR ∈ span ℝ {s} ∧ T.sqI ∈ span ℝ {s} := by
    rcases hq with hq|hq
    · constructor
      · refine mem_span_singleton.mpr ⟨a,?_⟩
        funext i
        by_cases hi : Hit E i
        · simp only [T,trim,Block.sqR,ite_eq_left hi,Pi.smul_apply,smul_eq_mul]
          exact (ha' i).symm.trans (congrArg Complex.re (hq i (es i hi)))
        · simp [T,trim,Block.sqR,hi,hzero i hi]
      · refine mem_span_singleton.mpr ⟨b,?_⟩
        funext i
        by_cases hi : Hit E i
        · simp only [T,trim,Block.sqI,ite_eq_left hi,Pi.smul_apply,smul_eq_mul]
          exact (hb' i).symm.trans (congrArg Complex.im (hq i (es i hi)))
        · simp [T,trim,Block.sqI,hi,hzero i hi]
    · constructor
      · refine mem_span_singleton.mpr ⟨a,?_⟩
        funext i
        by_cases hi : Hit E i
        · simp only [T,trim,Block.sqR,ite_eq_left hi,Pi.smul_apply,smul_eq_mul]
          simpa only [Complex.star_def,Complex.conj_re] using
            (ha' i).symm.trans (congrArg Complex.re (hq i (es i hi)))
        · simp [T,trim,Block.sqR,hi,hzero i hi]
      · refine mem_span_singleton.mpr ⟨-b,?_⟩
        funext i
        by_cases hi : Hit E i
        · simp only [T,trim,Block.sqI,ite_eq_left hi,Pi.smul_apply,smul_eq_mul,neg_mul]
          have hl' := (hb' i).symm.trans (congrArg Complex.im (hq i (es i hi)))
          simpa only [Complex.star_def,Complex.conj_im,neg_neg] using congrArg Neg.neg hl'
        · simp [T,trim,Block.sqI,hi,hzero i hi]
  have hh : T.squares ≤ span ℝ {s} := span_le.mpr (by
    intro l hl'
    rcases hl' with rfl|hl'
    · exact hs.1
    · exact Set.mem_singleton_iff.mp hl' ▸ hs.2)
  have hu := finrank_mono hh
  rw [hr,finrank_span_singleton (sb.nontrivial em)] at hu
  omega

lemma one_side (hd : finrank ℝ (ker V) = 3)
    (bm : B.Match V k) (br : B.Reject V) (em : E.Match V k') (er : E.Reject V)
    (dc : Tensor (ker V) B.z E.w) (ec : Tensor (ker V) E.z B.w)
    (mb : Marginal (ker V) B E) (me : Marginal (ker V) E B) (bt : Tilt (ker V) B E)
    (hn : Apart B E) (he : ∀ i, ¬ Meet E.z B.w i) :
    finrank ℝ ((joint V B E).map (cut (fun i => E.z i = 0))) ≤ 3 := by
  obtain ⟨s,hs,sb⟩ := support_column er
  obtain ⟨r,hr,ra⟩ := support_column br
  have ha := away hd bm br em dc ec mb hs sb hn
  have hb := away hd em er bm ec dc me hr ra hn.symm
  have thB := thin_of_away bm br ra hn.symm hb
  have thE := thin_of_away em er sb hn ha
  have bs (i) (hi : Hit B i) : E.z i = 0 := not_not.mp fun hz => he i ⟨hz,hi.2⟩
  have sv (i) (hi : E.z i = 0) : s i = 0 := not_not.mp fun sn => ((sb i).mp sn).1 hi
  apply local_bound hd bm br thB ⟨s,hs,sb.nontrivial em,sv⟩ bs mb
  by_cases ho : SomeRow (Meet B.z E.w)
  · obtain ⟨i,hi,di⟩ := crosses em er sb ha dc ho
    exact tensor_axis dc i di.1 (bs i hi) di.2
  · exact offset_axis em thE sb ha bt bs (fun i hi =>
      not_not.mp fun hz => ho ⟨i,hz,hi.2⟩)

#print axioms one_side
end Sharp
