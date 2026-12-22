import ProductLines
import Crossing

/-! On rows carrying only the first matched frequency, two coordinates
determine the restriction of every column of the seven-dimensional span.
A cross term present throughout reduces this to one coordinate. -/
noncomputable section
namespace Overlap
open Sides Module LinearMap Submodule

variable {V : Readout} {B E : Block} {k : Bool} {P : Rows} {r s : H}

private lemma one_of_good (hl : Line (ker V) P r) (hp : ∀ i, P i → Excl B E i)
    (hs : ∃ z ∈ ker V, ∀ i, P i → z i ≠ 0)
    (hg : ∃ c : ℂ, ∀ i, P i → B.z i * B.w i = (r i : ℂ) * c) :
    One (joint V B E) P := by
  obtain ⟨z,hz,hs⟩ := hs
  obtain ⟨t,ht⟩ := hl z hz
  have hr : ∀ i, P i → r i ≠ 0 := fun i hi h => hs i hi (by rw [ht i hi,h,mul_zero])
  obtain ⟨c,hc⟩ := hg
  apply Line.one _ hr
  intro x hx
  obtain ⟨y,hy,a,b,he⟩ := on_excl hx
  obtain ⟨d,hd⟩ := hl y hy
  refine ⟨d+a*c.re+b*c.im,fun i hi => ?_⟩
  rw [he i (hp i hi).2, hd i hi, hc i hi]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma two_of_pure (br : B.Reject V) (hm : Marginal (ker V) B E)
    (hl : Line (ker V) (Excl B E) r) (hr : Supported r (Hit B))
    (hi : SomeRow (Excl B E)) (he : ∀ i, Excl B E i → ¬ Meet E.z B.w i) :
    Two (joint V B E) (Excl B E) := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨c,f,hc⟩ := pure_on_line br hl hm (fun l h =>
    ⟨h.1.1,not_not.mp fun hn => he l h ⟨hn,h.1.2⟩⟩)
  apply two_of_repr (f := f) hi ((hr i).mpr hi.1)
  intro x hx
  obtain ⟨y,hy,a,b,hh⟩ := on_excl hx
  obtain ⟨d,hd⟩ := hl y hy
  refine ⟨d,a*c.re+b*c.im,fun l h => ?_⟩
  rw [hh l h.2, hd l h, hc l h]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross_disjoint {i : Ix} (h : Excl B E i) (a : Meet B.z E.w i)
    (b : Meet E.z B.w i) : False := h.2 ⟨b.1,a.2⟩

private lemma partition_two (hd : finrank ℝ (ker V) = 3) (br : B.Reject V)
    (dc : Tensor (ker V) B.z E.w) (ec : Tensor (ker V) E.z B.w)
    (hr : r ∈ ker V) (hs : s ∈ ker V) (ra : Supported r (Hit B)) (sb : Supported s (Hit E))
    (hj : SomeRow (Excl E B)) (di : ∃ i, Excl B E i ∧ Meet B.z E.w i)
    (ei : ∃ i, Excl B E i ∧ Meet E.z B.w i) :
    Two (joint V B E) (Excl B E) := by
  obtain ⟨i,hi,mi⟩ := di
  obtain ⟨j,hj,mj⟩ := ei
  obtain ⟨x,hx,xi,xz⟩ := tensor_pick dc mi
  obtain ⟨y,hy,yj,yz⟩ := tensor_pick ec mj
  have sz (l) (hl : Excl B E l) : s l = 0 := not_not.mp (fun h => hl.2 ((sb l).mp h))
  have sn : ∃ k, s k ≠ 0 := by
    obtain ⟨k,hk⟩ := (show SomeRow (Excl E B) from by assumption)
    exact ⟨k,(sb k).mpr hk.1⟩
  obtain ⟨k,sk⟩ := sn
  have basis := frame hd hx hy hs xi (yz i (cross_disjoint hi mi)) (sz i hi) yj (sz j hj) sk
  let P₁ : Rows := fun l => Excl B E l ∧ Meet B.z E.w l
  let P₂ : Rows := fun l => Excl B E l ∧ Meet E.z B.w l
  have hl : Line (ker V) P₁ x := by
    intro w hw
    obtain ⟨a,b,c,h⟩ := basis w hw
    exact ⟨a,fun l h' => by simp [h l,sz l h'.1,yz l (cross_disjoint h'.1 h'.2)]⟩
  have hr' : Line (ker V) P₂ y := by
    intro w hw
    obtain ⟨a,b,c,h⟩ := basis w hw
    exact ⟨b,fun l h' => by
      simp [h l,sz l h'.1,xz l (fun hh => cross_disjoint h'.1 hh h'.2)]⟩
  obtain ⟨a,ha⟩ := one_of_good hl (fun _ h => h.1) ⟨r,hr,fun l h => (ra l).mpr h.1.1⟩
    (good_on_line br hl dc ⟨i,⟨hi,mi⟩,mi⟩)
  obtain ⟨b,hb⟩ := one_of_good hr' (fun _ h => h.1) ⟨r,hr,fun l h => (ra l).mpr h.1.1⟩
    (good_on_line_right br hr' ec ⟨j,⟨hj,mj⟩,mj⟩)
  refine ⟨a,b,fun w hw wa wb l hl' => ?_⟩
  by_cases dm : Meet B.z E.w l
  · exact ha w hw wa l ⟨hl',dm⟩
  by_cases em : Meet E.z B.w l
  · exact hb w hw wb l ⟨hl',em⟩
  obtain ⟨α,β,γ,h⟩ := basis r hr
  exact ((ra l).mpr hl'.1 (by simp [h l,xz l dm,yz l em,sz l hl'])).elim

theorem exclusive_sample (hd : finrank ℝ (ker V) = 3)
    (br : B.Reject V) (em : E.Match V k) (er : E.Reject V)
    (dc : Tensor (ker V) B.z E.w) (ec : Tensor (ker V) E.z B.w)
    (hm : Marginal (ker V) B E) (hr : r ∈ ker V) (hs : s ∈ ker V)
    (ra : Supported r (Hit B)) (sb : Supported s (Hit E))
    (ho : SomeRow (Both B E)) (hi : SomeRow (Excl B E)) (hj : SomeRow (Excl E B)) :
    Two (joint V B E) (Excl B E) ∧
    (((∀ i, Excl B E i → Meet B.z E.w i) ∨ (∀ i, Excl B E i → Meet E.z B.w i)) →
     One (joint V B E) (Excl B E)) := by
  have hrp (i) (h : Excl B E i) := (ra i).mpr h.1
  have hs0 (i) (h : Excl B E i) : s i = 0 := not_not.mp (fun hn => h.2 ((sb i).mp hn))
  have hsn : ∃ l, s l ≠ 0 := by obtain ⟨l,hl⟩ := hj; exact ⟨l,(sb l).mpr hl.1⟩
  by_cases hl : Line (ker V) (Excl B E) r
  · by_cases di : ∃ i, Excl B E i ∧ Meet B.z E.w i
    · have hh := one_of_good hl (fun _ h => h) ⟨r,hr,hrp⟩ (good_on_line br hl dc di)
      exact ⟨hh.two,fun _ => hh⟩
    by_cases ei : ∃ i, Excl B E i ∧ Meet E.z B.w i
    · have hh := one_of_good hl (fun _ h => h) ⟨r,hr,hrp⟩ (good_on_line_right br hl ec ei)
      exact ⟨hh.two,fun _ => hh⟩
    push_neg at di ei
    refine ⟨two_of_pure br hm hl ra hi ei,fun hh => ?_⟩
    obtain ⟨i,hi⟩ := hi
    exact (hh.elim (fun h => di i hi (h i hi)) (fun h => ei i hi (h i hi))).elim
  obtain ⟨di,ei⟩ := both_meet em er sb (off_line hd hr hs hi hrp hs0 hsn hl) dc ec ho
  refine ⟨partition_two hd br dc ec hr hs ra sb hj di ei,fun hh => ?_⟩
  rcases hh with h|h
  · obtain ⟨i,hi,mi⟩ := ei
    exact (cross_disjoint hi (h i hi) mi).elim
  · obtain ⟨i,hi,mi⟩ := di
    exact (cross_disjoint hi mi (h i hi)).elim

#print axioms exclusive_sample
end Overlap
