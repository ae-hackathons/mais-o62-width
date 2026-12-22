import Crossing
import JointRank

/-! On rows missed by both matched products, only the kernel contributes. -/
namespace Overlap
open Sides Module LinearMap Submodule

theorem remainder {V B E} (h : Coeff V B E) {r s : H} (hr : r ∈ ker V) (hs : s ∈ ker V)
    (ra : Supported r (Hit B)) (sb : Supported s (Hit E)) (ho : SomeRow (Both B E))
    (hi : SomeRow (Excl B E)) (hj : SomeRow (Excl E B)) :
    (∀ x ∈ joint V B E, ∀ f, Neither B E f → x f = 0) ∨
    (One (joint V B E) (Neither B E) ∧
      ((∀ i, Excl B E i → Meet B.z E.w i) ∨ (∀ i, Excl B E i → Meet E.z B.w i) ∨
       (∀ i, Excl E B i → Meet E.z B.w i) ∨ (∀ i, Excl E B i → Meet B.z E.w i))) := by
  have restrict (x : H) (hx : x ∈ joint V B E) :
      ∃ y ∈ ker V, ∀ l, Neither B E l → x l = y l := by
    obtain ⟨y,hy,a,b,he⟩ := on_excl hx
    exact ⟨y,hy,fun l hl => by simp [he l hl.2, good_zero hl.1]⟩
  by_cases hz : ∀ x ∈ ker V, ∀ f, Neither B E f → x f = 0
  · left
    intro x hx f hf
    obtain ⟨y,hy,he⟩ := restrict x hx
    exact (he f hf).trans (hz y hy f hf)
  right
  push_neg at hz
  obtain ⟨t,ht,f,hf,tf⟩ := hz
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  have rz (l) (hl : ¬ Hit B l) : r l = 0 := not_not.mp (mt (ra l).mp hl)
  have sz (l) (hl : ¬ Hit E l) : s l = 0 := not_not.mp (mt (sb l).mp hl)
  have basis := frame (kernel_dim h.onto) ht hr hs tf (rz f hf.1) (sz f hf.2)
    ((ra i).mpr hi.1) (sz i hi.2) ((sb j).mpr hj.1)
  have vanish (x : H) (hx : x ∈ ker V) (xf : x f = 0) :
      ∃ a b : ℝ, ∀ l, x l = a * r l + b * s l := by
    obtain ⟨c,a,b,he⟩ := basis x hx
    have hc : c = 0 := (mul_eq_zero.mp (show c * t f = 0 by
      simpa [rz f hf.1, sz f hf.2] using (he f).symm.trans xf)).resolve_right tf
    exact ⟨a,b,fun l => by simp [he l,hc]⟩
  constructor
  · refine ⟨f,fun x hx xf l hl => ?_⟩
    obtain ⟨y,hy,he⟩ := restrict x hx
    obtain ⟨a,b,ha⟩ := vanish y hy ((he f hf).symm.trans xf)
    simp [he l hl, ha l, rz l hl.1, sz l hl.2]
  obtain ⟨o,ho⟩ := ho
  -- The chosen cross tensor vanishes at f, so its nonzero column uses
  -- at least one of the two supported directions on every exclusive row there.
  have cover {z w : Z} (T : Tensor (ker V) z w) (mo : Meet z w o) (mf : ¬ Meet z w f) :
      (∀ l, Excl B E l → Meet z w l) ∨ (∀ l, Excl E B l → Meet z w l) := by
    obtain ⟨x,hx,xo,hz⟩ := tensor_pick T mo
    obtain ⟨a,b,he⟩ := vanish x hx (hz f mf)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => xo (by simp [he o, ha, hb])
      right
      intro l hl
      by_contra hn
      exact mul_ne_zero hb ((sb l).mpr hl.1) (by
        simpa [he l, ha] using hz l hn)
    · left
      intro l hl
      by_contra hn
      exact mul_ne_zero ha ((ra l).mpr hl.1) (by
        simpa [he l, sz l hl.2] using hz l hn)
  by_cases mf : Meet B.z E.w f
  · have no : ¬ Meet E.z B.w f := fun m => hf.1 ⟨mf.1,m.2⟩
    rcases cover h.other ⟨ho.2.1,ho.1.2⟩ no with hI | hJ
    · exact Or.inr (Or.inl hI)
    · exact Or.inr (Or.inr (Or.inl hJ))
  · rcases cover h.cross ⟨ho.1.1,ho.2.2⟩ mf with hI | hJ
    · exact Or.inl hI
    · exact Or.inr (Or.inr (Or.inr hJ))

#print axioms remainder
end Overlap
