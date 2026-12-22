import RestrictionDefs

/-! On the rows where the other input coefficient vanishes, the marginal
equation identifies the restricted kernel with the two square columns. -/
namespace Sharp
open Overlap Sides LinearMap Module Submodule

theorem trim_squares {B : Block} {P : Rows} {V : Readout} {k : Bool}
    (bm : B.Match V k) (thin : Thin B) (split : ∀ i, Hit B i → P i) (t : H) :
    finrank ℝ (trim B P t).squares = 2 := by
  let D := trim B P t
  have he (i : Ix) :
      D.z i * D.w i = B.z i * B.w i ∧
      D.z i * star (D.w i) = B.z i * star (B.w i) := by
    by_cases hi : P i
    · simp [D, trim, hi]
    · rcases mul_eq_zero.mp (good_zero (mt (split i) hi)) with hz | hw
      · simp [D, trim, hi, hz]
      · simp [D, trim, hi, hw]
  have hr : D.goodR = B.goodR := funext fun i => congrArg Complex.re (he i).1
  have hi : D.goodI = B.goodI := funext fun i => congrArg Complex.im (he i).1
  have br : D.badR = B.badR := funext fun i => congrArg Complex.re (he i).2
  have bi : D.badI = B.badI := funext fun i => congrArg Complex.im (he i).2
  apply square_rank D
  · have dm : D.Match V k := ⟨by rw [hr, bm.1], by rw [hi, bm.2]⟩
    exact Block.rank_products dm
  · rw [br, bi]
    exact thin

theorem cut_bound {K : Space} {P : Rows} (hd : finrank ℝ K = 3)
    (hs : ∃ s ∈ K, s ≠ 0 ∧ ∀ i, P i → s i = 0) :
    finrank ℝ (K.map (cut P)) ≤ 2 := by
  obtain ⟨s,hs,hn,hz⟩ := hs
  let F := (cut P).comp K.subtype
  have hsk : (⟨s,hs⟩ : K) ∈ ker F := by
    rw [mem_ker]
    change cut P s = 0
    funext i
    by_cases hi : P i
    · simp [cut, hi, hz i hi]
    · simp [cut, hi]
  have hk : finrank ℝ (ker F) ≠ 0 := by
    intro h0
    rw [finrank_eq_zero.mp h0, mem_bot] at hsk
    exact hn (congrArg Subtype.val hsk)
  have he := F.finrank_range_add_finrank_ker
  have hr : LinearMap.range F = K.map (cut P) := by
    rw [show F = (cut P).comp K.subtype from rfl, LinearMap.range_comp, K.range_subtype]
  rw [hr, hd] at he
  omega

private lemma cut_mem {K : Space} {P : Rows} {x : Z} (hx : memC K x) (y : Z)
    (hon : ∀ i, P i → x i = y i) (hoff : ∀ i, ¬ P i → y i = 0) :
    memC (K.map (cut P)) y := by
  refine ⟨⟨_,hx.1,?_⟩, ⟨_,hx.2,?_⟩⟩ <;> funext i <;> by_cases hi : P i
  · simp [cut, hi, hon i hi]
  · simp [cut, hi, hoff i hi]
  · simp [cut, hi, hon i hi]
  · simp [cut, hi, hoff i hi]

theorem local_bound {V : Readout} {B E : Block} {k : Bool}
    (hd : finrank ℝ (ker V) = 3) (bm : B.Match V k) (br : B.Reject V) (thin : Thin B)
    (hs : ∃ s ∈ ker V, s ≠ 0 ∧ ∀ i, E.z i = 0 → s i = 0)
    (split : ∀ i, Hit B i → E.z i = 0) (m : Marginal (ker V) B E) (a : Axis V B E) :
    finrank ℝ ((joint V B E).map (cut (fun i => E.z i = 0))) ≤ 3 := by
  let P : Rows := fun i => E.z i = 0
  obtain ⟨t,x,hx,he,i,hi,hn⟩ := a
  let D := trim B P t
  have hh : D.squares = (ker V).map (cut P) := by
    apply eq_of_le_of_finrank_le
    · obtain ⟨y,hy,hy'⟩ := m
      apply span_le.mpr
      apply Set.pair_subset_iff.mpr
      exact cut_mem hy (fun l => D.z l ^ 2)
        (fun l hl => by simp [D, trim, hl, hy' l hl])
        (fun l hl => by simp [D, trim, hl])
    · rw [show finrank ℝ D.squares = 2 from trim_squares bm thin split t]
      exact cut_bound hd hs
  have hb : D.badR ∈ D.squares ∧ D.badI ∈ D.squares := by
    rw [hh]
    have hv : memC (ker V) (fun l => B.z l * star (B.w l)) :=
      ⟨mem_ker.mpr br.1, mem_ker.mpr br.2⟩
    exact cut_mem hv (fun l => D.z l * star (D.w l))
      (fun l hl => by simp [D, trim, hl])
      (fun l hl => by simp [D, trim, hl])
  have hl : D.linR ∈ D.squares ∧ D.linI ∈ D.squares := by
    rw [hh]
    have hv := cut_mem (P := P) hx (fun l => (D.t l : ℂ) * D.z l)
      (fun l hl => by simp [D, trim, cut, hl, he l hl])
      (fun l hl => by simp [D, trim, hl])
    simpa [memC, Block.linR, Block.linI] using! hv
  have hne : D.linR ≠ 0 ∨ D.linI ≠ 0 := by
    by_contra! hz
    have hip : P i := hi
    apply hn
    rw [he i hi]
    apply Complex.ext
    · simpa [Block.linR, D, trim, cut, hip] using congrFun hz.1 i
    · simpa [Block.linI, D, trim, cut, hip] using congrFun hz.2 i
  have hj : (joint V B E).map (cut P) ≤ D.squares ⊔ D.products := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨y,hy,c,d,hy'⟩ := on_excl hw
    have hym : cut P y ∈ D.squares := hh.symm ▸ (show cut P y ∈ (ker V).map (cut P) from
      ⟨y,hy,rfl⟩)
    refine mem_sup.mpr ⟨_,hym,_,mem_span_pair.mpr ⟨c,d,rfl⟩,?_⟩
    funext l
    by_cases hp : P l
    · have no : ¬ Hit E l := fun hit => hit.1 hp
      simp [cut, hp, hy' l no, D, trim, Block.goodR, Block.goodI, add_assoc]
    · simp [cut, hp, D, trim, Block.goodR, Block.goodI]
  exact (finrank_mono hj).trans (profile_rank D hb.1 hb.2 hl.1 hl.2 hne)

#print axioms trim_squares
#print axioms cut_bound
#print axioms local_bound
end Sharp
