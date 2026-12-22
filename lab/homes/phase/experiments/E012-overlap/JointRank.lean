import Sampling

/-! Dimension and row bounds for the kernel and product columns. -/
namespace Overlap
open Sides Module LinearMap Submodule

theorem kernel_dim {V : Readout} (ho : Function.Surjective V) : finrank ℝ (ker V) = 3 := by
  have h := V.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho] at h
  have hy : finrank ℝ (⊤ : OutSpace) = 5 := by simp [Y]
  have hh : finrank ℝ H = 8 := by simp [H]
  rw [hy, hh] at h
  omega

private lemma add_products {V : Readout} {B : Block} {k : Bool} {K : Space}
    (hm : B.Match V k) (hk : K ≤ ker V) :
    finrank ℝ (K ⊔ B.products : Space) = finrank ℝ K + 2 := by
  have hd : Disjoint K B.products := by
    apply disjoint_def.mpr
    intro x hx hy
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hy
    obtain ⟨rfl,rfl⟩ := Block.product_injective hm a b (mem_ker.mp (hk hx))
    simp
  have hs := finrank_sup_add_finrank_inf_eq K B.products
  rw [disjoint_iff.mp hd, Block.rank_products hm] at hs
  simpa using hs

theorem joint_rank {V B E} (h : Coeff V B E) : finrank ℝ (joint V B E) = 7 := by
  have hd : Disjoint (ker V ⊔ B.products) E.products := by
    apply disjoint_def.mpr
    intro x hx hy
    obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp hx
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hv
    obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hy
    have he' := congrArg V he
    rw [map_add, mem_ker.mp hu, zero_add, map_add, map_smul, map_smul,
      h.bm.1, h.bm.2, map_add, map_smul, map_smul, h.em.1, h.em.2] at he'
    have hz := Lower.unique 0 a b (-c) (-d) (by
      intro i
      have hi := congrFun he' i
      simp [cosOut, sinOut, arg] at hi
      linear_combination (5/2 : ℝ) * hi)
    have hc : c = 0 := neg_eq_zero.mp hz.2.2.2.1
    have hd' : d = 0 := neg_eq_zero.mp hz.2.2.2.2
    simp [hc, hd']
  have hs := finrank_sup_add_finrank_inf_eq (ker V ⊔ B.products) E.products
  rw [disjoint_iff.mp hd, add_products h.bm le_rfl, kernel_dim h.onto, Block.rank_products h.em] at hs
  simpa [joint] using hs

private lemma sample_bound {W : Space} {n : ℕ} (s : Fin n → Ix)
    (h : ∀ x ∈ W, (∀ k, x (s k) = 0) → x = 0) : finrank ℝ W ≤ n := by
  let F : W →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x k => x.val (s k)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h x.val x.property (fun k => congrFun hx k))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

theorem sample_six {W : Space} (hd : finrank ℝ W = 7) (a b c d e f : Ix)
    (h : ∀ x ∈ W, x a = 0 → x b = 0 → x c = 0 → x d = 0 → x e = 0 → x f = 0 → x = 0) :
    False := by
  have hs := sample_bound (W := W) ![a,b,c,d,e,f] fun x hx hz =>
    h x hx (hz 0) (hz 1) (hz 2) (hz 3) (hz 4) (hz 5)
  omega

/-- If the block has at most two occupied rows, its two product columns
already fill them, leaving no room for any rejected column. -/
theorem exclusive_exists {V : Readout} {B E : Block} {k : Bool}
    (hm : B.Match V k) (hr : B.Reject V) (i j : Ix)
    (h : ∀ l, Both B E l → l = i ∨ l = j) : SomeRow (Excl B E) := by
  by_contra hn
  let K : Space := span ℝ {B.badR,B.badI}
  have hk : K ≤ ker V := by
    intro x hx
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
    rw [mem_ker, map_add, map_smul, map_smul, hr.1, hr.2]
    simp
  have hs : finrank ℝ (K ⊔ B.products : Space) ≤ 2 := by
    apply sample_bound ![i,j]
    intro x hx hz
    funext l
    by_cases hl : Hit B l
    · have he : Hit E l := by_contra fun ne => hn ⟨l,hl,ne⟩
      rcases h l ⟨hl,he⟩ with rfl | rfl
      · exact hz 0
      · exact hz 1
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hu
    obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hv
    rcases mul_eq_zero.mp (good_zero hl) with he | he <;>
      simp [Block.goodR, Block.goodI, Block.badR, Block.badI, he]
  rw [add_products hm hk] at hs
  have hk0 : K = ⊥ := finrank_eq_zero.mp (by omega)
  have hr0 : B.badR ∈ K := subset_span (by simp)
  have hi0 : B.badI ∈ K := subset_span (by simp)
  rw [hk0, mem_bot] at hr0 hi0
  have hg : B.goodR = 0 := by
    funext l
    have hz : B.z l * star (B.w l) = 0 := Complex.ext (congrFun hr0 l) (congrFun hi0 l)
    rcases mul_eq_zero.mp hz with hu | hv
    · simp [Block.goodR, hu]
    · simp [Block.goodR, star_eq_zero.mp hv]
  exact one_ne_zero (Block.product_injective hm 1 0 (by simp [hg])).1

#print axioms kernel_dim
#print axioms joint_rank
#print axioms sample_six
#print axioms exclusive_exists
end Overlap
