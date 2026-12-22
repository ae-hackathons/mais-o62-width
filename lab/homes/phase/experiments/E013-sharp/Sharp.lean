import StrongFourier
import Axes

/-! An optimal real adder at five has at least three active neurons with
both input tables mixed. The concrete eight-unit network attains three. -/
namespace Sharp
open Sides Overlap LinearMap Module

private lemma cover {P Q : Rows} {W : Space} (d : finrank ℝ W = 7)
    (h : ∀ i, P i ∨ Q i)
    (p : finrank ℝ (W.map (cut P)) ≤ 3)
    (q : finrank ℝ (W.map (cut Q)) ≤ 3) : False := by
  let F : W →ₗ[ℝ] (W.map (cut P) × W.map (cut Q)) :=
    { toFun := fun x => (⟨cut P x, x, x.property, rfl⟩, ⟨cut Q x, x, x.property, rfl⟩)
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro a x; ext <;> simp }
  have hinj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    funext i
    rcases h i with hp|hq
    · have he' : cut P x = cut P y := congrArg (fun u => u.1.val) he
      simpa [cut,hp] using congrFun he' i
    · have he' : cut Q x = cut Q y := congrArg (fun u => u.2.val) he
      simpa [cut,hq] using congrFun he' i
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_prod,d] at hh
  omega

private lemma rev_products (B : Block) : (rev B).products = B.products := by
  have hr : (rev B).goodR = B.goodR := funext fun i =>
    congrArg Complex.re (mul_comm (B.w i) (B.z i))
  have hi : (rev B).goodI = B.goodI := funext fun i =>
    congrArg Complex.im (mul_comm (B.w i) (B.z i))
  rw [Block.products,hr,hi,← Block.products]

private lemma same (V B E) : joint V (rev E) (rev B) = joint V B E := by
  rw [joint_swap V (rev E) (rev B)]
  simp only [joint, rev_products]

theorem must_overlap {V B E} (h : Strong V B E) : SomeRow (Both B E) := by
  by_contra hn
  have dis : Apart B E := fun i hb he => hn ⟨i,hb,he⟩
  have dr : Apart (rev B) (rev E) := fun i hb he => dis i ⟨hb.2,hb.1⟩ ⟨he.2,he.1⟩
  have c := h.base
  have f := h.flip
  have hd := kernel_dim c.onto
  have rank := joint_rank c
  rcases orient h dis with h₁|h₂
  · have p := one_side hd c.bm c.br c.em c.er c.cross c.other c.left c.right h.bt dis h₁
    have q := one_side hd f.em f.er f.bm f.br f.other f.cross f.right f.left h.ert dr.symm
      (fun i hi => h₁ i ⟨hi.2,hi.1⟩)
    rw [same] at q
    exact cover rank (fun i => or_iff_not_imp_left.mpr fun ne =>
      not_not.mp fun nw => h₁ i ⟨ne,nw⟩) p q
  · have p := one_side hd c.em c.er c.bm c.br c.other c.cross c.right c.left h.et dis.symm h₂
    have q := one_side hd f.bm f.br f.em f.er f.cross f.other f.left f.right h.brt dr
      (fun i hi => h₂ i ⟨hi.2,hi.1⟩)
    rw [same] at q
    rw [joint_swap V B E] at rank
    exact cover rank (fun i => or_iff_not_imp_left.mpr fun ne =>
      not_not.mp fun nw => h₂ i ⟨ne,nw⟩) p q

theorem shared (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ)
    (h : ∀ a b c : Fin 5, ∑ j, W j c * (u a j + v b j)^2 = if a+b = c then 1 else 0) :
    ∃ i, Common u v W i := by
  obtain ⟨V,B,E,hs,he⟩ := strong_full u v W h
  obtain ⟨i,hi⟩ := must_overlap hs
  exact ⟨i,(he i).mpr hi⟩

noncomputable def mixedSet (u v : Fin 5 → H) (W : Ix → Y) : Finset Ix := by
  classical
  exact Finset.univ.filter (Common u v W)

theorem count_lower (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ)
    (h : ∀ a b c : Fin 5, ∑ j, W j c * (u a j + v b j)^2 = if a+b = c then 1 else 0) :
    3 ≤ (mixedSet u v W).card := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := positive_three u v W h (shared u v W h)
  have sub : ({i,j,k} : Finset Ix) ⊆ mixedSet u v W := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp [mixedSet,hi,hj,hk]
  have hc : ({i,j,k} : Finset Ix).card = 3 := by simp [hij,hik,hjk]
  exact hc ▸ Finset.card_le_card sub

theorem count_witness :
    Fits WidthFive.left WidthFive.right WidthFive.weight ∧
    (mixedSet WidthFive.left WidthFive.right WidthFive.weight).card = 3 := by
  refine ⟨witness_three.1,?_⟩
  have hs : mixedSet WidthFive.left WidthFive.right WidthFive.weight =
      ({5,6,7} : Finset Ix) := by
    ext i
    simp [mixedSet,witness_three.2]
  rw [hs]
  decide

theorem sharp_count :
    (∀ (u v : Fin 5 → H) (W : Ix → Y), Fits u v W → 3 ≤ (mixedSet u v W).card) ∧
    (∃ (u v : Fin 5 → H) (W : Ix → Y), Fits u v W ∧ (mixedSet u v W).card = 3) :=
  ⟨count_lower,WidthFive.left,WidthFive.right,WidthFive.weight,count_witness⟩

#print axioms must_overlap
#print axioms shared
#print axioms count_lower
#print axioms count_witness
#print axioms sharp_count
end Sharp
