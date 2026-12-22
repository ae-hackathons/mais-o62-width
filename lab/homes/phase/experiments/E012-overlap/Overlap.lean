import FullFourier
import Remainder
import Exclusive
import CountWitness

/-! A width-eight fit with any common mixed neuron has at least three.
The separate case of no common neuron is not asserted by this theorem. -/
namespace Overlap
open Sides

private lemma by_parts {B E : Block} {i j : Ix}
    (hc : ∀ l, Both B E l → l = i ∨ l = j) {x : H} (xi : x i = 0) (xj : x j = 0)
    (A : ∀ l, Excl B E l → x l = 0) (M : ∀ l, Excl E B l → x l = 0)
    (F : ∀ l, Neither B E l → x l = 0) : x = 0 := by
  funext l
  by_cases b : Hit B l
  · by_cases e : Hit E l
    · rcases hc l ⟨b,e⟩ with rfl|rfl
      · exact xi
      · exact xj
    · exact A l ⟨b,e⟩
  · by_cases e : Hit E l
    · exact M l ⟨e,b⟩
    · exact F l ⟨b,e⟩

/-- In the presence of overlap, no pair of rows covers it. -/
theorem escapes {V B E} (h : Coeff V B E) (ho : SomeRow (Both B E)) (i j : Ix)
    (hc : ∀ l, Both B E l → l = i ∨ l = j) : False := by
  have hi := exclusive_exists h.bm h.br i j hc
  have hj := exclusive_exists h.em h.er i j (fun l he => hc l ⟨he.2,he.1⟩)
  obtain ⟨r,hr,ra⟩ := support_column h.br
  obtain ⟨s,hs,sb⟩ := support_column h.er
  have hd := kernel_dim h.onto
  obtain ⟨⟨a,b,hab⟩,ha⟩ :=
    exclusive_sample hd h.br h.em h.er h.cross h.other h.left hr hs ra sb ho hi hj
  have ho' : SomeRow (Both E B) := by
    obtain ⟨l,hl⟩ := ho
    exact ⟨l,hl.2,hl.1⟩
  have hr' := exclusive_sample hd h.er h.bm h.br h.other h.cross h.right hs hr sb ra ho' hj hi
  rw [joint_swap V E B] at hr'
  obtain ⟨⟨c,d,hcd⟩,hb⟩ := hr'
  have bound := sample_six (joint_rank h) i j
  rcases remainder h hr hs ra sb ho hi hj with hz|⟨⟨f,hf⟩,cover⟩
  · exact bound a b c d fun x hx xi xj xa xb xc xd =>
      by_parts hc xi xj (hab x hx xa xb) (hcd x hx xc xd) (hz x hx)
  rcases (show ((_ ∨ _) ∨ (_ ∨ _)) from or_assoc.mpr cover) with h₁|h₂
  · obtain ⟨u,hu⟩ := ha h₁
    exact bound u c d f fun x hx xi xj xu xc xd xf =>
      by_parts hc xi xj (hu x hx xu) (hcd x hx xc xd) (hf x hx xf)
  · obtain ⟨u,hu⟩ := hb h₂
    exact bound a b u f fun x hx xi xj xa xb xu xf =>
      by_parts hc xi xj (hab x hx xa xb) (hu x hx xu) (hf x hx xf)

/-- Zero common indices remain a separate question. This implication
handles all real tables with at least one active common index. -/
theorem positive_three (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ)
    (h : ∀ a b c : Fin 5, ∑ j, W j c * (u a j + v b j)^2 = if a+b = c then 1 else 0)
    (hne : ∃ i, Common u v W i) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Common u v W i ∧ Common u v W j ∧ Common u v W k := by
  obtain ⟨V,B,E,he,hm⟩ := coefficients_full u v W h
  obtain ⟨i,hi⟩ := hne
  have ho : SomeRow (Both B E) := ⟨i,(hm i).mp hi⟩
  have more (j : Ix) : ∃ l, l ≠ i ∧ l ≠ j ∧ Common u v W l := by
    by_contra! hn
    apply escapes he ho i j
    intro l hl
    by_cases h₁ : l = i
    · exact Or.inl h₁
    · exact Or.inr (not_not.mp fun h₂ => hn l h₁ h₂ ((hm l).mpr hl))
  obtain ⟨j,hji,_,hj⟩ := more i
  obtain ⟨k,hki,hkj,hk⟩ := more j
  exact ⟨i,j,k,Ne.symm hji,Ne.symm hki,Ne.symm hkj,hi,hj,hk⟩

#print axioms escapes
#print axioms positive_three
end Overlap
