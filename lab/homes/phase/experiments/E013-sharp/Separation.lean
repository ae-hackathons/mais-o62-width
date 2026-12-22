import RestrictionDefs

/-! With no overlap, the matched products occupy disjoint sets.
Each set carries at least three dimensions of the joint space. -/
noncomputable section
namespace Overlap
open Sharp Sides LinearMap Submodule Module
open private partition_two one_of_good two_of_pure from Exclusive
open private sample_bound add_products from JointRank

variable {V : Readout} {B E : Block} {k k' : Bool} {r s : H}

def Apart (B E : Block) : Prop := ∀ i, Hit B i → ¬ Hit E i

lemma Apart.symm (h : Apart B E) : Apart E B := fun i e b => h i b e

lemma has_hit (bm : B.Match V k) : SomeRow (Hit B) := by
  by_contra hh
  have hz : B.goodR = 0 := by
    funext i
    simp [Block.goodR,good_zero (show ¬ Hit B i from fun hi => hh ⟨i,hi⟩)]
  exact one_ne_zero (Block.product_injective bm 1 0 (by simp [hz])).1

lemma Apart.excl (h : Apart B E) (bm : B.Match V k) : SomeRow (Excl B E) := by
  obtain ⟨i,hi⟩ := has_hit bm
  exact ⟨i,hi,h i hi⟩

lemma Supported.nontrivial (ra : Supported r (Hit B)) (bm : B.Match V k) : r ≠ 0 := by
  obtain ⟨i,hi⟩ := has_hit bm
  exact fun hz => (ra i).mpr hi (congrFun hz i)

theorem not_two (bm : B.Match V k) (hr : r ∈ ker V) (ra : Supported r (Hit B))
    (h : Apart B E) (hh : Two (joint V B E) (Excl B E)) : False := by
  obtain ⟨i,j,hij⟩ := hh
  let L : Space := span ℝ {r}
  have hL : L ≤ ker V := span_le.mpr (Set.singleton_subset_iff.mpr hr)
  have hm : L ⊔ B.products ≤ joint V B E :=
    le_trans (sup_le_sup hL le_rfl) le_sup_left
  have hs : finrank ℝ (L ⊔ B.products : Space) ≤ 2 := by
    apply sample_bound ![i,j]
    intro x hx hz
    funext l
    by_cases hl : Hit B l
    · exact hij x (hm hx) (hz 0) (hz 1) l ⟨hl,h l hl⟩
    have hrl : r l = 0 := not_not.mp (mt (ra l).mp hl)
    obtain ⟨y,hy,z,hz',rfl⟩ := mem_sup.mp hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    obtain ⟨b,c,rfl⟩ := mem_span_pair.mp hz'
    simp [hrl,Block.goodR,Block.goodI,good_zero hl]
  have hl : finrank ℝ L = 1 := finrank_span_singleton (ra.nontrivial bm)
  rw [add_products bm hL,hl] at hs
  omega

def Away (V : Readout) (B : Block) (s : H) : Prop :=
  ∀ x ∈ ker V, (∀ j, Hit B j → x j = 0) → ∃ c : ℝ, ∀ j, x j = c * s j

theorem away (hd : finrank ℝ (ker V) = 3) (bm : B.Match V k) (br : B.Reject V)
    (em : E.Match V k') (dc : Tensor (ker V) B.z E.w) (ec : Tensor (ker V) E.z B.w)
    (hm : Marginal (ker V) B E) (hs : s ∈ ker V) (sb : Supported s (Hit E))
    (h : Apart B E) : Away V B s := by
  obtain ⟨r,hr,ra⟩ := support_column br
  have rp (i) (hi : Excl B E i) := (ra i).mpr hi.1
  have sz (i) (hi : Excl B E i) : s i = 0 := not_not.mp (mt (sb i).mp hi.2)
  obtain ⟨l,hl⟩ := has_hit em
  have nl : ¬ Line (ker V) (Excl B E) r := by
    intro lin
    apply not_two bm hr ra h
    by_cases di : ∃ i, Excl B E i ∧ Meet B.z E.w i
    · exact (one_of_good lin (fun _ hx => hx) ⟨r,hr,rp⟩ (good_on_line br lin dc di)).two
    by_cases ei : ∃ i, Excl B E i ∧ Meet E.z B.w i
    · exact (one_of_good lin (fun _ hx => hx) ⟨r,hr,rp⟩ (good_on_line_right br lin ec ei)).two
    push_neg at ei
    exact two_of_pure br hm lin ra (h.excl bm) ei
  intro x hx hz
  exact off_line hd hr hs (h.excl bm) rp sz ⟨l,(sb l).mpr hl⟩ nl x hx (fun j hj => hz j hj.1)

lemma thin_of_away (em : E.Match V k') (er : E.Reject V)
    (sb : Supported s (Hit E)) (h : Apart B E) (ha : Away V B s) : Thin E := by
  have hz (j) (hj : Hit B j) : E.z j * star (E.w j) = 0 := by
    rcases mul_eq_zero.mp (good_zero (h j hj)) with h'|h' <;> simp [h']
  obtain ⟨a,h₁⟩ := ha E.badR er.1 (fun j hj => congrArg Complex.re (hz j hj))
  obtain ⟨b,h₂⟩ := ha E.badI er.2 (fun j hj => congrArg Complex.im (hz j hj))
  have he : span ℝ ({E.badR,E.badI} : Set H) ≤ span ℝ {s} := by
    apply span_le.mpr
    rintro x (rfl|hx)
    · exact mem_span_singleton.mpr ⟨a,(funext h₁).symm⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact mem_span_singleton.mpr ⟨b,(funext h₂).symm⟩
  exact (finrank_mono he).trans_eq (finrank_span_singleton (sb.nontrivial em))

/-- On disjoint supports a nonzero interaction cannot vanish throughout
the first support, or it fixes a direction on the second. -/
lemma crosses (em : E.Match V k') (er : E.Reject V) (sb : Supported s (Hit E))
    (ha : Away V B s) (dc : Tensor (ker V) B.z E.w)
    (ho : SomeRow (Meet B.z E.w)) : ∃ j, Hit B j ∧ Meet B.z E.w j := by
  obtain ⟨i,hi⟩ := ho
  by_contra! hn
  obtain ⟨a,b,ha,hb⟩ := lift_tensor dc ha hn
  have hbn : b ≠ 0 := fun h0 => mul_ne_zero hi.1 (star_ne_zero.mpr hi.2)
    ((hb i).trans (by rw [h0,mul_zero]))
  have hh (j : Ix) : E.z j * E.w j = a/b * (E.z j * star (E.w j)) := by
    by_cases hj : Hit E j
    · have hw : E.w j * b = a * star (E.w j) := by
        apply mul_left_cancel₀ (show (s j : ℂ) ≠ 0 by exact_mod_cast (sb j).mpr hj)
        calc
          _ = E.w j * ((s j : ℂ) * b) := by ring
          _ = ((s j : ℂ) * a) * star (E.w j) := by rw [← ha, ← hb]; ring
          _ = _ := by ring
      rw [div_mul_eq_mul_div, eq_div_iff hbn]
      linear_combination E.z j * hw
    · rw [good_zero hj]
      rcases mul_eq_zero.mp (good_zero hj) with hz|hz <;> simp [hz]
  exact cannot_scale em er (a/b).re (-(a/b).im) (fun j => by
    rw [hh j,Complex.mul_re]; ring)

lemma orient (h : Strong V B E) (hn : Apart B E) :
    (∀ j, ¬ Meet E.z B.w j) ∨ (∀ j, ¬ Meet B.z E.w j) := by
  by_contra! hm
  obtain ⟨r,hr,ra⟩ := support_column h.base.br
  obtain ⟨s,hs,sb⟩ := support_column h.base.er
  have hd := kernel_dim h.base.onto
  have h1 := h.base
  have ha := away hd h1.bm h1.br h1.em h1.cross h1.other h1.left hs sb hn
  obtain ⟨i,hi,di⟩ := crosses h1.em h1.er sb ha h1.cross hm.2
  have h2 := h.flip
  have sb' : Supported s (Hit (rev E)) := fun j => (sb j).trans and_comm
  have hn' : Apart (rev B) (rev E) := fun l b e => hn l ⟨b.2,b.1⟩ ⟨e.2,e.1⟩
  have hb := away hd h2.bm h2.br h2.em h2.cross h2.other h2.left hs sb' hn'
  have hh : SomeRow (Meet (rev B).z (rev E).w) := by
    obtain ⟨j,hj⟩ := hm.1
    exact ⟨j,hj.2,hj.1⟩
  obtain ⟨j,hj,ej⟩ := crosses h2.em h2.er sb' hb h2.cross hh
  have hj' : Hit B j := ⟨hj.2,hj.1⟩
  exact not_two h1.bm hr ra hn (partition_two hd h1.br h1.cross h1.other hr hs ra sb
    (hn.symm.excl h1.em) ⟨i,⟨hi,hn i hi⟩,di⟩ ⟨j,⟨hj',hn j hj'⟩,ej.2,ej.1⟩)

end Overlap
