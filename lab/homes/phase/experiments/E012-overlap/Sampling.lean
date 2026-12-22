import OverlapDefs

/-! Small-dimensional row restrictions. A sample is sufficient when a
column of the given space vanishing there vanishes on the entire block. -/
noncomputable section
namespace Overlap
open Sides Module LinearMap Submodule
abbrev Ix := Fin 8
abbrev Rows := Ix → Prop

def Line (K : Space) (P : Rows) (r : H) : Prop :=
  ∀ x ∈ K, ∃ a : ℝ, ∀ i, P i → x i = a * r i

def One (K : Space) (P : Rows) : Prop :=
  ∃ i, ∀ x ∈ K, x i = 0 → ∀ j, P j → x j = 0

def Two (K : Space) (P : Rows) : Prop :=
  ∃ i j, ∀ x ∈ K, x i = 0 → x j = 0 → ∀ l, P l → x l = 0

def SomeRow (P : Rows) := ∃ i, P i
def Supported (r : H) (P : Rows) := ∀ i, r i ≠ 0 ↔ P i

lemma Line.one {W P r} (h : Line W P r) (hr : ∀ i, P i → r i ≠ 0) : One W P := by
  by_cases hp : SomeRow P
  · obtain ⟨i,hi⟩ := hp
    refine ⟨i, fun x hx hxi j hj => ?_⟩
    obtain ⟨a,ha⟩ := h x hx
    have hz := (mul_eq_zero.mp ((ha i hi).symm.trans hxi)).resolve_right (hr i hi)
    rw [ha j hj, hz, zero_mul]
  · exact ⟨0, fun _ _ _ j hj => (hp ⟨j,hj⟩).elim⟩

lemma One.two {W P} (h : One W P) : Two W P := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,i,fun x hx hi _ => h x hx hi⟩

lemma two_of_repr {W : Space} {P : Rows} {r f : H} {i : Ix} (hi : P i) (hri : r i ≠ 0)
    (h : ∀ x ∈ W, ∃ a b : ℝ, ∀ l, P l → x l = a * r l + b * f l) : Two W P := by
  by_cases hh : ∃ j, P j ∧ f j * r i - f i * r j ≠ 0
  · obtain ⟨j,hj,hj'⟩ := hh
    refine ⟨i,j,fun x hx xi xj l hl => ?_⟩
    obtain ⟨a,b,he⟩ := h x hx
    rw [he i hi] at xi
    rw [he j hj] at xj
    have hb : b = 0 := (mul_eq_zero.mp (show b * (f j * r i - f i * r j) = 0 by
      linear_combination r i * xj - r j * xi)).resolve_right hj'
    have ha : a = 0 := (mul_eq_zero.mp (show a * r i = 0 by simpa [hb] using xi)).resolve_right hri
    simp [he l hl,ha,hb]
  · push Not at hh
    refine ⟨i,i,fun x hx xi _ l hl => ?_⟩
    obtain ⟨a,b,he⟩ := h x hx
    rw [he i hi] at xi
    apply (mul_eq_zero.mp (show x l * r i = 0 from ?_)).resolve_right hri
    rw [he l hl]
    linear_combination r l * xi + b * hh l hl

lemma frame {K : Space} (hd : finrank ℝ K = 3) {r s t : H}
    (hr : r ∈ K) (hs : s ∈ K) (ht : t ∈ K) {i j k : Ix}
    (ri : r i ≠ 0) (si : s i = 0) (ti : t i = 0)
    (sj : s j ≠ 0) (tj : t j = 0) (tk : t k ≠ 0) :
    ∀ x ∈ K, ∃ a b c : ℝ, ∀ l, x l = a * r l + b * s l + c * t l := by
  let F : (ℝ × ℝ × ℝ) →ₗ[ℝ] K :=
    { toFun := fun v => v.1 • (⟨r,hr⟩ : K) + v.2.1 • (⟨s,hs⟩ : K) + v.2.2 • (⟨t,ht⟩ : K)
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a,b,c⟩ h
    have e (l : Ix) : a * r l + b * s l + c * t l = 0 :=
      congrFun (congrArg Subtype.val h) l
    have ha := (mul_eq_zero.mp (show a * r i = 0 by simpa [si,ti] using e i)).resolve_right ri
    have hb := (mul_eq_zero.mp (show b * s j = 0 by simpa [ha,tj] using e j)).resolve_right sj
    have hc := (mul_eq_zero.mp (show c * t k = 0 by simpa [ha,hb] using e k)).resolve_right tk
    simp [ha,hb,hc]
  have hsurr : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd,finrank_prod])).mp hinj
  intro x hx
  obtain ⟨⟨a,b,c⟩,h⟩ := hsurr ⟨x,hx⟩
  exact ⟨a,b,c,fun l => congrFun (congrArg Subtype.val h.symm) l⟩

/-- A restriction with two independent evaluations leaves just a line of
global columns vanishing there. -/
lemma off_line {K : Space} {P : Rows} {r s : H}
    (hd : finrank ℝ K = 3) (hr : r ∈ K) (hs : s ∈ K)
    (hp : SomeRow P) (hrp : ∀ i, P i → r i ≠ 0) (hsp : ∀ i, P i → s i = 0)
    (hsn : ∃ k, s k ≠ 0) (hl : ¬ Line K P r) :
    ∀ x ∈ K, (∀ j, P j → x j = 0) → ∃ c : ℝ, ∀ j, x j = c * s j := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨k,hk⟩ := hsn
  have hh : ∃ t ∈ K, t i = 0 ∧ ∃ j, P j ∧ t j ≠ 0 := by
    by_contra! hn
    apply hl
    intro z hz
    let a := z i / r i
    have hm : z - a • r ∈ K := K.sub_mem hz (K.smul_mem _ hr)
    have hi' : (z - a • r) i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hrp i hi)).symm
    exact ⟨a,fun j hj => sub_eq_zero.mp (hn _ hm hi' j hj)⟩
  obtain ⟨t,ht,ti,j,hj,tj⟩ := hh
  intro x hx hz
  obtain ⟨a,b,c,h⟩ := frame hd hr ht hs (hrp i hi) ti (hsp i hi) tj (hsp j hj) hk x hx
  have ha := (mul_eq_zero.mp (show a * r i = 0 by
    simpa [ti,hsp i hi] using (h i).symm.trans (hz i hi))).resolve_right (hrp i hi)
  have hb := (mul_eq_zero.mp (show b * t j = 0 by
    simpa [ha,hsp j hj] using (h j).symm.trans (hz j hj))).resolve_right tj
  exact ⟨c,fun l => by simp [h l,ha,hb]⟩

def joint (V : Readout) (B E : Block) : Space :=
  (ker V ⊔ B.products) ⊔ E.products

def Excl (B E : Block) : Rows := fun j => Hit B j ∧ ¬ Hit E j
def Both (B E : Block) : Rows := fun j => Hit B j ∧ Hit E j
def Neither (B E : Block) : Rows := fun j => ¬ Hit B j ∧ ¬ Hit E j

lemma good_zero {B : Block} {j} (h : ¬ Hit B j) : B.z j * B.w j = 0 := by
  unfold Hit at h
  by_cases hz : B.z j = 0
  · simp [hz]
  · simp [not_not.mp (mt (fun h => And.intro hz h) h)]

lemma on_excl {V B E} {x : H} (hx : x ∈ joint V B E) :
    ∃ y ∈ ker V, ∃ a b : ℝ, ∀ i, ¬ Hit E i →
      x i = y i + a * (B.z i * B.w i).re + b * (B.z i * B.w i).im := by
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_sup.mp hx
  obtain ⟨y,hy,u,hu,rfl⟩ := mem_sup.mp hw
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hu
  obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hv
  refine ⟨y,hy,a,b,fun i hi => ?_⟩
  simp [Block.goodR,Block.goodI,good_zero hi,← add_assoc]

lemma joint_swap (V B E) : joint V B E = joint V E B := by
  simp [joint, sup_comm, sup_left_comm]

end Overlap
