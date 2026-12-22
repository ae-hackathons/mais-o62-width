import Directions

/-! The rank budget at width eight. Each left block needs two independent
target components and one nontrivial vector in the readout kernel. -/
noncomputable section
namespace Sides
open WidthFive Module Submodule
open LinearMap (ker mem_ker)

private lemma separate (a b c d : ℝ)
    (h : a • cosOut false + b • sinOut false = c • cosOut true + d • sinOut true) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hx := Lower.unique 0 a b (-c) (-d) (by
    intro i
    have hh := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cosOut, sinOut, arg,
      Bool.false_eq_true, ↓reduceIte] at hh
    linear_combination (5/2 : ℝ) * hh)
  simpa only [neg_eq_zero] using hx.2

private lemma in_plane (k : Bool) (a b : ℝ)
    (h : a • cosOut k + b • sinOut k = 0) : a = 0 ∧ b = 0 := by
  cases k
  · have hp := separate a b 0 0 (by simpa using h)
    exact ⟨hp.1, hp.2.1⟩
  · have hp := separate 0 0 a b (by simpa using h.symm)
    exact hp.2.2

namespace Block

/-- Coordinates supported on indices carrying this left frequency. -/
def rows (B : Block) : Space where
  carrier := {x | ∀ j, B.z j = 0 → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    change c * x j = 0
    rw [hx j hj, mul_zero]

def localKer (B : Block) (V : Readout) : Space := ker V ⊓ B.rows

/-- All supported columns that can be cancelled using the other block. -/
def cancelSpace (B E : Block) (V : Readout) : Space :=
  B.rows ⊓ (ker V ⊔ E.rows)

variable {B E : Block} {V : Readout} {k : Bool}

theorem row_disjoint (h : ∀ j, B.z j = 0 ∨ E.z j = 0) : Disjoint B.rows E.rows := by
  apply disjoint_def.mpr
  intro x hx hy
  funext j
  exact (h j).elim (hx j) (hy j)

theorem product_injective (hm : B.Match V k) (a b : ℝ)
    (h : V (a • B.goodR + b • B.goodI) = 0) : a = 0 ∧ b = 0 := by
  rw [map_add, map_smul, map_smul, hm.1, hm.2] at h
  exact in_plane k a b h

theorem rank_products (hm : B.Match V k) : finrank ℝ B.products = 2 := by
  have hr : Set.range ![B.goodR,B.goodI] = ({B.goodR,B.goodI} : Set H) :=
    Matrix.range_cons_cons_empty _ _ ![]
  have hi : LinearIndependent ℝ ![B.goodR,B.goodI] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact product_injective hm a b (by rw [h, map_zero])
  rw [products, ← hr, finrank_span_eq_card hi, Fintype.card_fin]

theorem product_disjoint (hm : B.Match V k) : Disjoint (B.localKer V) B.products := by
  apply disjoint_def.mpr
  intro x hx hy
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hy
  obtain ⟨rfl,rfl⟩ := product_injective hm a b (mem_ker.mp hx.1)
  simp

theorem bad_columns (hr : B.Reject V) : B.badR ∈ B.localKer V ∧ B.badI ∈ B.localKer V := by
  refine ⟨⟨mem_ker.mpr hr.1, ?_⟩, ⟨mem_ker.mpr hr.2, ?_⟩⟩
  · intro j hj
    simp [badR, hj]
  · intro j hj
    simp [badI, hj]

theorem local_pos (hm : B.Match V k) (hr : B.Reject V) :
    1 ≤ finrank ℝ (B.localKer V) := by
  by_contra hn
  have hh : B.localKer V = ⊥ := finrank_eq_zero.mp (by omega)
  obtain ⟨h₁,h₂⟩ := bad_columns hr
  rw [hh, mem_bot] at h₁ h₂
  have hg : B.goodR = 0 := by
    funext j
    have hz : B.z j * star (B.w j) = 0 :=
      Complex.ext (congrFun h₁ j) (congrFun h₂ j)
    rcases mul_eq_zero.mp hz with hu | hv
    · simp [goodR, hu]
    · have hw : B.w j = 0 := star_eq_zero.mp hv
      simp [goodR, hw]
  have ha := (product_injective hm 1 0 (by simp [hg])).1
  exact one_ne_zero ha

theorem local_le_cancel (B E : Block) (V : Readout) :
    B.localKer V ≤ B.cancelSpace E V := by
  intro x hx
  exact ⟨hx.2, mem_sup_left hx.1⟩

/-- Adding the other row space two ways bounds the available dimensions.
Only supported coordinates are charged, including when some left tables
are constant and hence absent from both supports. -/
theorem budget (hd : Disjoint B.rows E.rows) (hk : finrank ℝ (ker V) = 3) :
    finrank ℝ (B.cancelSpace E V) + finrank ℝ (E.localKer V) ≤ 3 := by
  have hs : Disjoint (B.cancelSpace E V) E.rows := hd.mono_left inf_le_left
  have he := finrank_sup_add_finrank_inf_eq (B.cancelSpace E V) E.rows
  rw [disjoint_iff.mp hs] at he
  have hz : finrank ℝ (⊥ : Space) = 0 := finrank_eq_zero.mpr rfl
  have hle : B.cancelSpace E V ⊔ E.rows ≤ ker V ⊔ E.rows :=
    sup_le inf_le_right le_sup_right
  have hx := finrank_mono hle
  have hg := finrank_sup_add_finrank_inf_eq (ker V) E.rows
  unfold localKer
  omega

theorem local_directions (B : Block) : B.linR ∈ B.rows ∧ B.linI ∈ B.rows := by
  constructor <;> intro j hj <;> simp [linR, linI, hj]

theorem sq_rows (B : Block) : B.sqR ∈ B.rows ∧ B.sqI ∈ B.rows := by
  constructor <;> intro j hj <;> simp [sqR, sqI, hj]

/-- Coupled columns are in the respective cancellation spaces. -/
private lemma linked {x y : H} {c : ℝ} (hx : x ∈ B.rows) (hy : y ∈ E.rows)
    (hc : c ≠ 0) (h : V (x + c • y) = 0) :
    x ∈ B.cancelSpace E V ∧ y ∈ E.cancelSpace B V := by
  have hk : x + c • y ∈ ker V := mem_ker.mpr h
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · exact mem_sup.mpr ⟨_, hk, _, E.rows.neg_mem (E.rows.smul_mem c hy), add_neg_cancel_right _ _⟩
  · apply ((ker V ⊔ B.rows : Space).smul_mem_iff hc).mp
    exact mem_sup.mpr ⟨_, hk, _, B.rows.neg_mem hx, by abel⟩

theorem transfers {c : ℝ} (hc : c ≠ 0)
    (h₁ : V (B.sqR + (4 : ℝ) • E.linR) = 0)
    (h₂ : V (B.sqI + c • E.linI) = 0) :
    B.squares ≤ B.cancelSpace E V ∧ E.linR ∈ E.cancelSpace B V ∧ E.linI ∈ E.cancelSpace B V := by
  obtain ⟨hr,hl⟩ := linked (sq_rows B).1 (local_directions E).1 (by norm_num : (4:ℝ) ≠ 0) h₁
  obtain ⟨hi,ht⟩ := linked (sq_rows B).2 (local_directions E).2 hc h₂
  refine ⟨span_le.mpr ?_, hl, ht⟩
  rintro x (rfl | h)
  · exact hr
  · exact (show x = B.sqI from h).symm ▸ hi


private theorem bad_span (hr : B.Reject V) :
    span ℝ ({B.badR, B.badI} : Set H) ≤ B.localKer V := by
  obtain ⟨hr₁,hr₂⟩ := bad_columns hr
  intro x hx
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
  exact (B.localKer V).add_mem ((B.localKer V).smul_mem a hr₁)
    ((B.localKer V).smul_mem b hr₂)

/-- At least two independent columns can be cancelled in each block.
If the internal kernel already has rank two this is immediate. If it is
a line, the square columns are independent by the product minor. -/
private theorem two_cancel (hm : B.Match V k) (hr : B.Reject V)
    (h : B.squares ≤ B.cancelSpace E V) : 2 ≤ finrank ℝ (B.cancelSpace E V) := by
  by_cases hh : 2 ≤ finrank ℝ (B.localKer V)
  · exact hh.trans (finrank_mono (local_le_cancel B E V))
  have hrk := square_rank B (rank_products hm) ((finrank_mono (bad_span hr)).trans (by omega))
  exact hrk.ge.trans (finrank_mono h)

private theorem square_plane (hm : B.Match V k) (hr : B.Reject V)
    (h : B.squares ≤ B.cancelSpace E V)
    (hc : finrank ℝ (B.cancelSpace E V) ≤ 2)
    (hk : finrank ℝ (B.localKer V) = 1) :
    finrank ℝ B.squares = 2 ∧ B.squares = B.cancelSpace E V := by
  have hs := square_rank B (rank_products hm) ((finrank_mono (bad_span hr)).trans hk.le)
  exact ⟨hs, eq_of_le_of_finrank_le h (hc.trans hs.ge)⟩

/-- The two squares cannot both vanish under a readout with only
a one-dimensional kernel inside this block. -/
private theorem survives (hs : finrank ℝ B.squares = 2)
    (hk : finrank ℝ (B.localKer V) = 1) :
    V B.sqR ≠ 0 ∨ V B.sqI ≠ 0 := by
  by_contra! h
  have hle : B.squares ≤ B.localKer V := by
    have hr : B.sqR ∈ B.localKer V := ⟨mem_ker.mpr h.1, (sq_rows B).1⟩
    have hi : B.sqI ∈ B.localKer V := ⟨mem_ker.mpr h.2, (sq_rows B).2⟩
    intro x hx
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hx
    exact add_mem (Submodule.smul_mem _ a hr) (Submodule.smul_mem _ b hi)
  have := finrank_mono hle
  omega

/-- Since at least one offset column is nonzero, the cubic obstruction
bounds the joint rank by three. Two product columns and a kernel
direction already use those three dimensions. Thus every square maps
into the same output plane as the products. -/
private theorem in_output (hm : B.Match V k) (hr : B.Reject V)
    (hk : finrank ℝ (B.localKer V) = 1) (hs : B.squares = B.cancelSpace E V)
    (hl : B.linR ∈ B.cancelSpace E V) (hi : B.linI ∈ B.cancelSpace E V)
    (hn : B.linR ≠ 0 ∨ B.linI ≠ 0) :
    ∀ x ∈ B.squares, ∃ a b : ℝ, V x = a • cosOut k + b • sinOut k := by
  have hle : B.localKer V ≤ B.squares := hs.symm ▸ local_le_cancel B E V
  rw [← hs] at hl hi
  have hdim := profile_rank B (hle (bad_columns hr).1) (hle (bad_columns hr).2) hl hi hn
  have hsum := finrank_sup_add_finrank_inf_eq (B.localKer V) B.products
  rw [disjoint_iff.mp (product_disjoint hm), hk, rank_products hm] at hsum
  have hz : finrank ℝ (⊥ : Space) = 0 := finrank_eq_zero.mpr rfl
  have he : B.localKer V ⊔ B.products = B.squares ⊔ B.products :=
    eq_of_le_of_finrank_le (sup_le_sup hle le_rfl) (by omega)
  intro x hx
  have hx' : x ∈ B.localKer V ⊔ B.products := he.symm ▸ mem_sup_left hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx'
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hv
  exact ⟨a,b,by rw [map_add, mem_ker.mp hu.1, zero_add, map_add, map_smul,
    map_smul, hm.1, hm.2]⟩

end Block
open Block

/-- No disjoint left frequency blocks can have all of the Fourier
coefficients required of an exact eight-unit solution. -/
theorem no_blocks {V : Readout} {B E : Block} (h : Equations V B E) : False := by
  have hk : finrank ℝ (ker V) = 3 := by
    have hx := V.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h.onto] at hx
    have hy : finrank ℝ (⊤ : OutSpace) = 5 := by simp [Y]
    have hh : finrank ℝ H = 8 := by simp [H]
    rw [hy, hh] at hx
    omega
  have hd := row_disjoint h.split
  have hB := budget hd hk
  have hE := budget hd.symm hk
  obtain ⟨bs,el,ei⟩ := transfers (by norm_num : (4:ℝ) ≠ 0) h.bcos h.bsin
  obtain ⟨es,bl,bi⟩ := transfers (by norm_num : (-4:ℝ) ≠ 0) h.ecos
    (by simpa only [neg_smul, sub_eq_add_neg] using h.esin)
  have bp := local_pos h.bmatch h.breject
  have ep := local_pos h.ematch h.ereject
  have bt := two_cancel h.bmatch h.breject bs
  have et := two_cancel h.ematch h.ereject es
  have bk : finrank ℝ (B.localKer V) = 1 := by omega
  have ek : finrank ℝ (E.localKer V) = 1 := by omega
  obtain ⟨bd,be⟩ := square_plane h.bmatch h.breject bs (by omega) bk
  obtain ⟨ed,ee⟩ := square_plane h.ematch h.ereject es (by omega) ek
  have bn : B.linR ≠ 0 ∨ B.linI ≠ 0 := by
    by_contra! hn
    exact (survives ed ek).elim
      (fun e => e (by simpa [hn.1] using h.ecos))
      (fun e => e (by simpa [hn.2] using h.esin))
  have en : E.linR ≠ 0 ∨ E.linI ≠ 0 := by
    by_contra! hn
    exact (survives bd bk).elim
      (fun e => e (by simpa [hn.1] using h.bcos))
      (fun e => e (by simpa [hn.2] using h.bsin))
  have bo := in_output h.bmatch h.breject bk be bl bi bn
  have eo := in_output h.ematch h.ereject ek ee el ei en
  rw [← ee] at el ei
  have kill (x y : H) (hx : x ∈ B.squares) (hy : y ∈ E.squares)
      (hxy : V (x + (4:ℝ) • y) = 0) : V x = 0 := by
    obtain ⟨a,b,hab⟩ := bo x hx
    obtain ⟨c,d,hcd⟩ := eo (-((4:ℝ) • y)) (E.squares.neg_mem (E.squares.smul_mem _ hy))
    have he : V x = V (-((4:ℝ) • y)) := by
      rw [map_neg, ← add_eq_zero_iff_eq_neg, ← map_add]
      exact hxy
    obtain ⟨rfl,rfl,_⟩ := separate a b c d (hab.symm.trans (he.trans hcd))
    simpa using hab
  exact (survives bd bk).elim
    (fun hn => hn (kill _ _ (subset_span (by simp)) el h.bcos))
    (fun hn => hn (kill _ _ (subset_span (by simp)) ei h.bsin))

#print axioms no_blocks
end Sides
