import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Rigidity for multiplication on two complex planes over the reals.
A common kernel of three left forms contains a nonzero vector. That vector
cannot act invertibly, since only three output vectors remain available.
The two singular planes then force all six left forms to split into triples.
-/

noncomputable section

namespace Lower

open Module Finset

private abbrev A := ℂ × ℂ
private abbrev J := Fin 6

private structure Plane where
  embed : ℂ →ₗ[ℝ] A
  read : A →ₗ[ℝ] ℂ
  other : A →ₗ[ℝ] ℂ
  read_embed : ∀ z, read (embed z) = z
  other_embed : ∀ z, other (embed z) = 0
  reach : ∀ z : ℂ, z ≠ 0 → ∀ w : ℂ, ∃ y : A, embed z * y = embed w

private def leftPlane : Plane where
  embed := LinearMap.inl ℝ ℂ ℂ
  read := LinearMap.fst ℝ ℂ ℂ
  other := LinearMap.snd ℝ ℂ ℂ
  read_embed _ := rfl
  other_embed _ := rfl
  reach z hz w := ⟨(w / z, 0), Prod.ext (mul_div_cancel₀ _ hz) (zero_mul _)⟩

private def rightPlane : Plane where
  embed := LinearMap.inr ℝ ℂ ℂ
  read := LinearMap.snd ℝ ℂ ℂ
  other := LinearMap.fst ℝ ℂ ℂ
  read_embed _ := rfl
  other_embed _ := rfl
  reach z hz w := ⟨(0, w / z), Prod.ext (zero_mul _) (mul_div_cancel₀ _ hz)⟩

private def active (f : J → A →ₗ[ℝ] ℝ) (x : A) : Finset J := by
  classical
  exact univ.filter fun j => f j x ≠ 0

private def block (f : J → A →ₗ[ℝ] ℝ) (P : Plane) : Finset J := by
  classical
  exact univ.filter fun j => (f j).comp P.embed ≠ 0

variable {q : J → A} {f : J → A →ₗ[ℝ] ℝ} {g : J → A → ℝ}

private lemma active_iff {x : A} {j : J} : j ∈ active f x ↔ f j x ≠ 0 := by
  simp [active]

private lemma block_iff {P : Plane} {j : J} :
    j ∈ block f P ↔ (f j).comp P.embed ≠ 0 := by
  simp [block]

private lemma active_block (P : Plane) (z : ℂ) : active f (P.embed z) ⊆ block f P := by
  intro j hj
  rw [block_iff]
  intro he
  exact active_iff.mp hj (DFunLike.congr_fun he z)

variable (h : ∀ x y : A, ∑ j, (f j x * g j y) • q j = x * y)

include h

private lemma reduced_sum (x y : A) {s : Finset J} (hs : active f x ⊆ s) :
    ∑ j ∈ s, (f j x * g j y) • q j = x * y := by
  rw [← h]
  apply sum_subset (subset_univ s)
  intro j _ hj
  have hz : f j x = 0 := by
    by_contra hn
    exact hj (hs (active_iff.mpr hn))
  rw [hz, zero_mul, zero_smul]

/-- Output dimension cannot exceed the number of surviving summands. -/
private lemma count_active {B : Type} [AddCommGroup B] [Module ℝ B]
    (x : A) (D : A →ₗ[ℝ] B) (surj : ∀ b, ∃ y, D (x * y) = b) :
    finrank ℝ B ≤ (active f x).card := by
  classical
  let s := (active f x).image (fun j => D (q j))
  have hs : Submodule.span ℝ (s : Set B) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro b
    obtain ⟨y, rfl⟩ := surj b
    rw [← reduced_sum h x y (Subset.refl (active f x)), map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hj))
  have hc : finrank ℝ (Submodule.span ℝ (s : Set B)) ≤ s.card :=
    finrank_span_finset_le_card s
  rw [hs, finrank_top] at hc
  exact hc.trans card_image_le

private lemma plane_count (P : Plane) {z : ℂ} (hz : z ≠ 0) :
    2 ≤ (active f (P.embed z)).card := by
  rw [← Complex.finrank_real_complex]
  apply count_active h _ P.read
  intro w
  obtain ⟨y, hy⟩ := P.reach z hz w
  exact ⟨y, by rw [hy, P.read_embed]⟩

private lemma both_count {x : A} (h₁ : x.1 ≠ 0) (h₂ : x.2 ≠ 0) :
    4 ≤ (active f x).card := by
  have dim : finrank ℝ A = 4 := by simp [A, finrank_prod]
  rw [← dim]
  apply count_active h _ (LinearMap.id : A →ₗ[ℝ] A)
  intro w
  exact ⟨(w.1 / x.1, w.2 / x.2), Prod.ext (mul_div_cancel₀ _ h₁) (mul_div_cancel₀ _ h₂)⟩

omit h

private lemma coords (u : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    u z = z.re * u 1 + z.im * u Complex.I := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    u z = u (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg u hz.symm
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private def perp (u : ℂ →ₗ[ℝ] ℝ) : ℂ := ⟨-u Complex.I, u 1⟩

private lemma perp_ne {u : ℂ →ₗ[ℝ] ℝ} (hu : u ≠ 0) : perp u ≠ 0 := by
  intro hz
  have h₁ : -u Complex.I = 0 := congrArg Complex.re hz
  have h₂ : u 1 = 0 := congrArg Complex.im hz
  apply hu
  apply LinearMap.ext
  intro z
  rw [coords, h₂, neg_eq_zero.mp h₁]
  simp

private lemma perp_det (u v : ℂ →ₗ[ℝ] ℝ) :
    v (perp u) = u 1 * v Complex.I - u Complex.I * v 1 := by
  rw [coords v]
  change -u Complex.I * v 1 + u 1 * v Complex.I = _
  ring

private lemma perp_zero (u : ℂ →ₗ[ℝ] ℝ) : u (perp u) = 0 := by
  rw [perp_det]
  ring

private lemma separate {u v : ℂ →ₗ[ℝ] ℝ} (hd : v (perp u) ≠ 0)
    {z : ℂ} (hu : u z = 0) (hv : v z = 0) : z = 0 := by
  rw [perp_det] at hd
  rw [coords] at hu hv
  apply Complex.ext
  · change z.re = 0
    apply (mul_eq_zero.mp _).resolve_left hd
    linear_combination v Complex.I * hu - u Complex.I * hv
  · change z.im = 0
    apply (mul_eq_zero.mp _).resolve_left hd
    linear_combination u 1 * hv - v 1 * hu

private lemma common_zero (f : J → A →ₗ[ℝ] ℝ) (i j k : J) :
    ∃ x : A, x ≠ 0 ∧ f i x = 0 ∧ f j x = 0 ∧ f k x = 0 := by
  let T := (f i).prod ((f j).prod (f k))
  have dim : finrank ℝ (ℝ × ℝ × ℝ) < finrank ℝ A := by simp [finrank_prod, A]
  have ht : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt dim
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp ht
  have hx' : (f i x, f j x, f k x) = (0, 0, 0) := LinearMap.mem_ker.mp hx
  exact ⟨x, hn, congrArg Prod.fst hx', congrArg (fun p => p.2.1) hx',
    congrArg (fun p => p.2.2) hx'⟩

include h

/-- A common zero of three distinct forms acts through at most three outputs. -/
private lemma singular {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : A} (hi : f i x = 0) (hj : f j x = 0) (hk : f k x = 0) :
    x.1 = 0 ∨ x.2 = 0 := by
  by_contra! hn
  have hd := both_count h hn.1 hn.2
  have hs : active f x ⊆ ({i,j,k} : Finset J)ᶜ := by
    intro r hr
    rw [mem_compl]
    intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact active_iff.mp hr hi
    · exact active_iff.mp hr hj
    · exact active_iff.mp hr hk
  have hc : ({i,j,k} : Finset J).card = 3 :=
    card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
  have hu := hd.trans (card_le_card hs)
  rw [card_compl, hc, Fintype.card_fin] at hu
  omega

/-- No left form can have nonzero restrictions to both planes. -/
private lemma disjoint_blocks : Disjoint (block f leftPlane) (block f rightPlane) := by
  apply disjoint_left.mpr
  intro i hl hr
  let u := (f i).comp leftPlane.embed
  let v := (f i).comp rightPlane.embed
  have hu : perp u ≠ 0 := perp_ne (block_iff.mp hl)
  have hv : perp v ≠ 0 := perp_ne (block_iff.mp hr)
  obtain ⟨j, hj, hji⟩ := exists_mem_ne (plane_count h leftPlane hu) i
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne (plane_count h rightPlane hv) j
  have hk' : (f k).comp rightPlane.embed (perp v) ≠ 0 := active_iff.mp hk
  have hj' : (f j).comp leftPlane.embed (perp u) ≠ 0 := active_iff.mp hj
  have hik : i ≠ k := by
    intro he
    rw [← he] at hk'
    exact hk' (perp_zero v)
  obtain ⟨⟨a,b⟩, hn, hi, hj₀, hk₀⟩ := common_zero f i j k
  rcases singular h hji.symm hik hkj.symm hi hj₀ hk₀ with ha | hb
  · change a = 0 at ha
    subst a
    have hb : b = 0 := separate hk' hi hk₀
    exact hn (Prod.ext rfl hb)
  · change b = 0 at hb
    subst b
    have ha : a = 0 := separate hj' hi hj₀
    exact hn (Prod.ext ha rfl)

omit h

private lemma killed_subset {P : Plane} (f : J → A →ₗ[ℝ] ℝ) (i : J) :
    active f (P.embed (perp ((f i).comp P.embed))) ⊆ (block f P).erase i := by
  rw [subset_erase]
  exact ⟨active_block P _, fun hi => active_iff.mp hi (perp_zero ((f i).comp P.embed))⟩

include h

private lemma block_lower (P : Plane) : 3 ≤ (block f P).card := by
  obtain ⟨i, hi, _⟩ := exists_mem_ne (plane_count h P one_ne_zero) 0
  have hb := active_block P 1 hi
  have hu := perp_ne (block_iff.mp hb)
  have hc := (plane_count h P hu).trans (card_le_card (killed_subset f i))
  rw [card_erase_of_mem hb] at hc
  omega

private lemma partition :
    (block f leftPlane).card = 3 ∧ (block f rightPlane).card = 3 ∧
    (block f leftPlane)ᶜ = block f rightPlane := by
  have hs := subset_compl_iff_disjoint_right.mpr (disjoint_blocks h).symm
  have ht := card_le_card hs
  rw [card_compl, Fintype.card_fin] at ht
  have hl := block_lower h leftPlane
  have hr := block_lower h rightPlane
  refine ⟨by omega, by omega, (eq_of_subset_of_card_le hs ?_).symm⟩
  rw [card_compl, Fintype.card_fin]
  omega

/-- After annihilating one of three forms, both other terms must survive. -/
private lemma killed_eq {P : Plane} (hc : (block f P).card = 3)
    {i : J} (hi : i ∈ block f P) :
    active f (P.embed (perp ((f i).comp P.embed))) = (block f P).erase i := by
  apply eq_of_subset_of_card_le (killed_subset f i)
  rw [card_erase_of_mem hi, hc]
  exact plane_count h P (perp_ne (block_iff.mp hi))

private lemma input_det {P : Plane} (hc : (block f P).card = 3)
    {i j : J} (hi : i ∈ block f P) (hj : j ∈ block f P) (hij : i ≠ j) :
    f i (P.embed 1) * f j (P.embed Complex.I) -
      f i (P.embed Complex.I) * f j (P.embed 1) ≠ 0 := by
  have hj' : j ∈ (block f P).erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  rw [← killed_eq h hc hi] at hj'
  have hv : ((f j).comp P.embed) (perp ((f i).comp P.embed)) ≠ 0 := active_iff.mp hj'
  rw [perp_det] at hv
  exact hv

private lemma pair_outputs {P : Plane} (hc : (block f P).card = 3)
    {i j : J} (hi : i ∈ block f P) (hj : j ∈ block f P) (hij : i ≠ j)
    (w : ℂ) : ∃ a b : ℝ, a • q i + b • q j = P.embed w := by
  obtain ⟨k, hk, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset J).card < (block f P).card by rw [card_pair hij, hc]; decide)
  have he : ({i,j} : Finset J) = (block f P).erase k := by
    apply eq_of_subset_of_card_le
    · rw [subset_erase]
      exact ⟨insert_subset hi (singleton_subset_iff.mpr hj), hn⟩
    · rw [card_erase_of_mem hk, hc, card_pair hij]
  let z := perp ((f k).comp P.embed)
  have hz : z ≠ 0 := perp_ne (block_iff.mp hk)
  obtain ⟨y, hy⟩ := P.reach z hz w
  have hs : active f (P.embed z) ⊆ ({i,j} : Finset J) := by
    rw [he]
    exact killed_subset f k
  have hp := reduced_sum h _ y hs
  rw [sum_pair hij, hy] at hp
  exact ⟨_, _, hp⟩

omit h

/-- If two columns synthesize a whole coordinate plane, their in-plane
determinant is nonzero and both columns have zero transverse component.
We only need the latter conclusion for the first of the two columns. -/
private lemma pair_geometry {P : Plane} {u v : A}
    (span_pair : ∀ w : ℂ, ∃ a b : ℝ, a • u + b • v = P.embed w) :
    (P.read u).re * (P.read v).im - (P.read u).im * (P.read v).re ≠ 0 ∧
    P.other u = 0 := by
  obtain ⟨a, b, h₁⟩ := span_pair 1
  obtain ⟨c, d, h₂⟩ := span_pair Complex.I
  have hu := congrArg P.read h₁
  have hv := congrArg P.read h₂
  simp only [map_add, map_smul, P.read_embed, Complex.ext_iff, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at hu hv
  have hd : (a*d - b*c) * ((P.read u).re * (P.read v).im -
      (P.read u).im * (P.read v).re) = 1 := by
    linear_combination (c * (P.read u).im + d * (P.read v).im) * hu.1 +
      hv.2 - (c * (P.read u).re + d * (P.read v).re) * hu.2
  have hn := mul_ne_zero_iff.mp (show (a*d - b*c) * ((P.read u).re * (P.read v).im -
      (P.read u).im * (P.read v).re) ≠ 0 by rw [hd]; exact one_ne_zero)
  refine ⟨hn.2, ?_⟩
  have h₃ := congrArg P.other h₁
  have h₄ := congrArg P.other h₂
  simp only [map_add, map_smul, P.other_embed] at h₃ h₄
  have hz : (a*d - b*c) • P.other u = 0 := by
    have he := congrArg (fun z : ℂ => d • z) h₃
    have hf := congrArg (fun z : ℂ => b • z) h₄
    dsimp only at he hf
    rw [smul_add, ← mul_smul, ← mul_smul, mul_comm d a, mul_comm d b, smul_zero] at he
    rw [smul_add, ← mul_smul, ← mul_smul, smul_zero] at hf
    rw [sub_smul, sub_eq_zero]
    exact add_right_cancel (he.trans hf.symm)
  exact (smul_eq_zero.mp hz).resolve_left hn.1

/-- A six-product decomposition of multiplication on two complex planes.
The left forms contributing to the first plane give three distinct lines,
and each pair of their output projections is independent. -/
theorem rigid (q : Fin 6 → ℂ × ℂ) (f : Fin 6 → (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (g : Fin 6 → (ℂ × ℂ) → ℝ)
    (h : ∀ x y : ℂ × ℂ, ∑ j, (f j x * g j y) • q j = x * y) :
    ∃ s : Finset (Fin 6), s.card = 3 ∧
      (∀ j ∈ s, ∀ x : ℂ × ℂ, f j x = f j (x.1,0)) ∧
      (∀ j ∉ s, (q j).1 = 0) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        f i (1,0) * f j (Complex.I,0) - f i (Complex.I,0) * f j (1,0) ≠ 0) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        (q i).1.re * (q j).1.im - (q i).1.im * (q j).1.re ≠ 0) := by
  obtain ⟨hl, hr, hc⟩ := partition h
  refine ⟨block f leftPlane, hl, ?_, ?_, ?_, ?_⟩
  · intro j hj x
    have hn : j ∉ block f rightPlane := disjoint_left.mp (disjoint_blocks h) hj
    rw [block_iff, not_not] at hn
    have hz : f j (0,x.2) = 0 := DFunLike.congr_fun hn x.2
    calc
      f j x = f j ((x.1,0) + (0,x.2)) := by simp
      _ = f j (x.1,0) := by rw [map_add, hz, add_zero]
  · intro j hj
    have hj' : j ∈ block f rightPlane := by rw [← hc]; exact mem_compl.mpr hj
    obtain ⟨k, hk, hkj⟩ := exists_mem_ne (show 1 < (block f rightPlane).card by omega) j
    exact (pair_geometry (pair_outputs h hr hj' hk hkj.symm)).2
  · intro i hi j hj hij
    exact input_det h hl hi hj hij
  · intro i hi j hj hij
    exact (pair_geometry (pair_outputs h hl hi hj hij)).1

#print axioms rigid
end Lower
