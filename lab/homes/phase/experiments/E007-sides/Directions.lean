import SideDefs

/-!
Block geometry for one-sided frequency purity. All ranks are over ℝ.
The opposite input may have arbitrary additional Fourier coefficients.
Only its coefficient at the frequency of this block enters the proof.
-/
noncomputable section
namespace Sides
open Module

private abbrev Idx := Fin 8

/-- Two independent real columns have some nonzero two-by-two minor. -/
private lemma pair_rank (x y : H) :
    finrank ℝ (Submodule.span ℝ ({x,y} : Set H)) = 2 ↔
    ∃ i j, x i * y j - y i * x j ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    have bound (v : H) : finrank ℝ (Submodule.span ℝ ({v} : Set H)) ≤ 1 := by
      simpa using! (finrank_span_finset_le_card (R := ℝ) ({v} : Finset H))
    by_cases hy : y = 0
    · rw [Set.pair_comm, hy, Submodule.span_insert_eq_span (Submodule.zero_mem _)] at h
      have := bound x
      omega
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    change y i ≠ 0 at hi
    have hx : x ∈ Submodule.span ℝ ({y} : Set H) := by
      refine Submodule.mem_span_singleton.mpr ⟨x i / y i, ?_⟩
      funext j
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
      linear_combination hz i j
    rw [Submodule.span_insert_eq_span hx] at h
    have := bound y
    omega
  · rintro ⟨i,j,hij⟩
    have h : LinearIndependent ℝ ![x,y] := by
      rw [LinearIndependent.pair_iff]
      intro a b he
      have hi : a * x i + b * y i = 0 := congrFun he i
      have hj : a * x j + b * y j = 0 := congrFun he j
      constructor
      · apply (mul_eq_zero.mp _).resolve_left hij
        linear_combination y j * hi - y i * hj
      · apply (mul_eq_zero.mp _).resolve_left hij
        linear_combination x i * hj - x j * hi
    have hr : Set.range ![x,y] = ({x,y} : Set H) := Matrix.range_cons_cons_empty x y ![]
    rw [← hr, finrank_span_eq_card h, Fintype.card_fin]

private def pt (z : ℂ) : Mixing.Plane := (z.re, z.im)

private lemma good_identity (z w : ℂ) :
    Complex.normSq z • (z * w) = z^2 * star (z * star w) := by
  rw [Complex.real_smul, star_mul, star_star, Complex.star_def, ← Complex.mul_conj]
  ring

private lemma product_minor (a b c d : ℂ) :
    Mixing.det (pt (a * star b)) (pt (c * star d)) =
      Mixing.det (pt a) (pt c) * (b.re*d.re + b.im*d.im) -
        (a.re*c.re + a.im*c.im) * Mixing.det (pt b) (pt d) := by
  simp only [Mixing.det, pt, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Collinearity of both the squared and the rejected directions implies
collinearity of the desired products, including when either input is zero. -/
private lemma good_minor (z w x y : ℂ)
    (hs : Mixing.det (pt (z^2)) (pt (x^2)) = 0)
    (hb : Mixing.det (pt (z * star w)) (pt (x * star y)) = 0) :
    Mixing.det (pt (z * w)) (pt (x * y)) = 0 := by
  by_cases hz : z = 0
  · simp [hz, Mixing.det, pt]
  by_cases hx : x = 0
  · simp [hx, Mixing.det, pt]
  have hn : Complex.normSq z * Complex.normSq x ≠ 0 :=
    mul_ne_zero (mt Complex.normSq_eq_zero.mp hz) (mt Complex.normSq_eq_zero.mp hx)
  apply (mul_eq_zero.mp _).resolve_left hn
  calc
    _ = Mixing.det (pt (Complex.normSq z • (z * w))) (pt (Complex.normSq x • (x * y))) := by
      simp only [Mixing.det, pt, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    _ = 0 := by rw [good_identity, good_identity, product_minor, hs, hb, zero_mul, mul_zero, sub_zero]

theorem square_rank (B : Block) (hind : finrank ℝ B.products = 2)
    (hbad : finrank ℝ (Submodule.span ℝ ({B.badR, B.badI} : Set H)) ≤ 1) :
    finrank ℝ B.squares = 2 := by
  obtain ⟨i,j,hij⟩ := (pair_rank B.goodR B.goodI).mp hind
  apply (pair_rank B.sqR B.sqI).mpr
  refine ⟨i,j,fun hs => hij (good_minor (B.z i) (B.w i) (B.z j) (B.w j) hs ?_)⟩
  by_contra hb
  have h := (pair_rank B.badR B.badI).mpr ⟨i,j,hb⟩
  omega

#print axioms square_rank

private lemma same_line {z w : ℂ} (hz : z ≠ 0)
    (hd : Mixing.det (pt z) (pt w) = 0) : ∃ r : ℝ, w = r • z := by
  change z.re * w.im - z.im * w.re = 0 at hd
  by_cases hx : z.re = 0
  · have hy : z.im ≠ 0 := fun he => hz (Complex.ext hx he)
    refine ⟨w.im / z.im, Complex.ext ?_ ?_⟩
    · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hy]
      linear_combination -hd
    · rw [Complex.smul_im, smul_eq_mul, div_mul_cancel₀ _ hy]
  · refine ⟨w.re / z.re, Complex.ext ?_ ?_⟩
    · rw [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ hx]
    · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hx]
      linear_combination hd

private lemma scale_pair {x y : H} {i j : Idx} {s : ℝ}
    (hx : x j = s * x i) (hy : y j = s * y i)
    {v : H} (hv : v ∈ Submodule.span ℝ ({x,y} : Set H)) : v j = s * v i := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

private lemma scale_squares {B : Block} {i j : Idx} {r : ℝ}
    (hz : B.z j = r • B.z i) {v : H} (hv : v ∈ B.squares) : v j = r^2 * v i := by
  have hs : B.z j ^ 2 = (r^2) • (B.z i ^ 2) := by
    rw [hz, Complex.real_smul, Complex.real_smul, Complex.ofReal_pow, mul_pow]
  have hR := congrArg Complex.re hs
  have hI := congrArg Complex.im hs
  rw [Complex.smul_re, smul_eq_mul] at hR
  rw [Complex.smul_im, smul_eq_mul] at hI
  exact scale_pair (i := i) (j := j) (s := r^2) (x := B.sqR) (y := B.sqI) hR hI hv

/-- The rejected coefficient scales quadratically. Cancelling the nonzero
representative z i recovers the same law for the desired coefficient,
without dividing by any w or even requiring z j to be nonzero. -/
private lemma scale_products {B : Block} (hr : B.badR ∈ B.squares)
    (hi : B.badI ∈ B.squares) {i j : Idx} {r : ℝ} (hn : B.z i ≠ 0)
    (hz : B.z j = r • B.z i) {v : H} (hv : v ∈ B.products) : v j = r^2 * v i := by
  have hb : B.z j * star (B.w j) = (r^2) • (B.z i * star (B.w i)) :=
    Complex.ext (by rw [Complex.smul_re, smul_eq_mul]; exact scale_squares hz hr)
      (by rw [Complex.smul_im, smul_eq_mul]; exact scale_squares hz hi)
  have hw : (r : ℂ) * B.w j = ((r^2 : ℝ) : ℂ) * B.w i := by
    apply star_injective
    rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    apply mul_left_cancel₀ hn
    rw [hz, Complex.real_smul, Complex.real_smul, Complex.star_def] at hb
    linear_combination hb
  have hg : B.z j * B.w j = (r^2) • (B.z i * B.w i) := by
    rw [hz, Complex.real_smul, Complex.real_smul]
    linear_combination B.z i * hw
  have hR := congrArg Complex.re hg
  have hI := congrArg Complex.im hg
  rw [Complex.smul_re, smul_eq_mul] at hR
  rw [Complex.smul_im, smul_eq_mul] at hI
  exact scale_pair (i := i) (j := j) (s := r^2) (x := B.goodR) (y := B.goodI) hR hI hv

private lemma zero_row {B : Block} {j : Idx} (hz : B.z j = 0)
    {v : H} (hv : v ∈ (B.squares ⊔ B.products : Space)) : v j = 0 := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hy
  simp [Block.sqR, Block.sqI, Block.goodR, Block.goodI, hz]

/-- A profile space of dimension greater than three has a nonzero entry
outside any three prescribed rows, witnessed by a vector zero on them. -/
private lemma pick_row (D : Space) (hd : 3 < finrank ℝ D) (i j k : Idx) :
    ∃ (v : H) (l : Idx), v ∈ D ∧ v i = 0 ∧ v j = 0 ∧ v k = 0 ∧ v l ≠ 0 := by
  let ev (a : Idx) : D →ₗ[ℝ] ℝ := (LinearMap.proj a : H →ₗ[ℝ] ℝ).comp D.subtype
  let T := (ev i).prod ((ev j).prod (ev k))
  have lt : finrank ℝ (ℝ × ℝ × ℝ) < finrank ℝ D := by simpa [finrank_prod] using hd
  have hk : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt lt
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (mt Submodule.coe_eq_zero.mp hn)
  have he : ((v : H) i, (v : H) j, (v : H) k) = (0,0,0) := LinearMap.mem_ker.mp hv
  exact ⟨v,l,v.property,congrArg Prod.fst he,congrArg (fun p => p.2.1) he,
    congrArg (fun p => p.2.2) he,hl⟩

private lemma fresh_direction {B : Block} (hr : B.badR ∈ B.squares)
    (hi : B.badI ∈ B.squares) (hd : 3 < finrank ℝ (B.squares ⊔ B.products : Space))
    (i j k : Idx) :
    ∃ l, B.z l ≠ 0 ∧
      (B.z i ≠ 0 → Mixing.det (pt (B.z i)) (pt (B.z l)) ≠ 0) ∧
      (B.z j ≠ 0 → Mixing.det (pt (B.z j)) (pt (B.z l)) ≠ 0) ∧
      (B.z k ≠ 0 → Mixing.det (pt (B.z k)) (pt (B.z l)) ≠ 0) := by
  obtain ⟨v,l,hv,vi,vj,vk,vl⟩ := pick_row _ hd i j k
  have hn (a : Idx) (ha : v a = 0) (nz : B.z a ≠ 0) :
      Mixing.det (pt (B.z a)) (pt (B.z l)) ≠ 0 := by
    intro hz
    obtain ⟨r,hz'⟩ := same_line nz hz
    apply vl
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [Pi.add_apply, scale_squares hz' hx, scale_products hr hi nz hz' hy, ← mul_add]
    rw [Pi.add_apply] at ha
    rw [ha, mul_zero]
  exact ⟨l,fun hz => vl (zero_row hz hv),hn i vi,hn j vj,hn k vk⟩

/-- When the offset columns lie in the square plane, every input direction
is a root of the same homogeneous cubic from E004. -/
private lemma cubic {B : Block} {a b c d : ℝ}
    (hR : a • B.sqR + b • B.sqI = B.linR)
    (hI : c • B.sqR + d • B.sqI = B.linI) (j : Idx) :
    Mixing.Q a b c d (pt (B.z j)) = 0 := by
  have h₁ := congrFun hR j
  have h₂ := congrFun hI j
  simp only [Block.sqR, Block.sqI, Block.linR, Block.linI, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, pow_two, Complex.mul_re, Complex.mul_im] at h₁ h₂
  simp only [Mixing.Q, Mixing.det, Mixing.sqMap, pt]
  linear_combination (B.z j).im * h₁ - (B.z j).re * h₂

/-- The span of the square and matching product columns has rank at
most three unless both offset columns vanish. -/
theorem profile_rank (B : Block) (hr : B.badR ∈ B.squares) (hi : B.badI ∈ B.squares)
    (hl : B.linR ∈ B.squares) (hm : B.linI ∈ B.squares) (hn : B.linR ≠ 0 ∨ B.linI ≠ 0) :
    finrank ℝ (B.squares ⊔ B.products : Space) ≤ 3 := by
  by_contra! hd
  obtain ⟨i,zi,_⟩ := fresh_direction hr hi hd 0 0 0
  obtain ⟨j,zj,hij,_⟩ := fresh_direction hr hi hd i i i
  obtain ⟨k,zk,hik,hjk,_⟩ := fresh_direction hr hi hd i j j
  obtain ⟨l,_,hil,hjl,hkl⟩ := fresh_direction hr hi hd i j k
  obtain ⟨a,b,hR⟩ := Submodule.mem_span_pair.mp hl
  obtain ⟨c,d,hI⟩ := Submodule.mem_span_pair.mp hm
  have hQ := cubic (B := B) hR hI
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Mixing.four_lines a b c d
    (pt (B.z i)) (pt (B.z j)) (pt (B.z k)) (pt (B.z l))
    (hij zi) (hik zi) (hil zi) (hjk zj) (hjl zj) (hkl zk)
    (hQ i) (hQ j) (hQ k) (hQ l)
  simp only [zero_smul, zero_add] at hR hI
  exact hn.elim (fun h => h hR.symm) (fun h => h hI.symm)

#print axioms profile_rank
end Sides

