import Sampling

/-!
On a set of rows where the kernel restricts to a line, its complex
columns are real multiples of fixed complex numbers. We use this both
for the cross products and for the square on a pure row.
-/
noncomputable section
namespace Overlap
open Sides Module LinearMap Submodule

/-- Avoid the finitely many coefficients that cancel a nonzero entry
of the rejected product. -/
theorem support_column {B : Block} {V : Readout} (hr : B.Reject V) :
    ∃ r ∈ ker V, Supported r (Hit B) := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => -B.badR i / B.badI i)).exists_notMem
  refine ⟨B.badR + a • B.badI, (ker V).add_mem hr.1 ((ker V).smul_mem a hr.2), ?_⟩
  intro i
  change B.badR i + a * B.badI i ≠ 0 ↔ B.z i ≠ 0 ∧ B.w i ≠ 0
  constructor
  · intro h
    exact ⟨fun hz => h (by simp [Block.badR, Block.badI, hz]),
      fun hw => h (by simp [Block.badR, Block.badI, hw])⟩
  · rintro ⟨hz,hw⟩ he
    by_cases hi : B.badI i = 0
    · have hre : B.badR i = 0 := by simpa [hi] using he
      exact mul_ne_zero hz (star_ne_zero.mpr hw) (Complex.ext hre hi)
    · apply ha
      exact ⟨i, (div_eq_iff hi).mpr (by linear_combination -he)⟩

lemma Line.complex {K : Space} {P : Rows} {r : H} {x : Z} (hl : Line K P r)
    (hx : memC K x) : ∃ c : ℂ, ∀ i, P i → x i = (r i : ℂ) * c := by
  obtain ⟨a,ha⟩ := hl _ hx.1
  obtain ⟨b,hb⟩ := hl _ hx.2
  refine ⟨⟨a,b⟩, fun i hi => ?_⟩
  apply Complex.ext
  · simpa [mul_comm] using ha i hi
  · simpa [mul_comm] using hb i hi

/-- If z and y meet, the ratio of z y to z (star y) fixes the
direction of y. At zeros of r the rejected product already vanishes. -/
private lemma fixed_second {P : Rows} {r : H} {x y z : Z} {a b d : ℂ}
    (ha : ∀ i, P i → x i * star (y i) = (r i : ℂ) * a)
    (hb : ∀ i, P i → z i * y i = (r i : ℂ) * b)
    (hd : ∀ i, P i → z i * star (y i) = (r i : ℂ) * d)
    (hi : ∃ i, P i ∧ z i ≠ 0 ∧ y i ≠ 0) :
    ∃ c : ℂ, ∀ i, P i → x i * y i = (r i : ℂ) * c := by
  obtain ⟨j,hj,hz,hy⟩ := hi
  have dn : d ≠ 0 := by
    intro he
    exact mul_ne_zero hz (star_ne_zero.mpr hy) ((hd j hj).trans (by rw [he, mul_zero]))
  refine ⟨a * b / d, fun i hi => ?_⟩
  by_cases hr : (r i : ℂ) = 0
  · have hp := ha i hi
    rw [hr, zero_mul, mul_eq_zero, star_eq_zero] at hp
    rw [hr, zero_mul, mul_eq_zero]
    exact hp
  rw [← mul_div_assoc, eq_div_iff dn]
  apply mul_right_cancel₀ hr
  calc
    _ = x i * star (y i) * (z i * y i) := by rw [mul_assoc, mul_comm d, ← hd i hi]; ring
    _ = _ := by rw [ha i hi, hb i hi]; ring

theorem good_on_line {B : Block} {V : Readout} {P : Rows} {r : H} {z : Z}
    (hr : B.Reject V) (hl : Line (ker V) P r) (hT : Tensor (ker V) B.z z)
    (hi : ∃ i, P i ∧ B.z i ≠ 0 ∧ z i ≠ 0) :
    ∃ c : ℂ, ∀ i, P i → B.z i * B.w i = (r i : ℂ) * c := by
  obtain ⟨a,ha⟩ := hl.complex (x := fun i => B.z i * star (B.w i)) hr
  obtain ⟨b,hb⟩ := hl.complex hT.1
  obtain ⟨d,hd⟩ := hl.complex hT.2
  obtain ⟨j,hj,hx,hz⟩ := hi
  have hm := fixed_second (x := B.w) (y := B.z) (z := z) (r := r) (P := P)
    (a := star a) (b := b) (d := star d)
    (fun i h => by simpa [star_mul, mul_comm] using congrArg star (ha i h))
    (fun i h => (mul_comm _ _).trans (hb i h))
    (fun i h => by simpa [star_mul, mul_comm] using congrArg star (hd i h))
    ⟨j,hj,hz,hx⟩
  obtain ⟨c,hc⟩ := hm
  exact ⟨c, fun i h => (mul_comm _ _).trans (hc i h)⟩

theorem good_on_line_right {B : Block} {V : Readout} {P : Rows} {r : H} {z : Z}
    (hr : B.Reject V) (hl : Line (ker V) P r) (hT : Tensor (ker V) z B.w)
    (hi : ∃ i, P i ∧ z i ≠ 0 ∧ B.w i ≠ 0) :
    ∃ c : ℂ, ∀ i, P i → B.z i * B.w i = (r i : ℂ) * c := by
  obtain ⟨a,ha⟩ := hl.complex (x := fun i => B.z i * star (B.w i)) hr
  obtain ⟨b,hb⟩ := hl.complex hT.1
  obtain ⟨d,hd⟩ := hl.complex hT.2
  exact fixed_second ha hb hd hi

theorem pure_on_line {B E : Block} {V : Readout} {P : Rows} {r : H}
    (hr : B.Reject V) (hl : Line (ker V) P r) (hm : Marginal (ker V) B E)
    (hp : ∀ i, P i → B.z i ≠ 0 ∧ E.z i = 0) :
    ∃ (c : ℂ) (f : H), ∀ i, P i → B.z i * B.w i = (f i : ℂ) * c := by
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨a,ha⟩ := hl.complex (x := fun i => B.z i * star (B.w i)) hr
  obtain ⟨b,hb⟩ := hl.complex hx
  refine ⟨b * star a, fun i => r i ^ 2 / Complex.normSq (B.z i), fun i hi => ?_⟩
  have hn : (Complex.normSq (B.z i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp (hp i hi).1)
  rw [Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, eq_div_iff hn]
  calc
    _ = B.z i ^ 2 * star (B.z i * star (B.w i)) := by
      rw [star_mul, star_star, Complex.star_def, ← Complex.mul_conj]
      ring
    _ = _ := by
      rw [← hx' i (hp i hi).2, hb i hi, ha i hi, star_mul]
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring

#print axioms support_column
#print axioms good_on_line
#print axioms good_on_line_right
#print axioms pure_on_line
end Overlap
