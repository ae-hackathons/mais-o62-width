import SharpDefs

/-!
Fourier projection for both input orders of a single exact fit.
We reuse E012's FullFourier projection lemmas and retain the term
linear in the mean. Projection takes fixed coefficients as arguments
so reversing the tables preserves the readout and swaps the two input
coefficients of each block.
-/

noncomputable section
namespace Sharp
open Overlap Sides LinearMap
open WidthFive (R D)
open private wave full_form unique_form mixed_iff readout onto re im square
  leftSquare rightWave project_input project_column products tensor_zero from FullFourier

/-- Doubling frequency two gives minus frequency one. Thus the
quadratic term in the first coefficient carries a conjugation. -/
private lemma square_coeffs {p t : ℝ} {x y z e : ℂ}
    (h : ∀ i, 2 * (t + wave z i + wave e (D i))^2 = p + wave x i + wave y (D i)) :
    (e = 0 → x = ((4 * t : ℝ) : ℂ) * z ∧ y = z^2) ∧
    (z = 0 → y = ((4 * t : ℝ) : ℂ) * e ∧ x = star (e^2)) := by
  have hs (hz : z = 0 ∨ e = 0) := unique_form (t := p) (z := x) (e := y)
    (s := 2*t^2 + z.re^2 + z.im^2 + e.re^2 + e.im^2)
    (w := ⟨(e^2).re + 4*t*z.re, 4*t*z.im - (e^2).im⟩)
    (f := ⟨(z^2).re + 4*t*e.re, (z^2).im + 4*t*e.im⟩) (by
      intro i
      rw [← h i, square t z e i hz]
      simp only [wave]
      ring)
  constructor
  · intro he
    rw [(hs (Or.inr he)).1, (hs (Or.inr he)).2]
    constructor <;> apply Complex.ext <;> simp [he]
  · intro hz
    rw [(hs (Or.inl hz)).1, (hs (Or.inl hz)).2]
    constructor <;> apply Complex.ext <;> simp [hz, sq, mul_comm]

/-- Project one orientation with the readout and both blocks fixed.
Both blocks use the sum of the two means as their offset. -/
private lemma oriented (u v : Fin 5 → H) (W : Fin 8 → Y) (h : Fits u v W)
    (B E : Block) (ht : E.t = B.t)
    (huv : ∀ j a b, u a j + v b j =
      B.t j + wave (B.z j) a + wave (E.z j) (D a) + rightWave B E j b) :
    Coeff (readout W) B E ∧ Tilt (ker (readout W)) B E ∧ Tilt (ker (readout W)) E B := by
  let V := readout W
  choose p x y hs using fun j => full_form (leftSquare B E j)
  have ha := project_input u v W h B E p x y hs huv
  have h₁ (r : R) := project_column V r (re x) (re B.z) B E
    (2*cosOut false r) (2*sinOut false r) 0 0 (by
      intro b
      simpa only [zero_mul, add_zero] using (ha b r).1)
  have h₂ (r : R) := project_column V r (im x) (im B.z) B E
    (2*sinOut false r) (-(2*cosOut false r)) 0 0 (by
      intro b
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using (ha b r).2.1)
  have h₃ (r : R) := project_column V r (re y) (re E.z) B E
    0 0 (2*cosOut true r) (2*sinOut true r) (by
      intro b
      simpa only [zero_mul, zero_add] using (ha b r).2.2.1)
  have h₄ (r : R) := project_column V r (im y) (im E.z) B E
    0 0 (2*sinOut true r) (-(2*cosOut true r)) (by
      intro b
      simpa only [zero_mul, zero_add, neg_mul, sub_eq_add_neg] using (ha b r).2.2.2)
  obtain ⟨bm,br⟩ := products V B false (fun r =>
    ⟨(h₁ r).2.1, (h₁ r).2.2.1, (h₂ r).2.1, (h₂ r).2.2.1⟩)
  obtain ⟨em,er⟩ := products V E true (fun r =>
    ⟨(h₃ r).2.2.2.1, (h₃ r).2.2.2.2, (h₄ r).2.2.2.1, (h₄ r).2.2.2.2⟩)
  have hx : memC (ker V) x := ⟨funext (fun r => (h₁ r).1), funext (fun r => (h₂ r).1)⟩
  have hy : memC (ker V) y := ⟨funext (fun r => (h₃ r).1), funext (fun r => (h₄ r).1)⟩
  have hx' : memC (ker V) (fun j => star (x j)) := by
    simpa [memC, Pi.neg_def] using And.intro hx.1 ((ker V).neg_mem hx.2)
  have hc (j : Fin 8) := square_coeffs (t := B.t j) (z := B.z j) (e := E.z j) (hs j)
  refine ⟨⟨onto u v W h, bm, em, br, er, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact tensor_zero V B.z E.w (fun r =>
      ⟨(h₁ r).2.2.2.1, (h₁ r).2.2.2.2, (h₂ r).2.2.2.1, (h₂ r).2.2.2.2⟩)
  · exact tensor_zero V E.z B.w (fun r =>
      ⟨(h₃ r).2.1, (h₃ r).2.2.1, (h₄ r).2.1, (h₄ r).2.2.1⟩)
  · exact ⟨y, hy, fun j he => ((hc j).1 he).2⟩
  · refine ⟨fun j => star (x j), hx', fun j hz => ?_⟩
    change star (x j) = E.z j ^ 2
    rw [((hc j).2 hz).2, star_star]
  · exact ⟨x, hx, fun j he => ((hc j).1 he).1, Or.inr (fun j hz => ((hc j).2 hz).2)⟩
  · refine ⟨y, hy, fun j hz => ?_, Or.inl (fun j he => ((hc j).1 he).2)⟩
    rw [ht]
    exact ((hc j).2 hz).1

/-- The same Fourier coordinates and readout work simultaneously in
both orders. Each common mixed neuron hits both frequency blocks. -/
theorem strong_full (u v : Fin 5 → H) (W : Fin 8 → Y) (h : Fits u v W) :
    ∃ (V : Readout) (B E : Block), Strong V B E ∧ ∀ j, Common u v W j ↔ Hit B j ∧ Hit E j := by
  choose t z e hu using fun j => full_form (fun i => u i j)
  choose s w f hv using fun j => full_form (fun i => v i j)
  let B : Block := ⟨z,w,t+s⟩
  let E : Block := ⟨e,f,t+s⟩
  have huv : ∀ j a b, u a j + v b j =
      B.t j + wave (B.z j) a + wave (E.z j) (D a) + rightWave B E j b := by
    intro j a b
    rw [hu j a, hv j b]
    simp only [rightWave, B, E, Pi.add_apply]
    ring
  have hvu : ∀ j a b, v a j + u b j =
      (rev B).t j + wave ((rev B).z j) a + wave ((rev E).z j) (D a) +
      rightWave (rev B) (rev E) j b := by
    intro j a b
    rw [add_comm (v a j), huv j b a]
    simp only [rightWave, rev]
    ring
  have swap : Fits v u W := by
    intro a b c
    rw [add_comm a b, ← h b a c]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (v a i)]
  obtain ⟨base,bt,et⟩ := oriented u v W h B E rfl huv
  obtain ⟨flip,brt,ert⟩ := oriented v u W swap (rev B) (rev E) rfl hvu
  refine ⟨readout W, B, E, ⟨base,flip,bt,et,brt,ert⟩, fun j => ?_⟩
  unfold Common Hit
  rw [and_iff_right (all_active h j), mixed_iff _ (hu j), mixed_iff _ (hv j)]
  exact and_and_and_comm

#print axioms strong_full
end Sharp
