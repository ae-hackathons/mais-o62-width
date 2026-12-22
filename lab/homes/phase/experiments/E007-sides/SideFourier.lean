import SideDefs

/-!
Project the full lookup-table equation twice. The left tables are assumed
pure. We keep all four nonconstant coefficients of each right table.
The doubled equations avoid fractions in the square and linear terms.
-/

noncomputable section
namespace Sides
open WidthFive

private def wave (z : ℂ) (i : R) : ℝ := z.re * C i + z.im * S i

private lemma pure_form (u : Y) (h : Pure u) :
    ∃ (t : ℝ) (z e : ℂ), (z = 0 ∨ e = 0) ∧ ∀ i, u i = t + wave z i + wave e (D i) := by
  obtain ⟨k,t,a,b,hk⟩ := h
  cases k
  · refine ⟨t, ⟨a,b⟩, 0, Or.inr rfl, fun i => ?_⟩
    simp [hk, wave, arg, add_assoc]
  · refine ⟨t, 0, ⟨a,b⟩, Or.inl rfl, fun i => ?_⟩
    simp [hk, wave, arg, add_assoc]

private lemma full_form (v : Y) :
    ∃ (t : ℝ) (w e : ℂ), ∀ i, v i = t + wave w i + wave e (D i) := by
  obtain ⟨t,f,h⟩ := Lower.expand v
  refine ⟨t, ⟨f (1,0), f (Complex.I,0)⟩, ⟨f (0,1), f (0,Complex.I)⟩, fun i => ?_⟩
  have hx : Lower.X i = C i • ((1,0) : Lower.A) + S i • ((Complex.I,0) : Lower.A) +
      C (D i) • ((0,1) : Lower.A) + S (D i) • ((0,Complex.I) : Lower.A) := by
    apply Prod.ext <;> apply Complex.ext <;> simp [Lower.X]
  rw [h i, hx]
  simp only [map_add, map_smul, smul_eq_mul, wave]
  ring

private def readout (W : Fin 8 → Y) : Readout where
  toFun x c := ∑ j, W j c * x j
  map_add' x y := by funext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by funext c; simp [Finset.mul_sum, mul_left_comm]

private def hidden (u v : R → H) (a b : R) : H := fun j => (u a j + v b j)^2

private lemma onto (u v : R → H) (W : Fin 8 → Y) (h : Fits u v W) :
    Function.Surjective (readout W) := by
  intro y
  refine ⟨∑ i, y i • hidden u v i 0, ?_⟩
  rw [map_sum]
  funext c
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have ht (i : R) : readout W (hidden u v i 0) c = if i = c then 1 else 0 := by
    simpa only [add_zero] using! h i 0 c
  simp [ht, mul_ite]

private def row (t a b c d : H) (i : R) : H :=
  t + C i • a + S i • b + C (D i) • c + S (D i) • d

/-- Extract the coefficients after applying the readout. -/
private lemma coefficients (V : Readout) (r : R) (t a b c d : H) (s x y z w : ℝ)
    (h : ∀ i, V (row t a b c d i) r =
      s + x * C i + y * S i + z * C (D i) + w * S (D i)) :
    V t r = s ∧ V a r = x ∧ V b r = y ∧ V c r = z ∧ V d r = w := by
  have hu := Lower.unique (V t r - s) (V a r - x) (V b r - y) (V c r - z) (V d r - w) (by
    intro i
    have hi := h i
    simp only [row, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linear_combination hi)
  simpa only [sub_eq_zero] using hu

private def re (f : Fin 8 → ℂ) : H := fun j => (f j).re
private def im (f : Fin 8 → ℂ) : H := fun j => (f j).im

/-- A nonconstant coefficient in the first input, as a table in the second. -/
private def column (Q p : H) (B E : Block) (i : R) : H :=
  fun j => Q j + 4 * p j * (wave (B.w j) i + wave (E.w j) (D i))

private lemma project_column (V : Readout) (r : R) (Q p : H) (B E : Block)
    (x y z w : ℝ) (h : ∀ i, V (column Q p B E i) r =
      x * C i + y * S i + z * C (D i) + w * S (D i)) :
    V Q r = 0 ∧
    4 * V (p * re B.w) r = x ∧ 4 * V (p * im B.w) r = y ∧
    4 * V (p * re E.w) r = z ∧ 4 * V (p * im E.w) r = w := by
  have hc := coefficients V r Q ((4 : ℝ) • (p * re B.w)) ((4 : ℝ) • (p * im B.w))
    ((4 : ℝ) • (p * re E.w)) ((4 : ℝ) • (p * im E.w)) 0 x y z w (by
      intro i
      rw [zero_add, ← h]
      suffices row Q ((4 : ℝ) • (p * re B.w)) ((4 : ℝ) • (p * im B.w))
          ((4 : ℝ) • (p * re E.w)) ((4 : ℝ) • (p * im E.w)) i = column Q p B E i by rw [this]
      funext j
      simp only [row, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, re, im,
        column, wave]
      ring)
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hc

/-- Squaring a wave at frequency two doubles it to minus frequency one. -/
private lemma square (t : ℝ) (z e : ℂ) (i : R) (hs : z = 0 ∨ e = 0) :
    2 * (t + wave z i + wave e (D i))^2 =
      (2*t^2 + z.re^2 + z.im^2 + e.re^2 + e.im^2) +
      C i * ((e^2).re + 4*t*z.re) + S i * (4*t*z.im - (e^2).im) +
      C (D i) * ((z^2).re + 4*t*e.re) + S (D i) * ((z^2).im + 4*t*e.im) := by
  rcases hs with rfl | rfl
  · have hc := cadd (D i) (D i)
    have hs := sadd (D i) (D i)
    rw [show D i + D i = -i from twice i, cneg] at hc
    rw [show D i + D i = -i from twice i, sneg] at hs
    have hw : wave e (D i) = e.re * C (D i) + e.im * S (D i) := rfl
    rw [hw, show wave 0 i = 0 by simp [wave], hc, show S i = -(S (D i) * C (D i) +
      C (D i) * S (D i)) by rw [← hs, neg_neg]]
    simp only [Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im]
    linear_combination (e.re^2 + e.im^2) * circle (D i)
  · simp only [wave, D, cadd, sadd, Complex.zero_re, Complex.zero_im, sq,
      Complex.mul_re, Complex.mul_im]
    linear_combination (z.re^2 + z.im^2) * circle i

private def offset (B E : Block) (i : R) : H :=
  fun j => B.t j + wave (B.w j) i + wave (E.w j) (D i)

private def baseline (B E : Block) (b : R) : H := fun j =>
  2*(offset B E b j)^2 + (B.z j).re^2 + (B.z j).im^2 + (E.z j).re^2 + (E.z j).im^2

private def col₁ (B E : Block) (b : R) : H :=
  column (E.sqR + (4 : ℝ) • B.linR) (re B.z) B E b
private def col₂ (B E : Block) (b : R) : H :=
  column (-(E.sqI - (4 : ℝ) • B.linI)) (im B.z) B E b
private def col₃ (B E : Block) (b : R) : H :=
  column (B.sqR + (4 : ℝ) • E.linR) (re E.z) B E b
private def col₄ (B E : Block) (b : R) : H :=
  column (B.sqI + (4 : ℝ) • E.linI) (im E.z) B E b

private lemma rows (u v : R → H) (B E : Block) (ht : E.t = B.t)
    (hs : ∀ j, B.z j = 0 ∨ E.z j = 0)
    (h : ∀ j a b, u a j + v b j =
      offset B E b j + wave (B.z j) a + wave (E.z j) (D a)) (a b : R) :
    row (baseline B E b) (col₁ B E b) (col₂ B E b) (col₃ B E b) (col₄ B E b) a =
      (2 : ℝ) • hidden u v a b := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, hidden, h, square _ _ _ _ (hs j)]
  simp only [row, baseline, col₁, col₂, col₃, col₄, column, re, im, Block.linR, Block.linI,
    Block.sqR, Block.sqI, offset, ht, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

private lemma project_input (u v : R → H) (W : Fin 8 → Y) (h : Fits u v W)
    (B E : Block) (ht : E.t = B.t) (hs : ∀ j, B.z j = 0 ∨ E.z j = 0)
    (huv : ∀ j a b, u a j + v b j =
      offset B E b j + wave (B.z j) a + wave (E.z j) (D a)) (b r : R) :
    readout W (col₁ B E b) r = 2*cosOut false r * C b + 2*sinOut false r * S b ∧
    readout W (col₂ B E b) r = 2*sinOut false r * C b - 2*cosOut false r * S b ∧
    readout W (col₃ B E b) r = 2*cosOut true r * C (D b) + 2*sinOut true r * S (D b) ∧
    readout W (col₄ B E b) r = 2*sinOut true r * C (D b) - 2*cosOut true r * S (D b) := by
  have hc := coefficients (readout W) r (baseline B E b)
    (col₁ B E b) (col₂ B E b) (col₃ B E b) (col₄ B E b)
    (2/5)
    (2*cosOut false r * C b + 2*sinOut false r * S b)
    (2*sinOut false r * C b - 2*cosOut false r * S b)
    (2*cosOut true r * C (D b) + 2*sinOut true r * S (D b))
    (2*sinOut true r * C (D b) - 2*cosOut true r * S (D b)) (by
      intro a
      have hh : readout W (hidden u v a b) r = if a+b = r then 1 else 0 := h a b r
      rw [rows u v B E ht hs huv, map_smul, Pi.smul_apply, smul_eq_mul, hh, ← WidthFive.delta]
      simp [dadd, cadd, sadd, cosOut, sinOut, arg]
      ring)
  exact hc.2

/-- The two desired products and the two terms in the kernel come from
the four real mixed coefficients in a single frequency pair. -/
private lemma products (V : Readout) (B : Block) (k : Bool)
    (h : ∀ r,
      4 * V (re B.z * re B.w) r = 2 * cosOut k r ∧
      4 * V (re B.z * im B.w) r = 2 * sinOut k r ∧
      4 * V (im B.z * re B.w) r = 2 * sinOut k r ∧
      4 * V (im B.z * im B.w) r = -(2 * cosOut k r)) :
    B.Match V k ∧ B.Reject V := by
  have h₁ : B.goodR = re B.z * re B.w - im B.z * im B.w := by
    funext j
    simp [Block.goodR, re, im]
  have h₂ : B.goodI = re B.z * im B.w + im B.z * re B.w := by
    funext j
    simp [Block.goodI, re, im]
  have h₃ : B.badR = re B.z * re B.w + im B.z * im B.w := by
    funext j
    simp [Block.badR, re, im]
  have h₄ : B.badI = im B.z * re B.w - re B.z * im B.w := by
    funext j
    simp [Block.badI, re, im]
    ring
  unfold Block.Match Block.Reject
  rw [h₁, h₂, h₃, h₄, map_add, map_sub, map_add, map_sub]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> funext r <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] <;>
    obtain ⟨ha,hb,hc,hd⟩ := h r <;> linarith only [ha,hb,hc,hd]

/-- A fit with pure left tables gives the full two-block system, without any
purity requirement on the right tables and allowing arbitrary offsets. -/
theorem equations (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ)
    (h : Fits u v W) (hp : ∀ j, Pure (fun i => u i j)) :
    ∃ (V : Readout) (B E : Block), Equations V B E := by
  choose t z e hs hu using fun j => pure_form (fun i => u i j) (hp j)
  choose s w f hv using fun j => full_form (fun i => v i j)
  let B : Block := ⟨z,w,t+s⟩
  let E : Block := ⟨e,f,t+s⟩
  let V := readout W
  have huv : ∀ j a b, u a j + v b j =
      offset B E b j + wave (B.z j) a + wave (E.z j) (D a) := by
    intro j a b
    rw [hu j a, hv j b]
    simp only [offset, B, E, Pi.add_apply]
    ring
  have ha := project_input u v W h B E rfl hs huv
  have h₁ (r : R) := project_column V r (E.sqR + (4 : ℝ) • B.linR) (re B.z) B E
    (2*cosOut false r) (2*sinOut false r) 0 0 (by
      intro b
      simpa only [zero_mul, add_zero] using! (ha b r).1)
  have h₂ (r : R) := project_column V r (-(E.sqI - (4 : ℝ) • B.linI)) (im B.z) B E
    (2*sinOut false r) (-(2*cosOut false r)) 0 0 (by
      intro b
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using! (ha b r).2.1)
  have h₃ (r : R) := project_column V r (B.sqR + (4 : ℝ) • E.linR) (re E.z) B E
    0 0 (2*cosOut true r) (2*sinOut true r) (by
      intro b
      simpa only [zero_mul, zero_add] using! (ha b r).2.2.1)
  have h₄ (r : R) := project_column V r (B.sqI + (4 : ℝ) • E.linI) (im E.z) B E
    0 0 (2*sinOut true r) (-(2*cosOut true r)) (by
      intro b
      simpa only [zero_mul, zero_add, neg_mul, sub_eq_add_neg] using! (ha b r).2.2.2)
  obtain ⟨bm,br⟩ := products V B false (fun r =>
    ⟨(h₁ r).2.1, (h₁ r).2.2.1, (h₂ r).2.1, (h₂ r).2.2.1⟩)
  obtain ⟨em,er⟩ := products V E true (fun r =>
    ⟨(h₃ r).2.2.2.1, (h₃ r).2.2.2.2, (h₄ r).2.2.2.1, (h₄ r).2.2.2.2⟩)
  refine ⟨V, B, E, onto u v W h, hs, bm, em, br, er,
    funext (fun r => (h₃ r).1), funext (fun r => (h₄ r).1), funext (fun r => (h₁ r).1), ?_⟩
  funext r
  simpa only [map_neg, Pi.neg_apply, neg_eq_zero, Pi.zero_apply] using (h₂ r).1

#print axioms equations
end Sides
