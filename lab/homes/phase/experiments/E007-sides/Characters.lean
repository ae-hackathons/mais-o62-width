import SideDefs

/-!
A semantic check on single-frequency tables. The delta identity from the
width-eight witness supplies a resolution of the input grid into five
characters. Orthogonality under translation shows this list is exhaustive.
-/

noncomputable section
namespace Sides
open WidthFive

private def phase (k : Bool) (i : R) : ℂ := ⟨C (arg k i), S (arg k i)⟩

private lemma phase_zero (k : Bool) : phase k 0 = 1 := by
  cases k <;> rfl

private lemma phase_add (k : Bool) (i j : R) :
    phase k (i+j) = phase k i * phase k j := by
  have h : arg k (i+j) = arg k i + arg k j := by
    cases k
    · rfl
    · exact dadd i j
  apply Complex.ext <;> simp [phase, h, cadd, sadd]
  ring

private lemma phase_neg (k : Bool) (i : R) : arg k (-i) = -(arg k i) := by
  cases k <;> simp [arg, D]

/-- Translating the summation index by a symbol on which the two
characters differ forces the sum to vanish. -/
private lemma orthogonal (χ ψ : R → ℂ)
    (hχ : ∀ i j, χ (i+j) = χ i * χ j) (hψ : ∀ i j, ψ (i+j) = ψ i * ψ j)
    (hne : χ ≠ ψ) : ∑ i, χ i * ψ (-i) = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  suffices (χ a - ψ a) * ∑ i, χ i * ψ (-i) = 0 from
    (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha)
  rw [sub_mul, sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro i
  change χ a * (χ i * ψ (-i)) = ψ a * (χ (a+i) * ψ (-(a+i)))
  rw [← mul_assoc, ← hχ, mul_left_comm (ψ a), ← hψ,
    show a + -(a+i) = -i by simp]

private lemma delta_sum (i : R) :
    1 + phase false (-i) + phase false i + phase true (-i) + phase true i =
      if i = 0 then (5 : ℂ) else 0 := by
  have h := WidthFive.kernel i
  apply Complex.ext
  · simp only [phase, phase_neg, cneg, Complex.add_re, Complex.one_re, apply_ite Complex.re,
      Complex.re_ofNat, Complex.zero_re]
    change 1 + C i + C i + C (D i) + C (D i) = _
    linear_combination h
  · simp [phase, phase_neg, sneg, apply_ite Complex.im]

private lemma classify (χ : R → ℂ) (h₀ : χ 0 = 1)
    (hχ : ∀ i j, χ (i+j) = χ i * χ j) :
    χ = (fun _ => 1) ∨ ∃ k, χ = phase k ∨ χ = fun i => phase k (-i) := by
  by_contra! h
  have h₁ : ∑ i, χ i = 0 := by
    simpa using orthogonal χ (fun _ => 1) hχ (by simp) h.1
  have hn (k : Bool) : ∑ i, χ i * phase k (-i) = 0 :=
    orthogonal χ (phase k) hχ (phase_add k) (h.2 k).1
  have hp (k : Bool) : ∑ i, χ i * phase k i = 0 := by
    simpa only [neg_neg] using orthogonal χ (fun i => phase k (-i)) hχ
      (by intro i j; simp [phase_add, mul_comm]) (h.2 k).2
  have ht := congrArg (fun f : R → ℂ => ∑ i, χ i * f i) (funext delta_sum)
  simp only [mul_add, Finset.sum_add_distrib, mul_one, h₁, hn, hp] at ht
  norm_num [mul_ite, h₀] at ht

/-- Purity is intrinsic. A real table is pure exactly when it is an affine
combination of the two components of a single complex group character.
The trivial character accounts for constant tables. -/
theorem pure_iff_character (u : Fin 5 → ℝ) :
    Pure u ↔ ∃ χ : Fin 5 → ℂ, χ 0 = 1 ∧ (∀ i j, χ (i+j) = χ i * χ j) ∧
      ∃ t a b : ℝ, ∀ i, u i = t + a * (χ i).re + b * (χ i).im := by
  constructor
  · rintro ⟨k,t,a,b,h⟩
    exact ⟨phase k, phase_zero k, phase_add k, t,a,b,h⟩
  · rintro ⟨χ,h₀,hχ,t,a,b,h⟩
    rcases classify χ h₀ hχ with rfl | ⟨k,rfl | rfl⟩
    · refine ⟨false,t+a,0,0,fun i => ?_⟩
      simp [h]
    · exact ⟨k,t,a,b,h⟩
    · refine ⟨k,t,a,-b,fun i => ?_⟩
      simp [h, phase, phase_neg, cneg, sneg]

#print axioms pure_iff_character

end Sides
