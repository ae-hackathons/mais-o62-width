import Philos.MAIS.O62LowerBound
import O62Width.Defs

/-!
# From an exact fit to Fourier data (E021, Section 1)

Starting from `IsExactFitP` (the definition used by Owen and Seinari), drop one neuron whose
output column has nonzero sum and pass to Fourier coefficients. What remains is the data
`Reduced`: complex Fourier tables `X j`, `Y j` of the remaining neurons and frequency-domain
readout weights `W j i` that

* produce the product `δ_i ⊗ δ_i` at every pair of nonzero frequencies (`bil`), and
* kill every left single-input term at a nonzero frequency (`margL`).

Blueprint: `BLUEPRINT-A.md`, Layer 1.
-/

namespace O62Width

open Finset ComplexConjugate MAIS.O62.LowerBound

/-- The `(k, 0)` Fourier coefficient of a row's square, up to the factor `p`: the left
single-input term of row `j` at frequency `k`. -/
noncomputable def Lrow {p : ℕ} [NeZero p] {ι : Type*} (X Y : ι → ZMod p → ℂ) (j : ι)
    (k : ZMod p) : ℂ :=
  ∑ t, X j t * X j (k - t) + 2 * Y j 0 * X j k

/-- The Fourier data left after removing one neuron from an exact fit. -/
structure Reduced (p : ℕ) [NeZero p] (ι : Type) [Fintype ι] (X Y W : ι → ZMod p → ℂ) :
    Prop where
  conjX : ∀ j k, X j (-k) = conj (X j k)
  conjY : ∀ j k, Y j (-k) = conj (Y j k)
  bil : ∀ i k l : ZMod p, k ≠ 0 → l ≠ 0 →
    ∑ j, W j i * (X j k * Y j l) = if k = i ∧ l = i then (p : ℂ) ^ 2 / 2 else 0
  margL : ∀ i k : ZMod p, k ≠ 0 → ∑ j, W j i * Lrow X Y j k = 0

section Helpers
variable {p : ℕ} [NeZero p]

/-- Orthogonality in the form used for the read-out: `∑_c e(ic) e(−kc) = p [i = k]`. -/
lemma sum_ch_mul_ch_neg (i k : ZMod p) :
    ∑ c : ZMod p, ch (i * c) * ch (-(k * c)) = if i = k then (p : ℂ) else 0 := by
  have e : ∀ c : ZMod p, ch (i * c) * ch (-(k * c)) = ch ((i - k) * c) := fun c => by
    rw [← ch_add]; congr 1; ring
  simp_rw [e]
  rw [sum_ch_mul]
  simp only [sub_eq_zero]

/-- The `(k, 0)` Fourier coefficient of one unit `(f a + g b)²` at a nonzero frequency `k` is
the left single-input term `∑ₜ F f t · F f (k − t) + 2 · F g 0 · F f k`. -/
lemma unit_coeff_k0 (f g : ZMod p → ℝ) {k : ZMod p} (hk : k ≠ 0) :
    ∑ a, ∑ b, (((f a + g b) ^ 2 : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(0 * b))) =
      ∑ t, F f t * F f (k - t) + 2 * F g 0 * F f k := by
  rw [unit_coeff, sum_ch_neg_mul, sum_ch_neg_mul, ite_eq_left rfl, ite_eq_right hk, zero_mul, add_zero,
    ← conv_sq]
  ring

/-- At a nonzero frequency `k`, the `(k, 0)` Fourier coefficient of any function of `a + b`
vanishes. -/
lemma sum_coeff_k0 (G : ZMod p → ℝ) {k : ZMod p} (hk : k ≠ 0) :
    ∑ a : ZMod p, ∑ b : ZMod p, ((G (a + b) : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(0 * b))) = 0 := by
  simp only [zero_mul, neg_zero, ch_zero, mul_one]
  have : ∀ a : ZMod p, ∑ b : ZMod p, ((G (a + b) : ℝ) : ℂ) * ch (-(k * a)) =
      (∑ c, (G c : ℂ)) * ch (-(k * a)) := by
    intro a
    rw [← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  simp_rw [this]
  rw [← Finset.mul_sum, sum_ch_neg_mul, ite_eq_right hk, mul_zero]

variable {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- The `z`-combination of the units is a function of `a + b`:
`∑ⱼ zⱼ(c) (xⱼ a + yⱼ b)² = [a + b = c] − V c j0 / w_{j0}`. -/
lemma zv_table (h : IsExactFitP p H x y V) (j0 : Fin H) (c a b : ZMod p) :
    ∑ j, zv V j0 j c * (x j a + y j b) ^ 2 =
      (if a + b = c then 1 else 0) - V c j0 / wv V j0 := by
  simp only [zv, sub_mul, Finset.sum_sub_distrib, h a b c]
  have : ∑ j, wv V j / wv V j0 * V c j0 * (x j a + y j b) ^ 2 =
      V c j0 / wv V j0 * ∑ j, wv V j * (x j a + y j b) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, fit_w_one h a b, mul_one]

/-- **Marginal identity.** For every column `c` and nonzero frequency `k`, the `z`-weighted left
single-input terms cancel: `∑ⱼ zⱼ(c) · Lrow j k = 0`. -/
lemma zv_marg (h : IsExactFitP p H x y V) (j0 : Fin H) (c : ZMod p) {k : ZMod p} (hk : k ≠ 0) :
    ∑ j, (zv V j0 j c : ℂ) * Lrow (fun j => F (x j)) (fun j => F (y j)) j k = 0 := by
  have e : ∀ j, Lrow (fun j => F (x j)) (fun j => F (y j)) j k =
      ∑ a, ∑ b, (((x j a + y j b) ^ 2 : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(0 * b))) := fun j => by
    rw [unit_coeff_k0 _ _ hk]; rfl
  have key := sum_coeff_k0 (fun s => (if s = c then 1 else 0) - V c j0 / wv V j0) hk
  simp only [← zv_table h j0 c] at key
  rw [← key]
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Helpers

theorem reduce {p H : ℕ} [NeZero p] {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
    (h : IsExactFitP p H x y V) :
    ∃ (ι : Type) (_ : Fintype ι) (X Y W : ι → ZMod p → ℂ),
      Fintype.card ι + 1 = H ∧ Reduced p ι X Y W := by
  obtain ⟨j0, hj0⟩ := fit_exists_j0 h
  have h0 : ∀ j c, ¬ (j ≠ j0) → zv V j0 j c = 0 := by
    intro j c hj
    rw [not_not] at hj
    subst hj
    exact zv_self hj0 c
  have hd := decData_restrict (fun j => j ≠ j0) (fit_z_data (j0 := j0) h) h0
  refine ⟨{j : Fin H // j ≠ j0}, inferInstance, fun j => F (x j.1), fun j => F (y j.1),
    fun j i => ∑ c, (zv V j0 j.1 c : ℂ) * ch (i * c), ?_, ?_⟩
  · rw [card_ne]
    have := j0.2
    omega
  refine ⟨fun j k => F_neg _ _, fun j k => F_neg _ _, ?_, ?_⟩
  · intro i k l hk hl
    have e : ∑ j : {j : Fin H // j ≠ j0},
        (∑ c, (zv V j0 j.1 c : ℂ) * ch (i * c)) * (F (x j.1) k * F (y j.1) l) =
        ∑ c, ch (i * c) *
          ∑ j : {j : Fin H // j ≠ j0}, (zv V j0 j.1 c : ℂ) * (F (x j.1) k * F (y j.1) l) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [e]
    simp_rw [fun c => hd c k l hk hl]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have e2 : ∀ c : ZMod p, ch (i * c) * ((p : ℂ) / 2 * ch (-(k * c))) =
          (p : ℂ) / 2 * (ch (i * c) * ch (-(k * c))) := fun c => by ring
      simp_rw [e2]
      rw [← Finset.mul_sum, sum_ch_mul_ch_neg]
      by_cases hik : k = i
      · subst hik; simp only [and_self, ↓reduceIte]; ring
      · rw [ite_eq_right (Ne.symm hik), ite_eq_right (fun hh => hik hh.1), mul_zero]
    · simp only [ite_eq_right hkl, mul_zero, Finset.sum_const_zero]
      rw [ite_eq_right (fun hh => hkl (hh.1.trans hh.2.symm))]
  · intro i k hk
    have e : ∀ j : {j : Fin H // j ≠ j0},
        Lrow (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) (fun j => F (y j.1)) j k =
        Lrow (fun j => F (x j)) (fun j => F (y j)) j.1 k := fun j => rfl
    simp_rw [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have e2 : ∀ j : {j : Fin H // j ≠ j0},
        (zv V j0 j.1 c : ℂ) * ch (i * c) * Lrow (fun j => F (x j)) (fun j => F (y j)) j.1 k =
        ch (i * c) * ((zv V j0 j.1 c : ℂ) * Lrow (fun j => F (x j)) (fun j => F (y j)) j.1 k) :=
      fun j => by ring
    simp_rw [e2]
    rw [← Finset.mul_sum,
      sum_subtype_of_zero (fun j => j ≠ j0)
        (fun j => (zv V j0 j c : ℂ) * Lrow (fun j => F (x j)) (fun j => F (y j)) j k)
        (fun j hj => by rw [h0 j c hj, Complex.ofReal_zero, zero_mul]),
      zv_marg h j0 c hk, mul_zero]

end O62Width
