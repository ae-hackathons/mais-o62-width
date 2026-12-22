import Philos.MAIS.O62LowerBound
import MAIS.O62.O62Upper
import Philos.MAIS.O62Width12

/-!
# The upper bound of Theorem B: `H(p) ≤ 2p − 1 − (f + g + h)`

`f`, `g`, `h` are `1` when `3`, `5`, `7` divide `p`. Each such divisor `d` runs a minimum circuit for
`ZMod d` on its subgroup of frequencies, one neuron cheaper than Fourier, and all of them share one
constant neuron. The constructions for `d = 3, 5` and the sharing are Seinari's (`MAIS.O62Upper`);
`d = 7` uses Mitchell Owen and Claude Opus's width-12 fit at `p = 7` (MAIS issue #2), vendored in
`Owen/` (see `Owen/README.md`).

In the paper's notation `2p − 1 − (f + g + h) = U − h`.
Blueprint: `BLUEPRINT-B-assembly.md`, Section 4.
-/

namespace O62Width

open MAIS.O62.LowerBound
open MAIS.O62Upper (Fits FitsConst fits_of_fitsConst fitsConst_fourier fitsConst_three
  fitsConst_five fitsConst_of_dvd fitsConst_saving_add)
open Philos.MAIS.O62.PackedPoly (qeval peval realVal)
open Philos.MAIS.O62Width12Data (exx exy)
open Philos.MAIS.O62Width12Sound (rv ent rv_nil)
open Philos.MAIS.O62Width12 (xfit yfit Vfit fit_of_roots)

/-- Number of the divisors `3`, `5`, `7` of `p`. -/
def savings (p : ℕ) : ℕ :=
  (if 3 ∣ p then 1 else 0) + (if 5 ∣ p then 1 else 0) + (if 7 ∣ p then 1 else 0)

/-! ### Seinari's `Fits` is Theorem A's `IsExactFitP` -/

/-- Seinari's `Fits p h` says exactly that some width-`h` network is an exact fit in the sense of
`IsExactFitP`; only the argument order of the output weights differs (`V c j = w j c`). -/
theorem fits_iff_exists_isExactFitP (p h : ℕ) :
    Fits p h ↔ ∃ (x y : Fin h → ZMod p → ℝ) (V : ZMod p → Fin h → ℝ), IsExactFitP p h x y V := by
  constructor
  · rintro ⟨u, v, w, hfit⟩
    exact ⟨u, v, fun c j => w j c, hfit⟩
  · rintro ⟨x, y, V, hfit⟩
    exact ⟨x, y, fun j c => V c j, hfit⟩

/-! ### `p = 7`: Owen's width-12 fit has a constant unit -/

/-- In Owen's data, the explicit unit `3` has input `x₃ = 0` on all of `ZMod 7`. -/
lemma exx_three (a : ZMod 7) : ent exx 3 a.val = ([], 1) := by
  revert a
  decide +kernel

/-- In Owen's data, the explicit unit `3` has input `y₃ = ±1` on all of `ZMod 7`. -/
lemma exy_three (b : ZMod 7) : ent exy 3 b.val = ([[1]], 1) ∨ ent exy 3 b.val = ([[-1]], 1) := by
  revert b
  decide +kernel

/-- The data entry `([[1]], 1)` stands for the real number `1`. -/
lemma rv_one (g0 k0 : ℝ) : rv g0 k0 ([[1]], 1) = 1 := by
  simp [rv, realVal, qeval, peval]

/-- The data entry `([[-1]], 1)` stands for the real number `-1`. -/
lemma rv_neg_one (g0 k0 : ℝ) : rv g0 k0 ([[-1]], 1) = -1 := by
  simp [rv, realVal, qeval, peval]

/-- Unit `3` of Owen's width-12 fit is constant: `(x₃ a + y₃ b)² = (0 ± 1)² = 1`. -/
lemma unit_three_sq (g0 k0 : ℝ) (τ : Fin 5 → ℝ) (a b : ZMod 7) :
    (xfit g0 k0 τ 3 a + yfit g0 k0 τ 3 b) ^ 2 = 1 := by
  have h3 : (3 : Fin 12) = Fin.castAdd 5 (3 : Fin 7) := rfl
  rw [xfit, yfit, h3, Fin.append_left, Fin.append_left, show ((3 : Fin 7) : ℕ) = 3 from rfl,
    exx_three a, rv_nil]
  rcases exy_three b with h | h <;> rw [h] <;> simp [rv_one, rv_neg_one]

/-- **`FitsConst 7 11`**: Owen's width-12 fit at `p = 7`, with its constant unit `3` moved to index
`0` (the same reindexing as Seinari's `fitsConst_five`). -/
theorem fitsConst_seven : FitsConst 7 11 := by
  obtain ⟨g0, k0, hg, hk, τ, hτ, hroot⟩ := Philos.MAIS.O62Width12Roots.exists_roots
  have hfit := fit_of_roots hg hk hτ hroot
  let σ : Equiv.Perm (Fin 12) := Equiv.swap 0 3
  refine ⟨fun j => xfit g0 k0 τ (σ j), fun j => yfit g0 k0 τ (σ j),
    fun j c => Vfit g0 k0 τ c (σ j), fun a b => ?_, fun a b c => ?_⟩
  · simpa [σ] using unit_three_sq g0 k0 τ a b
  · rw [← hfit a b c]
    exact Equiv.sum_comp σ (fun j => Vfit g0 k0 τ c j * (xfit g0 k0 τ j a + yfit g0 k0 τ j b) ^ 2)

/-! ### Savings from the divisors `3`, `5`, `7` -/

/-- A divisor `d ∣ p` with a constant-unit fit of width `2d − 2` (one below Fourier) saves one unit
at `p`. -/
lemma fitsConst_save_one {p d : ℕ} (hp : Odd p) (hd : d ∣ p) (hd2 : 2 ≤ d)
    (hf : FitsConst d (2 * d - 3)) : FitsConst p (2 * p - 2 - 1) := by
  have hdp : d ≤ p := Nat.le_of_dvd hp.pos hd
  have h := fitsConst_of_dvd hp hd (by omega) hf
  rwa [show 2 * d - 3 + 2 * (p - d) = 2 * p - 2 - 1 by omega] at h

/-- Two coprime divisors of `p`, each saving one unit, save two units at `p` (they share the
constant unit). -/
lemma fitsConst_save_two {p d₁ d₂ : ℕ} (hp : Odd p) (hd₁ : d₁ ∣ p) (hd₂ : d₂ ∣ p)
    (hcop : Nat.Coprime d₁ d₂) (h₁ : 2 ≤ d₁) (h₂ : 2 ≤ d₂)
    (hf₁ : FitsConst d₁ (2 * d₁ - 3)) (hf₂ : FitsConst d₂ (2 * d₂ - 3)) :
    FitsConst p (2 * p - 2 - 2) :=
  fitsConst_saving_add (s₁ := 1) (s₂ := 1) hp hd₁ hd₂ hcop (by omega) (by omega) (by omega)
    (by omega) (by rwa [show 2 * d₁ - 2 - 1 = 2 * d₁ - 3 by omega])
    (by rwa [show 2 * d₂ - 2 - 1 = 2 * d₂ - 3 by omega])

/-- If `3`, `5` and `7` all divide `p`, three units are saved: first `3` and `5` combine at
`p = 15`, then `15` and `7` at `p` (as in Seinari's `fits_105_of_fitsConst_seven`). -/
lemma fitsConst_save_three {p : ℕ} (hp : Odd p) (h3 : 3 ∣ p) (h5 : 5 ∣ p) (h7 : 7 ∣ p) :
    FitsConst p (2 * p - 2 - 3) := by
  have hf15 : FitsConst 15 (2 * 15 - 2 - 2) :=
    fitsConst_save_two ⟨7, rfl⟩ (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      fitsConst_three fitsConst_five
  have h15 : 15 ∣ p := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
  exact fitsConst_saving_add (s₁ := 2) (s₂ := 1) hp h15 h7 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf15 fitsConst_seven

/-- `savings p ≤ 3`. -/
lemma savings_le (p : ℕ) : savings p ≤ 3 := by
  unfold savings
  split_ifs <;> omega

/-- The constant-unit form of the upper bound: width `2p − 1 − savings p`, one unit of which is the
shared constant. Eight cases, by which of `3`, `5`, `7` divide `p`. -/
theorem fitsConst_upper (p : ℕ) (hodd : Odd p) : FitsConst p (2 * p - 2 - savings p) := by
  have f3 : FitsConst 3 (2 * 3 - 3) := fitsConst_three
  have f5 : FitsConst 5 (2 * 5 - 3) := fitsConst_five
  have f7 : FitsConst 7 (2 * 7 - 3) := fitsConst_seven
  unfold savings
  by_cases h3 : 3 ∣ p <;> by_cases h5 : 5 ∣ p <;> by_cases h7 : 7 ∣ p <;>
    simp only [h3, h5, h7, ite_true, ite_false, Nat.reduceAdd, Nat.sub_zero]
  · exact fitsConst_save_three hodd h3 h5 h7
  · exact fitsConst_save_two hodd h3 h5 (by decide) (by norm_num) (by norm_num) f3 f5
  · exact fitsConst_save_two hodd h3 h7 (by decide) (by norm_num) (by norm_num) f3 f7
  · exact fitsConst_save_one hodd h3 (by norm_num) f3
  · exact fitsConst_save_two hodd h5 h7 (by decide) (by norm_num) (by norm_num) f5 f7
  · exact fitsConst_save_one hodd h5 (by norm_num) f5
  · exact fitsConst_save_one hodd h7 (by norm_num) f7
  · exact fitsConst_fourier hodd

theorem width_upper (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) :
    ∃ (x y : Fin (2 * p - 1 - savings p) → ZMod p → ℝ)
      (V : ZMod p → Fin (2 * p - 1 - savings p) → ℝ),
      IsExactFitP p (2 * p - 1 - savings p) x y V := by
  have h := fits_of_fitsConst (fitsConst_upper p hodd)
  rw [show 2 * p - 2 - savings p + 1 = 2 * p - 1 - savings p by have := savings_le p; omega] at h
  exact (fits_iff_exists_isExactFitP p _).mp h

end O62Width
