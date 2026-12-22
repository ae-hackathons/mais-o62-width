/-
# MAIS-O62 at `p = 7`: an exact width-12 fit, so `H_min(7) ≤ 12`

MAIS-O62 asks for the least width `H` at which the quadratic network `f(a, b) = ∑ⱼ Vⱼ (xⱼ(a) + yⱼ(b))²`
computes addition mod `p` exactly. This module proves that width 12 is attained at `p = 7`
(`exists_exact_fit_width12`). With `Philos.MAIS.O62Hmin7.Hmin_seven_ge_twelve` this gives `H_min(7) = 12`
(`Philos.MAIS.O62Width12Optimal`).

**The fit** (from the exact certificate `experiments/mais-o62-exact-2026-10-12/exact12/cert_p7_H12.json`).
All entries lie in the degree-84 field `K = ℚ(g₀, k₀)`, where `g₀` is a root of
`mG = g¹² - 12g¹⁰ + 53g⁸ - 104g⁶ + 86g⁴ - 24g² + 1` and `k₀` a root of `pK = k⁷ - 28k⁵ + 224k³ - 448k + 248`.
* Seven units are explicit: `xⱼ(a), yⱼ(b), Vⱼ(c) ∈ K` (`exx`, `exy`, `exV`).
* Five more units sit at the five real roots `τᵢ` of a monic quintic over `ℚ(g₀)` (`qq`). The unit at `τ` has
  inputs `X_a(τ)`, `Y_b(τ)` and output weight `W_c(τ) / ∏_(j≠i) (τᵢ - τⱼ)`, where `X_a, Y_b, W_c` are
  quartics over `K` (`qX`, `qY`, `qW`). The denominator is `q'(τᵢ)`.

**The proof.**
* `O62Width12Sound.eqR_zero`: all 343 equations, rewritten in terms of the moments
  `εₖ = ∑ᵢ τᵢᵏ / ∏_(j≠i) (τᵢ - τⱼ)`, hold in `K` for every pair of roots `(g₀, k₀)`. This is checked by kernel
  reduction (`O62Width12Check*`) and read back through `O62.PackedPoly.check_sound`.
* `eps_eq`: `εₖ = E_k` for `k ≤ 12`. This uses Euler–Jacobi (`O62.EulerJacobi.sum_pow_div_prod_sub`, from
  Mathlib's `Lagrange.coeff_eq_sum`) for `k < 5`, and for `k ≥ 5` the moment recurrence from the quintic,
  matched by the checked recurrence of the `E_k`.
* `O62Width12Roots.exists_roots`: real `g₀, k₀` and five distinct real `τᵢ`, by the intermediate value theorem.
  The sign conditions are checked by kernel reduction in exact rational interval arithmetic.

Translation loss: none. `IsExactFitP 7 12` is the problem's `W₀(7, 12) ≠ ∅`.
-/
import Mathlib
import Philos.MAIS.O62LowerBound
import Philos.MAIS.O62.EulerJacobi
import Philos.MAIS.O62.PackedPoly
import Philos.MAIS.O62Width12Data
import Philos.MAIS.O62Width12Formula
import Philos.MAIS.O62Width12Sound
import Philos.MAIS.O62Width12Roots

namespace Philos.MAIS.O62Width12

open Finset
open MAIS.O62.LowerBound (IsExactFitP)
open Philos.MAIS.O62.PackedPoly Philos.MAIS.O62Width12Data Philos.MAIS.O62Width12Formula
open Philos.MAIS.O62Width12Sound Philos.MAIS.O62Width12Roots

section Fit

variable (g0 k0 : ℝ) (τ : Fin 5 → ℝ)

/-- `∏_(j≠i) (τᵢ - τⱼ)`, which is `q'(τᵢ)`. -/
noncomputable def Dq (i : Fin 5) : ℝ := ∏ j ∈ univ.erase i, (τ i - τ j)

/-- A quartic with data coefficients `T[a][0..4]`, evaluated at `t`. -/
noncomputable def polyAt (T : List (List (Q2 × ℕ))) (a : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ range 5, rv g0 k0 (ent T a r) * t ^ r

/-- Input table `x`: seven explicit units, then the five quintet units. -/
noncomputable def xfit : Fin 12 → ZMod 7 → ℝ :=
  Fin.append (fun (j : Fin 7) (a : ZMod 7) => rv g0 k0 (ent exx j a.val))
    (fun (i : Fin 5) (a : ZMod 7) => polyAt g0 k0 qX a.val (τ i))

/-- Input table `y`. -/
noncomputable def yfit : Fin 12 → ZMod 7 → ℝ :=
  Fin.append (fun (j : Fin 7) (b : ZMod 7) => rv g0 k0 (ent exy j b.val))
    (fun (i : Fin 5) (b : ZMod 7) => polyAt g0 k0 qY b.val (τ i))

/-- Output weights `V`. -/
noncomputable def Vfit : ZMod 7 → Fin 12 → ℝ := fun c =>
  Fin.append (fun (j : Fin 7) => rv g0 k0 (ent exV j c.val))
    (fun (i : Fin 5) => polyAt g0 k0 qW c.val (τ i) / Dq τ i)

end Fit

section Moments

variable {g0 k0 : ℝ} {τ : Fin 5 → ℝ}

lemma hornerR_qcoefs (t : ℝ) :
    hornerR t (qcoefs g0 k0) = t ^ 5 + ∑ m ∈ range 5, rv g0 k0 (ent1 qq m) * t ^ m := by
  have e : qcoefs g0 k0 = [rv g0 k0 (ent1 qq 0), rv g0 k0 (ent1 qq 1), rv g0 k0 (ent1 qq 2),
      rv g0 k0 (ent1 qq 3), rv g0 k0 (ent1 qq 4), 1] := rfl
  rw [e]
  simp only [hornerR, sum_range_succ, sum_range_zero]
  ring

/-- **The moments are the `E_k`.** For `k ≤ 12`, `∑ᵢ τᵢᵏ / ∏_(j≠i) (τᵢ - τⱼ) = E_k`. -/
theorem eps_eq (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) (hτ : StrictMono τ)
    (hroot : ∀ i, hornerR (τ i) (qcoefs g0 k0) = 0) :
    ∀ k ≤ 12, ∑ i, τ i ^ k / Dq τ i = rv g0 k0 (ent1 qE k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk12
    rcases lt_or_ge k 5 with h5 | h5
    · have hEJ := Philos.MAIS.O62.EulerJacobi.sum_pow_div_prod_sub τ hτ.injective h5
      simp only [Dq]
      rw [hEJ]
      obtain ⟨e0, e1, e2, e3, e4⟩ := rv_E_low (g0 := g0) (k0 := k0)
      interval_cases k <;> simp [e0, e1, e2, e3, e4]
    · have hrec := Philos.MAIS.O62.EulerJacobi.moment_recurrence τ (Dq τ)
        (fun m => rv g0 k0 (ent1 qq m)) (fun i => by rw [← hornerR_qcoefs]; exact hroot i) h5
      rw [hrec]
      have hE := eqE_zero hg hk h5 hk12
      have hsum : ∑ m ∈ range 5, rv g0 k0 (ent1 qq m) * ∑ i, τ i ^ (k - 5 + m) / Dq τ i =
          ∑ m ∈ range 5, rv g0 k0 (ent1 qq m) * rv g0 k0 (ent1 qE (k - 5 + m)) := by
        refine sum_congr rfl (fun m hm => ?_)
        rw [ih (k - 5 + m) (by simp at hm; omega) (by simp at hm; omega)]
      rw [hsum]
      linarith

end Moments

section Equation

variable {g0 k0 : ℝ} {τ : Fin 5 → ℝ}

/-- The quintet's contribution to equation `(a, b, c)` is `∑ᵢ Wᵢ(c) Mᵢ(a, b)`. -/
lemma quintet_eq (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) (hτ : StrictMono τ)
    (hroot : ∀ i, hornerR (τ i) (qcoefs g0 k0) = 0) (a b c : ℕ) :
    ∑ i : Fin 5, polyAt g0 k0 qW c (τ i) / Dq τ i *
        (polyAt g0 k0 qX a (τ i) + polyAt g0 k0 qY b (τ i)) ^ 2 =
      ∑ w ∈ range 5, rv g0 k0 (ent qW c w) * rM g0 k0 a b w := by
  have heps := eps_eq hg hk hτ hroot
  have hL : ∀ t : ℝ, polyAt g0 k0 qX a t + polyAt g0 k0 qY b t = ∑ r ∈ range 5, rL g0 k0 a b r * t ^ r := by
    intro t
    simp only [polyAt, rL, ← sum_add_distrib, add_mul]
  -- expand each unit's term as a triple sum of monomials
  have hexp : ∀ i : Fin 5, polyAt g0 k0 qW c (τ i) / Dq τ i *
      (polyAt g0 k0 qX a (τ i) + polyAt g0 k0 qY b (τ i)) ^ 2 =
      ∑ w ∈ range 5, ∑ r ∈ range 5, ∑ s ∈ range 5,
        rv g0 k0 (ent qW c w) * rL g0 k0 a b r * rL g0 k0 a b s * (τ i ^ (w + r + s) / Dq τ i) := by
    intro i
    rw [hL, sq, polyAt, div_mul_eq_mul_div, sum_mul_sum, sum_mul_sum, sum_div]
    refine sum_congr rfl (fun w _ => ?_)
    rw [sum_div]
    refine sum_congr rfl (fun r _ => ?_)
    rw [mul_sum, sum_div]
    refine sum_congr rfl (fun s _ => ?_)
    rw [pow_add, pow_add]; ring
  rw [sum_congr rfl (fun i _ => hexp i)]
  -- swap the unit sum inside, and replace the moments by the `E_k`
  rw [sum_comm]
  refine sum_congr rfl (fun w hw => ?_)
  rw [sum_comm]
  unfold rM rI
  rw [mul_sum]
  refine sum_congr rfl (fun r hr => ?_)
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl (fun s hs => ?_)
  rw [← mul_sum, heps (w + r + s) (by simp at hw hr hs; omega)]
  ring_nf

/-- **The fit.** At roots `g₀, k₀` and five distinct real roots `τᵢ` of the quintic, the twelve units above
compute addition mod 7 exactly. -/
theorem fit_of_roots (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) (hτ : StrictMono τ)
    (hroot : ∀ i, hornerR (τ i) (qcoefs g0 k0) = 0) :
    IsExactFitP 7 12 (xfit g0 k0 τ) (yfit g0 k0 τ) (Vfit g0 k0 τ) := by
  intro a b c
  have hR := eqR_zero hg hk (a := a.val) (b := b.val) (c := c.val) (ZMod.val_lt a) (ZMod.val_lt b)
    (ZMod.val_lt c)
  have hsplit : ∑ j : Fin 12, Vfit g0 k0 τ c j * (xfit g0 k0 τ j a + yfit g0 k0 τ j b) ^ 2 =
      ∑ j : Fin 7, rv g0 k0 (ent exV j c.val) *
          (rv g0 k0 (ent exx j a.val) + rv g0 k0 (ent exy j b.val)) ^ 2 +
        ∑ i : Fin 5, polyAt g0 k0 qW c.val (τ i) / Dq τ i *
          (polyAt g0 k0 qX a.val (τ i) + polyAt g0 k0 qY b.val (τ i)) ^ 2 := by
    refine (Fin.sum_univ_add (fun j : Fin (7 + 5) =>
      Vfit g0 k0 τ c j * (xfit g0 k0 τ j a + yfit g0 k0 τ j b) ^ 2)).trans ?_
    simp [xfit, yfit, Vfit]
  rw [hsplit, quintet_eq hg hk hτ hroot]
  have hexpl : ∑ j : Fin 7, rv g0 k0 (ent exV j c.val) *
      (rv g0 k0 (ent exx j a.val) + rv g0 k0 (ent exy j b.val)) ^ 2 =
      ∑ j ∈ range 7, rv g0 k0 (ent exV j c.val) * rSq g0 k0 a.val b.val j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => rv g0 k0 (ent exV j c.val) *
      (rv g0 k0 (ent exx j a.val) + rv g0 k0 (ent exy j b.val)) ^ 2) 7]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [rSq, sq]
  rw [hexpl]
  have hdelta : ((delta a.val b.val c.val : ℤ) : ℝ) = if a + b = c then 1 else 0 := by
    have : (a + b = c) ↔ (a.val + b.val) % 7 = c.val := by
      rw [← ZMod.val_add, ZMod.val_injective 7 |>.eq_iff]
    unfold delta
    by_cases h : a + b = c
    · rw [ite_eq_left (this.mp h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (this.mpr h')), ite_eq_right h]; simp
  rw [← hdelta]
  unfold eqR at hR
  push_cast at hR
  linarith

end Equation

/-- **An exact width-12 fit of addition mod 7.** -/
theorem exists_exact_fit_width12 :
    ∃ (x y : Fin 12 → ZMod 7 → ℝ) (V : ZMod 7 → Fin 12 → ℝ), IsExactFitP 7 12 x y V := by
  obtain ⟨g0, k0, hg, hk, τ, hτ, hroot⟩ := exists_roots
  exact ⟨_, _, _, fit_of_roots hg hk hτ hroot⟩

/-- **`H_min(7) ≤ 12`.** -/
theorem Hmin_seven_le_twelve :
    ∃ H ≤ 12, ∃ (x y : Fin H → ZMod 7 → ℝ) (V : ZMod 7 → Fin H → ℝ), IsExactFitP 7 H x y V :=
  ⟨12, le_rfl, exists_exact_fit_width12⟩

end Philos.MAIS.O62Width12
