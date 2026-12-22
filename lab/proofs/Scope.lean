import Sharp
import Characters

/-!
A short interface to the verified results at modulus five.

The definitions below use the actual real network equation and complex
group characters. They can be read without the development's choice of
Fourier basis, normalization, or internal notation for rows.
-/
namespace PhaseAudit

def Exact {n : ℕ} (u v : Fin 5 → Fin n → ℝ) (W : Fin n → Fin 5 → ℝ) : Prop :=
  ∀ a b c : Fin 5, ∑ j, W j c * (u a j + v b j)^2 = if a+b = c then 1 else 0

def Active {n : ℕ} (u v : Fin 5 → Fin n → ℝ) (W : Fin n → Fin 5 → ℝ) (j : Fin n) : Prop :=
  ∃ a b c, W j c * (u a j + v b j)^2 ≠ 0

def Pure (table : Fin 5 → ℝ) : Prop :=
  ∃ χ : Fin 5 → ℂ, χ 0 = 1 ∧ (∀ a b, χ (a+b) = χ a * χ b) ∧
    ∃ t x y : ℝ, ∀ a, table a = t + x * (χ a).re + y * (χ a).im

noncomputable def mixedCount {n : ℕ} (u v : Fin 5 → Fin n → ℝ)
    (W : Fin n → Fin 5 → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => Active u v W j ∧
    ¬ Pure (fun a => u a j) ∧ ¬ Pure (fun b => v b j))).card

/-- Full real network with arbitrary input tables and no free bias. -/
theorem width (n : ℕ) :
    (∃ (u v : Fin 5 → Fin n → ℝ) (W : Fin n → Fin 5 → ℝ), Exact u v W) ↔ 8 ≤ n :=
  Lower.minimum n

/-- It suffices to restrict one input to force width nine. At nine even
the other side can be pure, with no common mixed neurons. -/
theorem pure_width :
    (∀ n : ℕ, ∀ (u v : Fin 5 → Fin n → ℝ) (W : Fin n → Fin 5 → ℝ), Exact u v W →
      (∀ j, Active u v W j → Pure (fun a => u a j)) → 9 ≤ n) ∧
    (∃ (u v : Fin 5 → Fin 9 → ℝ) (W : Fin 9 → Fin 5 → ℝ), Exact u v W ∧
      (∀ j, Pure (fun a => u a j) ∧ Pure (fun b => v b j)) ∧ mixedCount u v W = 0) := by
  constructor
  · intro n u v W hf hp
    exact Sides.lower u v W hf fun j hj => (Sides.pure_iff_character _).mpr (hp j hj)
  · obtain ⟨u,v,W,hf,hs⟩ := Sides.nine
    have hp (j) : Pure (fun a => u a j) ∧ Pure (fun b => v b j) := by
      obtain ⟨k,hu,hv⟩ := hs j
      exact ⟨(Sides.pure_iff_character _).mp ⟨k,hu⟩,(Sides.pure_iff_character _).mp ⟨k,hv⟩⟩
    refine ⟨u,v,W,hf,hp,?_⟩
    simp only [mixedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    exact h.2.1 (hp j).1

private lemma agrees (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ) :
    mixedCount u v W = (Sharp.mixedSet u v W).card := by
  classical
  unfold mixedCount Sharp.mixedSet
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Overlap.Common, Sides.pure_iff_character, Active, Pure, Sides.Active]

/-- At least three active neurons each mix both input tables. The
lower bound is attained by a single explicit choice of the weights. -/
theorem sharp :
    (∀ (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ), Exact u v W → 3 ≤ mixedCount u v W) ∧
    (∃ (u v : Fin 5 → Fin 8 → ℝ) (W : Fin 8 → Fin 5 → ℝ), Exact u v W ∧ mixedCount u v W = 3) := by
  constructor
  · intro u v W h
    rw [agrees]
    exact Sharp.count_lower u v W h
  · exact ⟨WidthFive.left,WidthFive.right,WidthFive.weight,Sharp.count_witness.1,
      (agrees _ _ _).trans Sharp.count_witness.2⟩

#print axioms width
#print axioms pure_width
#print axioms sharp
end PhaseAudit
