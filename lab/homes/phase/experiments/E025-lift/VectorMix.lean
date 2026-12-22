import VectorCircuit

/-! Count simultaneous mixers by testing the actual pulled-back
tables against all normalized complex characters of the vector group. -/
noncomputable section
namespace VectorFive

def Pure {G : Type} [Add G] [Zero G] (f : G → ℝ) : Prop :=
  ∃ χ : G → ℂ, χ 0 = 1 ∧ (∀ x y, χ (x+y) = χ x * χ y) ∧
    ∃ t u v : ℝ, ∀ x, f x = t + u * (χ x).re + v * (χ x).im

variable {r : ℕ} {D : Type} [Fintype D]

private theorem pull {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (p : A →+ B) {f : B → ℝ} (hf : Pure f) : Pure (fun x => f (p x)) := by
  obtain ⟨χ,h0,ha,t,u,v,he⟩ := hf
  refine ⟨fun x => χ (p x), ?_, ?_, t, u, v, fun x => he _⟩
  · simp only [map_zero, h0]
  · intro x y
    simp only [map_add, ha]

theorem purity (l : Form r) (f : R → ℝ) :
    Pure (fun x => f (l.p x)) ↔ Sides.Pure f := by
  rw [Sides.pure_iff_character]
  change Pure _ ↔ Pure f
  constructor
  · intro h
    have hh := pull l.back h
    simp only [l.split] at hh
    exact hh
  · exact pull l.p

def Mixer {I : Type} (u v : V r → I → ℝ) (W : I → V r → ℝ) (j : I) : Prop :=
  (∃ a b c, W j c * (u a j + v b j)^2 ≠ 0) ∧
    ¬ Pure (fun a => u a j) ∧ ¬ Pure (fun b => v b j)

def mixedCount {I : Type} [Fintype I] (u v : V r → I → ℝ) (W : I → V r → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (Mixer u v W)).card

namespace Grid

theorem active (g : Grid r D) (d : D) (j : Fin 7) :
    (∃ a b c, g.term a b c (some (d,j)) ≠ 0) ↔
      Sides.Active WidthFive.left WidthFive.right WidthFive.weight j.succ := by
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  have hn : (5 : ℝ)^r ≠ 0 := pow_ne_zero _ h5
  have he (a b c : V r) :
      g.term a b c (some (d,j)) ≠ 0 ↔
      WidthFive.weight j.succ ((g.form d).p c) *
        (WidthFive.left ((g.form d).p a) j.succ +
         WidthFive.right ((g.form d).p b) j.succ)^2 ≠ 0 := by
    simp only [term, W, coeff, u, v, ne_eq, mul_eq_zero, div_eq_zero_iff, h5, hn,
      or_false, false_or]
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨_,_,_,(he a b c).mp h⟩
  · rintro ⟨a,b,c,h⟩
    refine ⟨(g.form d).back a,(g.form d).back b,(g.form d).back c,(he _ _ _).mpr ?_⟩
    simpa only [(g.form d).split] using h

theorem which (g : Grid r D) (d : D) (j : Fin 7) :
    Mixer g.u g.v g.W (some (d,j)) ↔ j.succ = 5 ∨ j.succ = 6 ∨ j.succ = 7 := by
  rw [← Overlap.witness_three.2, Mixer, Overlap.Common]
  refine and_congr (g.active d j) (and_congr (not_congr ?_) (not_congr ?_))
  · exact purity (g.form d) (fun x => WidthFive.left x j.succ)
  · exact purity (g.form d) (fun x => WidthFive.right x j.succ)

private theorem constant (g : Grid r D) : ¬ Mixer g.u g.v g.W none := by
  intro h
  apply h.2.1
  exact ⟨fun _ => 1, rfl, fun _ _ => by simp, 1, 0, 0, fun _ => by simp [u]⟩

theorem count_mix (g : Grid r D) : mixedCount g.u g.v g.W = 3 * ((5^r - 1) / 4) := by
  classical
  unfold mixedCount
  rw [Finset.card_filter, Fintype.sum_option, Fintype.sum_prod_type]
  have h (d : D) : (∑ j : Fin 7, if Mixer g.u g.v g.W (some (d,j)) then 1 else 0 : ℕ) = 3 := by
    simp only [g.which]
    decide
  simp only [ite_eq_right g.constant, zero_add, h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← g.size]
  omega

#print axioms which
#print axioms count_mix
end Grid
end VectorFive
