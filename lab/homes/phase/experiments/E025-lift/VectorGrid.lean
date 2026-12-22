import CountWitness
import Characters

/-! An incidence identity for vectors over the five-element field.
Every projection has an additive section. The induction starts with
no projections when there are no coordinates. -/
noncomputable section
namespace VectorFive

abbrev R := Fin 5
abbrev V (r : ℕ) := Fin r → R

structure Form (r : ℕ) where
  p : V r →+ R
  back : R →+ V r
  split : ∀ x, p (back x) = x

variable {r : ℕ}

def headForm (r : ℕ) : Form (r+1) where
  p := { toFun := fun z => z 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
  back := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  split := fun _ => rfl

def rest (z : V (r+1)) : V r := fun i => z i.succ

def extend (f : Form r) (a : R) : Form (r+1) where
  p := {
    toFun := fun z => f.p (rest z) + a * z 0
    map_zero' := by simp [show rest (0 : V (r+1)) = 0 from rfl]
    map_add' := by
      intro x y
      rw [show rest (x+y) = rest x + rest y from rfl, map_add, Pi.add_apply, mul_add]
      exact add_add_add_comm _ _ _ _ }
  back := {
    toFun := fun x => Fin.cons 0 (f.back x)
    map_zero' := by
      funext i
      cases i using Fin.cases <;> simp
    map_add' := by
      intro x y
      funext i
      cases i using Fin.cases <;> simp }
  split := by
    intro x
    change f.p (rest (Fin.cons 0 (f.back x))) + a * (Fin.cons (α := fun _ => R) 0 (f.back x) 0) = x
    have he : rest (Fin.cons 0 (f.back x)) = f.back x := by
      funext i
      simp [rest]
    rw [he, f.split]
    simp

def score (x : R) : ℝ := 5 * (if x = 0 then 1 else 0) - 1

private theorem slope_sum (x t : R) :
    ∑ a : R, score (x + a * t) = if t = 0 then 5 * score x else 0 := by
  by_cases h : t = 0
  · simp [h, R]
  rw [ite_eq_right h]
  have cancel : ∀ d a b : R, d ≠ 0 → a*d = b*d → a = b := by decide
  have inj : Function.Injective (fun a : R => x + a*t) :=
    fun a b he => cancel t a b h (add_left_cancel he)
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  rw [Fintype.sum_equiv e (fun a => score (x + a*t)) score (fun _ => rfl)]
  norm_num [score, Finset.sum_sub_distrib, R]

structure Grid (r : ℕ) (D : Type) [Fintype D] where
  form : D → Form r
  size : 1 + 4 * Fintype.card D = 5^r
  count : ∀ z : V r, 1 + ∑ d : D, score ((form d).p z) =
    if z = 0 then (5 : ℝ)^r else 0

variable {D : Type} [Fintype D]

def Grid.grow (g : Grid r D) : Grid (r+1) (Option (D × R)) where
  form
    | none => headForm r
    | some (d,a) => extend (g.form d) a
  size := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_succ, ← g.size]
    ring
  count := by
    intro z
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    change 1 + (score (z 0) + ∑ d : D, ∑ a : R,
      score ((g.form d).p (rest z) + a * z 0)) = _
    simp only [slope_sum]
    by_cases h : z 0 = 0
    · have hz : z = 0 ↔ rest z = 0 := by
        constructor
        · rintro rfl
          rfl
        · intro hr
          funext i
          cases i using Fin.cases
          · exact h
          · exact congrFun hr _
      simp only [ite_eq_left h, ← Finset.mul_sum, hz]
      have hc := g.count (rest z)
      rw [show score (z 0) = 4 by norm_num [score, h]]
      split <;> rename_i he
      · rw [ite_eq_left he] at hc
        rw [pow_succ]
        linear_combination 5 * hc
      · rw [ite_eq_right he] at hc
        linear_combination 5 * hc
    · have hz : z ≠ 0 := fun he => h (congrFun he 0)
      simp [score, h, hz]

theorem grids (r : ℕ) : ∃ (D : Type) (_ : Fintype D), Nonempty (Grid r D) := by
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, ⟨⟨Empty.elim, by simp, ?_⟩⟩⟩
    intro z
    have hz : z = 0 := funext fun i => Fin.elim0 i
    simp [hz]
  | succ r ih =>
    obtain ⟨D, inst, ⟨g⟩⟩ := ih
    exact ⟨Option (D × R), inferInstance, ⟨g.grow⟩⟩

#print axioms grids
end VectorFive
