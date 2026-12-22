import Minimum
import SideFourier
import SideRank
import Nine

/-!
At width eight the left and right table families each have to mix
frequencies. The two indices are quantified separately.
-/
namespace Sides

def Active {n : ℕ} (u v : Fin 5 → Fin n → ℝ) (V : Fin n → Fin 5 → ℝ) (j : Fin n) : Prop :=
  ∃ a b c, V j c * (u a j + v b j)^2 ≠ 0

variable {u v : Fin 5 → Fin 8 → ℝ} {V : Fin 8 → Fin 5 → ℝ}

/-- Any inactive unit could be removed, contradicting the unrestricted
lower bound. In particular, no inactive neuron can witness mixing here. -/
theorem all_active (h : Fits u v V) (j : Fin 8) : Active u v V j := by
  by_contra hn
  apply Lower.no_seven
  refine ⟨fun a i => u a (j.succAbove i), fun b i => v b (j.succAbove i),
    fun i => V (j.succAbove i), fun a b c => ?_⟩
  have hz : V j c * (u a j + v b j)^2 = 0 := by
    by_contra he
    exact hn ⟨a,b,c,he⟩
  have hh := h a b c
  rw [Fin.sum_univ_succAbove _ j, hz, zero_add] at hh
  exact hh

theorem needs_left (h : Fits u v V) : ∃ j, ¬ Pure (fun a => u a j) := by
  by_contra! hp
  obtain ⟨W,B,E,he⟩ := equations u v V h hp
  exact no_blocks he

theorem both_sides (u v : Fin 5 → Fin 8 → ℝ) (V : Fin 8 → Fin 5 → ℝ)
    (h : ∀ a b c : Fin 5, ∑ j, V j c * (u a j + v b j)^2 = if a+b = c then 1 else 0) :
    (∃ j, Active u v V j ∧ ¬ Pure (fun a => u a j)) ∧
    (∃ j, Active u v V j ∧ ¬ Pure (fun b => v b j)) := by
  have swap : Fits v u V := by
    intro a b c
    rw [add_comm a b, ← h b a c]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (v a i)]
  obtain ⟨i,hi⟩ := needs_left (u := u) (v := v) (V := V) h
  obtain ⟨j,hj⟩ := needs_left swap
  exact ⟨⟨i,all_active (u := u) (v := v) (V := V) h i,hi⟩,
    ⟨j,all_active (u := u) (v := v) (V := V) h j,hj⟩⟩

/-- Requiring pure left tables on active units costs at least nine,
even if the right tables have no frequency restrictions. -/
theorem lower {n : ℕ} (u v : Fin 5 → Fin n → ℝ) (V : Fin n → Fin 5 → ℝ)
    (h : Fits u v V) (hp : ∀ j, Active u v V j → Pure (fun a => u a j)) : 9 ≤ n := by
  have le : 8 ≤ n := (Lower.minimum n).mp ⟨u,v,V,h⟩
  by_contra hn
  have he : n = 8 := by omega
  subst n
  obtain ⟨j,hj,hx⟩ := (both_sides u v V h).1
  exact hx (hp j hj)

/-- The upper witness uses a shared pair for each neuron's two tables,
so the same minimum applies to the stricter common-frequency definition. -/
theorem pure_minimum :
    (∃ (u v : Fin 5 → Fin 9 → ℝ) (V : Fin 9 → Fin 5 → ℝ), Fits u v V ∧
      ∀ j, ∃ k, PureAt k (fun i => u i j) ∧ PureAt k (fun i => v i j)) ∧
    (∀ n : ℕ, ∀ (u v : Fin 5 → Fin n → ℝ) (V : Fin n → Fin 5 → ℝ), Fits u v V →
      (∀ j, Active u v V j → Pure (fun i => u i j)) → 9 ≤ n) :=
  ⟨nine, fun _ => lower⟩

#print axioms both_sides
#print axioms pure_minimum
end Sides
