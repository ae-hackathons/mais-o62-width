/-
# MAIS-O62 at `p = 7`: the kernel checks, read back as real identities

Fix real numbers `g₀, k₀` with `mG(g₀) = 0` and `pK(k₀) = 0`. Every data entry `(c, d)` then stands for the
real number `rv (c, d) = c(g₀, k₀) / d`. The kernel checks of `O62Width12Check*` say that the runtime element of
each equation passes `check`; by `check_sound` (and `Rep` for every operation used) this gives the real
identities

* `eqR_zero`: `∑ⱼ Vⱼ(c) (xⱼ(a) + yⱼ(b))² + ∑ᵢ Wᵢ(c) Mᵢ(a, b) = [a + b ≡ c]` for `a, b, c < 7`,
  with `Mᵢ = ∑ᵣ Lᵣ ∑ₛ Lₛ E_(i+r+s)`, `Lᵣ = Xᵣ(a) + Yᵣ(b)`;
* `eqE_zero`: `E_k + ∑ᵢ qᵢ E_(k-5+i) = 0` for `5 ≤ k ≤ 12`.

These hold for *every* pair of roots: nothing here depends on which real roots are chosen.
-/
import Mathlib
import Philos.MAIS.O62.PackedPoly
import Philos.MAIS.O62Width12Data
import Philos.MAIS.O62Width12Formula
import Philos.MAIS.O62Width12Check0
import Philos.MAIS.O62Width12Check1
import Philos.MAIS.O62Width12Check2
import Philos.MAIS.O62Width12Check3
import Philos.MAIS.O62Width12Check4
import Philos.MAIS.O62Width12Check5
import Philos.MAIS.O62Width12Check6
import Philos.MAIS.O62Width12CheckE

namespace Philos.MAIS.O62Width12Sound

open Philos.MAIS.O62.PackedPoly Philos.MAIS.O62Width12Data Philos.MAIS.O62Width12Formula
open Finset

/-- Entry `[i][j]` of a data table (`([], 1)`, i.e. `0`, out of range). -/
def ent (T : List (List (Q2 × ℕ))) (i j : ℕ) : Q2 × ℕ := (T.getD i []).getD j ([], 1)

/-- Entry `[i]` of a data list. -/
def ent1 (T : List (Q2 × ℕ)) (i : ℕ) : Q2 × ℕ := T.getD i ([], 1)

section Real

variable (g0 k0 : ℝ)

/-- The real number a data entry stands for. -/
noncomputable def rv (d : Q2 × ℕ) : ℝ := realVal g0 k0 d.1 d.2

/-- `Lᵣ = Xᵣ(a) + Yᵣ(b)`. -/
noncomputable def rL (a b r : ℕ) : ℝ := rv g0 k0 (ent qX a r) + rv g0 k0 (ent qY b r)

/-- `I_m = ∑ₛ Lₛ E_(m+s)`. -/
noncomputable def rI (a b m : ℕ) : ℝ := ∑ s ∈ range 5, rL g0 k0 a b s * rv g0 k0 (ent1 qE (m + s))

/-- `Mᵢ = ∑ᵣ Lᵣ I_(i+r)`. -/
noncomputable def rM (a b i : ℕ) : ℝ := ∑ r ∈ range 5, rL g0 k0 a b r * rI g0 k0 a b (i + r)

/-- `(xⱼ(a) + yⱼ(b))²`, as a product. -/
noncomputable def rSq (a b j : ℕ) : ℝ :=
  (rv g0 k0 (ent exx j a) + rv g0 k0 (ent exy j b)) * (rv g0 k0 (ent exx j a) + rv g0 k0 (ent exy j b))

/-- The real value of equation `(a, b, c)` minus its right-hand side. -/
noncomputable def eqR (a b c : ℕ) : ℝ :=
  ((∑ j ∈ range 7, rv g0 k0 (ent exV j c) * rSq g0 k0 a b j) +
    ∑ i ∈ range 5, rv g0 k0 (ent qW c i) * rM g0 k0 a b i) + ((-delta a b c : ℤ) : ℝ)

end Real

section RepData

variable {g0 k0 : ℝ}

lemma rv_nil : rv g0 k0 ([], 1) = 0 := by simp [rv, realVal]

lemma getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma rep_gE_map (T : List (Q2 × ℕ)) (j : ℕ) :
    Rep XP YP g0 k0 (gE (T.map el) j) (rv g0 k0 (T.getD j ([], 1))) := by
  unfold gE
  rcases lt_or_ge j T.length with hj | hj
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
    simpa [el, rv] using rep_ofData (X := XP) (Y := YP) (g0 := g0) (k0 := k0) T[j].1 T[j].2
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj, rv_nil]
    exact rep_ofInt 0 |>.imp id (fun h => by simpa using h)

lemma rep_gEE (T : List (List (Q2 × ℕ))) (i j : ℕ) :
    Rep XP YP g0 k0 (gEE (elT T) i j) (rv g0 k0 (ent T i j)) := by
  unfold gEE elT ent
  have : (T.map (fun r : List (Q2 × ℕ) => r.map el)).getD i [] = (T.getD i []).map el := by
    simpa using List.getD_map (f := fun r : List (Q2 × ℕ) => r.map el) (l := T) (n := i) (d := [])
  rw [this]
  exact rep_gE_map _ j

lemma rep_gE_E (k : ℕ) : Rep XP YP g0 k0 (gE (qE.map el) k) (rv g0 k0 (ent1 qE k)) :=
  rep_gE_map qE k

lemma rep_gE_q (k : ℕ) : Rep XP YP g0 k0 (gE (qq.map el) k) (rv g0 k0 (ent1 qq k)) :=
  rep_gE_map qq k

end RepData

section RepFormula

variable {g0 k0 : ℝ}

lemma rep_L (a b r : ℕ) (hr : r < 5) :
    Rep XP YP g0 k0 (gE (Llist (elT qX) (elT qY) a b) r) (rL g0 k0 a b r) := by
  unfold gE Llist
  rw [getD_map_range _ _ _ _ hr]
  exact rep_add (rep_gEE _ _ _) (rep_gEE _ _ _)

lemma rep_I (a b m : ℕ) (hm : m < 9) :
    Rep XP YP g0 k0 (gE (Ilist (Llist (elT qX) (elT qY) a b) (qE.map el)) m) (rI g0 k0 a b m) := by
  unfold gE Ilist
  rw [getD_map_range _ _ _ _ hm]
  exact rep_sumF 5 (fun s hs => rep_mul (rep_L a b s hs) (rep_gE_E _))

lemma rep_M (a b i : ℕ) (hi : i < 5) :
    Rep XP YP g0 k0 (gE (Mlist (Llist (elT qX) (elT qY) a b)
      (Ilist (Llist (elT qX) (elT qY) a b) (qE.map el))) i) (rM g0 k0 a b i) := by
  unfold gE Mlist
  rw [getD_map_range _ _ _ _ hi]
  exact rep_sumF 5 (fun r hr => rep_mul (rep_L a b r hr) (rep_I a b (i + r) (by omega)))

lemma rep_Sq (a b j : ℕ) (hj : j < 7) :
    Rep XP YP g0 k0 (gE (Sqlist (elT exx) (elT exy) a b) j) (rSq g0 k0 a b j) := by
  unfold gE Sqlist
  rw [getD_map_range _ _ _ _ hj]
  exact rep_mul (rep_add (rep_gEE _ _ _) (rep_gEE _ _ _)) (rep_add (rep_gEE _ _ _) (rep_gEE _ _ _))

/-- The runtime element of equation `(a, b, c)` represents `eqR a b c`. -/
lemma rep_eqC (a b c : ℕ) :
    Rep XP YP g0 k0
      (eqC (elT exV) (elT qW) (Sqlist (elT exx) (elT exy) a b)
        (Mlist (Llist (elT qX) (elT qY) a b) (Ilist (Llist (elT qX) (elT qY) a b) (qE.map el))) a b c)
      (eqR g0 k0 a b c) := by
  unfold eqC eqR
  refine rep_add (rep_add ?_ ?_) (rep_ofInt _)
  · exact rep_sumF 7 (fun j hj => rep_mul (rep_gEE _ _ _) (rep_Sq a b j hj))
  · exact rep_sumF 5 (fun i hi => rep_mul (rep_gEE _ _ _) (rep_M a b i hi))

/-- The runtime element of the recurrence at `k` represents `E_k + ∑ᵢ qᵢ E_(k-5+i)`. -/
lemma rep_eqE (k : ℕ) :
    Rep XP YP g0 k0 (eqE (qq.map el) (qE.map el) k)
      (rv g0 k0 (ent1 qE k) + ∑ i ∈ range 5, rv g0 k0 (ent1 qq i) * rv g0 k0 (ent1 qE (k - 5 + i))) :=
  rep_add (rep_gE_E k) (rep_sumF 5 (fun i _ => rep_mul (rep_gE_q i) (rep_gE_E _)))

end RepFormula

section Soundness

lemma mG_monic : mG = mG.dropLast ++ [1] := by decide

lemma pK_monic : pK = pK.dropLast ++ [1] := by decide

/-- A runtime element that passes `chk` represents `0`. -/
lemma eq_zero_of_chk {g0 k0 : ℝ} (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) {e : El} {r : ℝ}
    (hrep : Rep XP YP g0 k0 e r) (hc : chk e = true) : r = 0 := by
  rw [chk_eq] at hc
  rw [YP_eq] at hrep
  exact check_sound mG_monic (by decide) pK_monic (by decide) hg hk hrep hc

lemma checkA_true (a : ℕ) (ha : a < 7) : checkA a = true := by
  interval_cases a
  exacts [checkA_0, checkA_1, checkA_2, checkA_3, checkA_4, checkA_5, checkA_6]

/-- **All 343 equations, as real identities**, at every pair of roots of `mG` and `pK`. -/
theorem eqR_zero {g0 k0 : ℝ} (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) {a b c : ℕ} (ha : a < 7)
    (hb : b < 7) (hc : c < 7) : eqR g0 k0 a b c = 0 := by
  have h := checkA_true a ha
  simp only [checkA, checkB, List.all_eq_true, List.mem_range] at h
  exact eq_zero_of_chk hg hk (rep_eqC a b c) (h b hb c hc)

/-- **The recurrence for the `E_k`**, as real identities, `5 ≤ k ≤ 12`. -/
theorem eqE_zero {g0 k0 : ℝ} (hg : peval g0 mG = 0) (hk : peval k0 pK = 0) {k : ℕ} (hk5 : 5 ≤ k)
    (hk12 : k ≤ 12) :
    rv g0 k0 (ent1 qE k) + ∑ i ∈ range 5, rv g0 k0 (ent1 qq i) * rv g0 k0 (ent1 qE (k - 5 + i)) = 0 := by
  have h := checkE_ok
  simp only [checkE, List.all_eq_true, List.mem_range] at h
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 5 := ⟨k - 5, by omega⟩
  exact eq_zero_of_chk hg hk (rep_eqE (i + 5)) (h i (by omega))

/-- `E₀ = ⋯ = E₃ = 0` and `E₄ = 1` in the data. -/
lemma rv_E_low {g0 k0 : ℝ} : rv g0 k0 (ent1 qE 0) = 0 ∧ rv g0 k0 (ent1 qE 1) = 0 ∧
    rv g0 k0 (ent1 qE 2) = 0 ∧ rv g0 k0 (ent1 qE 3) = 0 ∧ rv g0 k0 (ent1 qE 4) = 1 := by
  have h0 : ent1 qE 0 = ([], 1) := by decide
  have h1 : ent1 qE 1 = ([], 1) := by decide
  have h2 : ent1 qE 2 = ([], 1) := by decide
  have h3 : ent1 qE 3 = ([], 1) := by decide
  have h4 : ent1 qE 4 = ([[1]], 1) := by decide
  simp [h0, h1, h2, h3, h4, rv, realVal]

end Soundness

end Philos.MAIS.O62Width12Sound
