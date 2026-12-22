import Mathlib

/-!
# The leak of a three-term complex multiplication (E021, Section 3)

Three real products `2·Re(α j u) · 2·Re(β j v)` with complex weights `c j` that give
complex multiplication `u v` (equations `h1`–`h4`) cannot have both
`∑ c j (α j)²` and `∑ conj (c j) (α j)²` equal to zero. In the network these sums are the
error of the triple at the doubled frequency.
Blueprint: `BLUEPRINT-A.md`, Section 2c.
-/

namespace O62Width

open Finset ComplexConjugate

/-- If `a * conj b` is real (`a`, `b` are real-proportional, or one is `0`), then some `u ≠ 0`
has `Re (a u) = Re (b u) = 0`, written as `a u + conj a conj u = 0`. -/
lemma leak_exists_kill (a b : ℂ) (h : a * conj b = conj a * b) :
    ∃ u : ℂ, u ≠ 0 ∧ a * u + conj a * conj u = 0 ∧ b * u + conj b * conj u = 0 := by
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · exact ⟨1, one_ne_zero, by simp [ha], by simp [hb]⟩
    · refine ⟨Complex.I * conj a, mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).mpr ha), ?_,
        by simp [hb]⟩
      simp only [map_mul, Complex.conj_I, Complex.conj_conj]
      ring
  · refine ⟨Complex.I * conj b, mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).mpr hb), ?_, ?_⟩
    · simp only [map_mul, Complex.conj_I, Complex.conj_conj]
      linear_combination Complex.I * h
    · simp only [map_mul, Complex.conj_I, Complex.conj_conj]
      ring

/-- Step (b) of the blueprint: if three terms `c j · 2Re(α j u) · 2Re(β j v)` add up to `u v`
for all `u, v`, then the first two `α`'s are not real-proportional. (Otherwise pick `u ≠ 0`
killing both, so `u v` is the third term alone, and pick `v ≠ 0` killing that one.) -/
lemma leak_no_real_pair {aj ak al bj bk bl cj ck cl : ℂ}
    (hid : ∀ u v : ℂ, cj * ((aj * u + conj aj * conj u) * (bj * v + conj bj * conj v))
        + ck * ((ak * u + conj ak * conj u) * (bk * v + conj bk * conj v))
        + cl * ((al * u + conj al * conj u) * (bl * v + conj bl * conj v)) = u * v)
    (hjk : aj * conj ak = conj aj * ak) : False := by
  obtain ⟨u, hu0, hju, hku⟩ := leak_exists_kill aj ak hjk
  obtain ⟨v, hv0, hlv, -⟩ := leak_exists_kill bl bl (mul_comm _ _)
  have h := hid u v
  rw [hju, hku, hlv] at h
  simp only [zero_mul, mul_zero, add_zero] at h
  exact mul_ne_zero hu0 hv0 h.symm

/-- Two vectors `A`, `B` of `ℂ³` that are both parallel to a nonzero vector `w`
(`A × w = 0`, `B × w = 0`) are parallel to each other; stated for coordinates `1, 2`. -/
lemma leak_parallel {A1 A2 A3 B1 B2 B3 w1 w2 w3 : ℂ}
    (P1 : A2 * w3 = A3 * w2) (P2 : A3 * w1 = A1 * w3) (P3 : A1 * w2 = A2 * w1)
    (Q1 : B2 * w3 = B3 * w2) (Q2 : B3 * w1 = B1 * w3) (Q3 : B1 * w2 = B2 * w1)
    (hw : w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) : A1 * B2 = A2 * B1 := by
  rw [← sub_eq_zero]
  rcases hw with h | h | h
  · have : w1 ^ 2 * (A1 * B2 - A2 * B1) = 0 := by
      linear_combination (A1 * w1) * (-Q3) - (B1 * w1) * (-P3)
    simpa [h] using this
  · have : w2 ^ 2 * (A1 * B2 - A2 * B1) = 0 := by
      linear_combination (B2 * w2) * P3 - (A2 * w2) * Q3
    simpa [h] using this
  · have : w3 ^ 2 * (A1 * B2 - A2 * B1) = 0 := by
      linear_combination (B2 * w3) * (-P2) + (A3 * w1) * Q1 - (B1 * w3) * P1 - (A3 * w2) * (-Q2)
    simpa [h] using this

/-- The leak lemma with the three rows written out: `h1`–`h4` and both sums
`∑ c j (α j)²`, `∑ conj (c j) (α j)²` vanishing are contradictory. -/
lemma leak_core {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℂ}
    (h1 : c1 * (a1 * b1) + c2 * (a2 * b2) + c3 * (a3 * b3) = 1)
    (h2 : c1 * (a1 * conj b1) + c2 * (a2 * conj b2) + c3 * (a3 * conj b3) = 0)
    (h3 : c1 * (conj a1 * b1) + c2 * (conj a2 * b2) + c3 * (conj a3 * b3) = 0)
    (h4 : c1 * (conj a1 * conj b1) + c2 * (conj a2 * conj b2) + c3 * (conj a3 * conj b3) = 0)
    (E1 : c1 * a1 ^ 2 + c2 * a2 ^ 2 + c3 * a3 ^ 2 = 0)
    (E2 : conj c1 * a1 ^ 2 + conj c2 * a2 ^ 2 + conj c3 * a3 ^ 2 = 0) : False := by
  -- the identity `∑ c j (2 Re (α j u)) (2 Re (β j v)) = u v`, in three orders
  have hid : ∀ u v : ℂ, c1 * ((a1 * u + conj a1 * conj u) * (b1 * v + conj b1 * conj v))
      + c2 * ((a2 * u + conj a2 * conj u) * (b2 * v + conj b2 * conj v))
      + c3 * ((a3 * u + conj a3 * conj u) * (b3 * v + conj b3 * conj v)) = u * v := by
    intro u v
    linear_combination (u * v) * h1 + (u * conj v) * h2 + (conj u * v) * h3
      + (conj u * conj v) * h4
  have hb12 := leak_no_real_pair (aj := a1) (ak := a2) (al := a3) hid
  have hb13 := leak_no_real_pair (aj := a1) (ak := a3) (al := a2) (bj := b1) (bk := b3) (bl := b2)
    (cj := c1) (ck := c3) (cl := c2) (fun u v => by linear_combination hid u v)
  have hb23 := leak_no_real_pair (aj := a2) (ak := a3) (al := a1) (bj := b2) (bk := b3) (bl := b1)
    (cj := c2) (ck := c3) (cl := c1) (fun u v => by linear_combination hid u v)
  have ha1 : a1 ≠ 0 := by
    rintro rfl
    exact hb12 (by simp)
  -- `c` and `conj c` are linearly independent: their cross product `w` is nonzero
  have h1c := congrArg conj h1
  simp only [map_add, map_mul, map_one] at h1c
  have hw : c2 * conj c3 - c3 * conj c2 ≠ 0 ∨ c3 * conj c1 - c1 * conj c3 ≠ 0
      ∨ c1 * conj c2 - c2 * conj c1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w1, w2, w3⟩ := hcon
    have hc1 : c1 = 0 := by
      linear_combination (-c1) * h1c + conj c1 * h4 + (conj a2 * conj b2) * w3
        - (conj a3 * conj b3) * w2
    have hc2 : c2 = 0 := by
      linear_combination (-c2) * h1c + conj c2 * h4 + (conj a3 * conj b3) * w1
        - (conj a1 * conj b1) * w3
    have hc3 : c3 = 0 := by
      linear_combination (-c3) * h1c + conj c3 * h4 + (conj a1 * conj b1) * w2
        - (conj a2 * conj b2) * w1
    simp [hc1, hc2, hc3] at h1
  -- both `α²` and `conj α²` are orthogonal to `c` and `conj c`, so parallel to `w`
  have E1c := congrArg conj E1
  have E2c := congrArg conj E2
  simp only [map_add, map_mul, map_pow, map_zero, Complex.conj_conj] at E1c E2c
  have P1 : a2 ^ 2 * (c1 * conj c2 - c2 * conj c1) = a3 ^ 2 * (c3 * conj c1 - c1 * conj c3) := by
    linear_combination c1 * E2 - conj c1 * E1
  have P2 : a3 ^ 2 * (c2 * conj c3 - c3 * conj c2) = a1 ^ 2 * (c1 * conj c2 - c2 * conj c1) := by
    linear_combination c2 * E2 - conj c2 * E1
  have P3 : a1 ^ 2 * (c3 * conj c1 - c1 * conj c3) = a2 ^ 2 * (c2 * conj c3 - c3 * conj c2) := by
    linear_combination c3 * E2 - conj c3 * E1
  have Q1 : conj a2 ^ 2 * (c1 * conj c2 - c2 * conj c1)
      = conj a3 ^ 2 * (c3 * conj c1 - c1 * conj c3) := by
    linear_combination c1 * E1c - conj c1 * E2c
  have Q2 : conj a3 ^ 2 * (c2 * conj c3 - c3 * conj c2)
      = conj a1 ^ 2 * (c1 * conj c2 - c2 * conj c1) := by
    linear_combination c2 * E1c - conj c2 * E2c
  have Q3 : conj a1 ^ 2 * (c3 * conj c1 - c1 * conj c3)
      = conj a2 ^ 2 * (c2 * conj c3 - c3 * conj c2) := by
    linear_combination c3 * E1c - conj c3 * E2c
  have S12 := leak_parallel P1 P2 P3 Q1 Q2 Q3 hw
  have S31 := leak_parallel P3 P1 P2 Q3 Q1 Q2 (by tauto)
  -- so each `α j conj α k` is real or purely imaginary; real is excluded
  have R : ∀ {x y : ℂ}, (x * conj y = conj x * y → False) →
      x ^ 2 * conj y ^ 2 = y ^ 2 * conj x ^ 2 → x * conj y + conj x * y = 0 := by
    intro x y hb hs
    have : (x * conj y - conj x * y) * (x * conj y + conj x * y) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · exact (hb (sub_eq_zero.mp h)).elim
    · exact h
  have R12 := R hb12 S12
  have R13 := R hb13 (by linear_combination -S31)
  -- two vectors orthogonal to `α 1` in `ℝ²` are real-proportional
  apply hb23
  have hn : a1 * conj a1 ≠ 0 := mul_ne_zero ha1 ((map_ne_zero _).mpr ha1)
  have : a1 * conj a1 * (a2 * conj a3 - conj a2 * a3) = 0 := by
    linear_combination (a1 * conj a3) * R12 - (a1 * conj a2) * R13
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn)

theorem leak {ι : Type*} {I : Finset ι} (hI : I.card = 3) (α β c : ι → ℂ)
    (h1 : ∑ j ∈ I, c j * (α j * β j) = 1)
    (h2 : ∑ j ∈ I, c j * (α j * conj (β j)) = 0)
    (h3 : ∑ j ∈ I, c j * (conj (α j) * β j) = 0)
    (h4 : ∑ j ∈ I, c j * (conj (α j) * conj (β j)) = 0) :
    ∑ j ∈ I, c j * α j ^ 2 ≠ 0 ∨ ∑ j ∈ I, conj (c j) * α j ^ 2 ≠ 0 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hI
  have hsum : ∀ f : ι → ℂ, ∑ j ∈ {x, y, z}, f j = f x + f y + f z := by
    intro f
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [hsum] at h1 h2 h3 h4 ⊢
  rw [hsum]
  by_contra hcon
  push Not at hcon
  exact leak_core h1 h2 h3 h4 hcon.1 hcon.2

end O62Width
