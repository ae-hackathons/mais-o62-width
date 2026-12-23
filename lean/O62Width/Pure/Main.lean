import O62Width.Pure.Count

/-!
# E031: the pure-left width bound, and forced mixing when 5 or 7 divides p

The statements of E031's hypotheses H1, H2b and H4, and the two audit lemmas. Fixed in step 0
on 2026-12-23 and frozen on the experiment (`lab lean freeze`); proved in step 1. Lemmas L2–L11
of `BLUEPRINT-E031.md` are in `Pure/Fourier.lean`, `Pure/Block.lean` and `Pure/Count.lean`;
`pure_width` (L12) combines them.

The paper sources: E006 `PROOF.md` (H1), and the corollaries in `BLUEPRINT-E031.md`.
-/

namespace O62Width.Pure

open MAIS.O62.LowerBound ComplexConjugate

/-- **H1** (E006 in Lean). For odd `p ≥ 3`, an exact fit in which every active unit has a pure
left table has at least `2p − 1 − [3 ∣ p]` units. Right tables are unrestricted. -/
theorem pure_width {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} (hfit : IsExactFitP p H x y V)
    (hpure : ∀ j, Active V j → PureTable p (x j)) :
    2 * p - 1 - (if 3 ∣ p then 1 else 0) ≤ H := by
  -- L12 of the blueprint: H ≥ #active = p + dim(ker V on active rows) ≥ p + 2(m − #fixed) + #fixed,
  -- and #fixed ≤ [3 ∣ p]. `readout_count` (L3), `kernel_count` (L8, L9, L11 over the σ-orbits) and
  -- `card_fixed_le` (Core) give the three inequalities; `pure_assign` (L2) the blocks.
  obtain ⟨m, hm⟩ := hodd
  have : Fact (p = 2 * m + 1) := ⟨hm⟩
  obtain ⟨κ, hκ⟩ := pure_assign (m := m) (by omega) hpure
  have h3 := readout_count hfit
  have h8 := kernel_count (m := m) hfit hκ
  have hf := card_fixed_le (p := p) (m := m)
  split_ifs at hf ⊢ <;> omega

/-! ### The corollaries from `pure_width` -/

/-- **C1.** If `5` or `7` divides `p`, `savings p` counts that divisor on top of `[3 ∣ p]`. -/
lemma savings_ge {p : ℕ} (h57 : 5 ∣ p ∨ 7 ∣ p) :
    (if 3 ∣ p then 1 else 0) + 1 ≤ savings p := by
  unfold savings
  rcases h57 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega

/-- A width at most `2p − 1 − savings p` is strictly below the pure bound `2p − 1 − [3 ∣ p]`
when `5` or `7` divides `p`. -/
lemma lt_pure_bound {p H : ℕ} (hp : 3 ≤ p) (h57 : 5 ∣ p ∨ 7 ∣ p)
    (hH : H ≤ 2 * p - 1 - savings p) :
    H < 2 * p - 1 - (if 3 ∣ p then 1 else 0) := by
  have h1 := savings_ge h57
  have h2 : savings p ≤ 3 := by unfold savings; split_ifs <;> omega
  generalize (if 3 ∣ p then 1 else 0) = t at h1 ⊢
  omega

/-- Below the pure bound, some active unit has a mixed left table (contrapositive of
`pure_width`). -/
lemma exists_mixed_left {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} (hfit : IsExactFitP p H x y V)
    (hlt : H < 2 * p - 1 - (if 3 ∣ p then 1 else 0)) :
    ∃ j, Active V j ∧ ¬ PureTable p (x j) := by
  by_contra hcon
  push Not at hcon
  exact absurd (pure_width hp hodd hfit hcon) (not_le.mpr hlt)

/-- Below the pure bound, no readout that is zero on every unit with a mixed left table is
exact: every unit active for it has a pure left table, so `pure_width` would apply. -/
lemma not_fit_of_zero_on_mixed {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    {x y : Fin H → ZMod p → ℝ} (hlt : H < 2 * p - 1 - (if 3 ∣ p then 1 else 0))
    (W : ZMod p → Fin H → ℝ) (hW : ∀ c j, ¬ PureTable p (x j) → W c j = 0) :
    ¬ IsExactFitP p H x y W := by
  intro hfit
  have hpure : ∀ j, Active W j → PureTable p (x j) := by
    rintro j ⟨c, hc⟩
    by_contra hmix
    exact hc (hW c j hmix)
  exact absurd (pure_width hp hodd hfit hpure) (not_le.mpr hlt)

/-- **H2b.** If 5 or 7 divides `p`, every exact fit of width at most `2p − 1 − savings p`
has an active unit with a mixed left table and an active unit, possibly another, with a mixed
right table. -/
theorem mixed_both_sides {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    (h57 : 5 ∣ p ∨ 7 ∣ p)
    {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} (hfit : IsExactFitP p H x y V)
    (hH : H ≤ 2 * p - 1 - savings p) :
    (∃ j, Active V j ∧ ¬ PureTable p (x j)) ∧ (∃ j, Active V j ∧ ¬ PureTable p (y j)) := by
  -- savings p ≥ [3 ∣ p] + 1, so H < 2p − 1 − [3 ∣ p]: contrapositive of `pure_width`;
  -- the right side is the same argument on `fit_swap hfit`.
  have hlt := lt_pure_bound hp h57 hH
  exact ⟨exists_mixed_left hp hodd hfit hlt, exists_mixed_left hp hodd (fit_swap hfit) hlt⟩

/-- **H2b for minimum-width fits.** The width bound comes from `width_upper`. -/
theorem mixed_of_minimal {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    (h57 : 5 ∣ p ∨ 7 ∣ p)
    {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} (hfit : IsExactFitP p H x y V)
    (hmin : ∀ (H' : ℕ) (x' y' : Fin H' → ZMod p → ℝ) (V' : ZMod p → Fin H' → ℝ),
      IsExactFitP p H' x' y' V' → H ≤ H') :
    (∃ j, Active V j ∧ ¬ PureTable p (x j)) ∧ (∃ j, Active V j ∧ ¬ PureTable p (y j)) := by
  -- `width_upper p hp hodd` and `hmin` give H ≤ 2p − 1 − savings p; apply `mixed_both_sides`.
  obtain ⟨x', y', V', hfit'⟩ := width_upper p hp hodd
  exact mixed_both_sides hp hodd h57 hfit (hmin _ x' y' V' hfit')

/-- **H4.** If 5 or 7 divides `p` and `H ≤ 2p − 1 − savings p`, no readout that is zero on every
unit with a mixed left table makes the tables an exact fit; likewise on the right. Zeroing a
unit's readout column removes it from every output, so this says the units with pure left
tables alone cannot be refitted into an exact adder. -/
theorem mixed_indispensable {p H : ℕ} [NeZero p] (hp : 3 ≤ p) (hodd : Odd p)
    (h57 : 5 ∣ p ∨ 7 ∣ p) (hH : H ≤ 2 * p - 1 - savings p) (x y : Fin H → ZMod p → ℝ) :
    (∀ W : ZMod p → Fin H → ℝ, (∀ c j, ¬ PureTable p (x j) → W c j = 0) →
      ¬ IsExactFitP p H x y W) ∧
    (∀ W : ZMod p → Fin H → ℝ, (∀ c j, ¬ PureTable p (y j) → W c j = 0) →
      ¬ IsExactFitP p H x y W) := by
  -- Every unit active for W has a pure left table, so `pure_width` gives
  -- 2p − 1 − [3 ∣ p] ≤ H, contradicting hH. Right side: `fit_swap`.
  have hlt := lt_pure_bound hp h57 hH
  refine ⟨fun W hW => not_fit_of_zero_on_mixed hp hodd hlt W hW, fun W hW hfit => ?_⟩
  exact not_fit_of_zero_on_mixed (y := x) hp hodd hlt W hW (fit_swap hfit)

/-! ### Audit: a pure exact fit at `p = 5`

E007's nine-unit fit (`lab/homes/phase/experiments/E007-sides/Nine.lean`, `Sides.nine`), copied
here because E007 is a separate Lean project. The units, the sign pattern of the right tables and
the readout are E007's `nineLeft`, `nineRight` and `nineWeight`. E007 writes `cos(2πa/5)` and
`sin(2πa/5)` as radicals in `t = √((5 + √5)/2)` (E002's `C`, `S`) and frequency two as `C (D a)`
with `D a = a + a`; here they are `Re` and `Im` of Owen's character `ch (k * a)` with `k = 1, 2`,
so purity comes from `sum_ch_mul` and exactness from `ch_add`, with no radicals. -/

/-- A table `α + Re(β · e(k·a))` has its transform supported on `{0, ±k}`, so it is pure. -/
lemma pure_of_form {p : ℕ} [NeZero p] (k : ZMod p) (α : ℝ) (β : ℂ) (f : ZMod p → ℝ)
    (hf : ∀ a, f a = α + (β * ch (k * a)).re) : PureTable p f := by
  refine ⟨k, fun t ht0 htk htnk => ?_⟩
  have hterm : ∀ a, (f a : ℂ) * ch (-(t * a)) =
      α * ch (-t * a) + β / 2 * ch ((k - t) * a) + conj β / 2 * ch ((-k - t) * a) := by
    intro a
    have e1 : ch ((k - t) * a) = ch (k * a) * ch (-(t * a)) := by
      rw [← ch_add]; congr 1; ring
    have e2 : ch ((-k - t) * a) = conj (ch (k * a)) * ch (-(t * a)) := by
      rw [← ch_neg, ← ch_add]; congr 1; ring
    rw [hf a, e1, e2, neg_mul, Complex.ofReal_add, Complex.re_eq_add_conj, map_mul]
    ring
  rw [F, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_ch_mul, sum_ch_mul, sum_ch_mul,
    ite_eq_right (neg_ne_zero.mpr ht0), ite_eq_right (sub_ne_zero.mpr (Ne.symm htk)),
    ite_eq_right (fun h => htnk (by linear_combination -h))]
  ring

/-- The cosine table at frequency `k`: `a ↦ cos(2πka/5) = Re e(k·a)`. -/
noncomputable def cos5 (k a : ZMod 5) : ℝ := (ch (k * a)).re

/-- The sine table at frequency `k`: `a ↦ sin(2πka/5) = Im e(k·a)`. -/
noncomputable def sin5 (k a : ZMod 5) : ℝ := (ch (k * a)).im

/-- `cos² + sin² = 1`, because `e(n)` has modulus one. -/
lemma cos5_sq_add_sin5_sq (k a : ZMod 5) : cos5 k a ^ 2 + sin5 k a ^ 2 = 1 := by
  have h : ch (k * a) * conj (ch (k * a)) = 1 := by
    rw [← ch_neg, ← ch_add, add_neg_cancel, ch_zero]
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  unfold cos5 sin5
  linear_combination hre

/-- The addition formula for `cos(k(a + b − c))`, from `e(k(a+b−c)) = e(ka)·e(kb)·conj e(kc)`. -/
lemma cos5_add_sub (k a b c : ZMod 5) :
    cos5 k (a + b - c) = (cos5 k a * cos5 k b - sin5 k a * sin5 k b) * cos5 k c +
      (sin5 k a * cos5 k b + cos5 k a * sin5 k b) * sin5 k c := by
  have h : ch (k * (a + b - c)) = ch (k * a) * ch (k * b) * conj (ch (k * c)) := by
    rw [← ch_neg, ← ch_add, ← ch_add]; congr 1; ring
  unfold cos5 sin5
  rw [h]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **One frequency block** (four units): the weighted squares give the frequency-`k` term of
the addition table plus an offset depending only on `c`. -/
lemma nine_block (k a b c : ZMod 5) :
    cos5 k c * (cos5 k a + cos5 k b) ^ 2 + cos5 k c * (sin5 k a + -sin5 k b) ^ 2 +
      sin5 k c * (sin5 k a + cos5 k b) ^ 2 + sin5 k c * (cos5 k a + sin5 k b) ^ 2 =
    2 * (cos5 k c + sin5 k c) + 2 * cos5 k (a + b - c) := by
  rw [cos5_add_sub]
  linear_combination (cos5 k c + sin5 k c) * (cos5_sq_add_sin5_sq k a + cos5_sq_add_sin5_sq k b)

/-- Orthogonality at `p = 5`, in real form: `1 + 2cos(2πn/5) + 2cos(4πn/5) = 5·[n = 0]`. -/
lemma delta_five (n : ZMod 5) : 1 + 2 * cos5 1 n + 2 * cos5 2 n = if n = 0 then 5 else 0 := by
  have h := sum_ch_mul n
  have h5 : ∑ a : ZMod 5, ch (n * a) =
      ch (n * 0) + ch (n * 1) + ch (n * 2) + ch (n * 3) + ch (n * 4) := Fin.sum_univ_five _
  have five : (5 : ZMod 5) = 0 := rfl
  rw [h5, show n * 0 = 0 by ring, show n * 1 = 1 * n by ring, show n * 2 = 2 * n by ring,
    show n * 3 = -(2 * n) by linear_combination n * five,
    show n * 4 = -(1 * n) by linear_combination n * five, ch_zero, ch_neg, ch_neg] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.conj_re, apply_ite Complex.re,
    Complex.zero_re, Nat.cast_ofNat] at hre
  unfold cos5
  linear_combination hre

/-- The addition table at `p = 5` in Fourier form. -/
lemma indicator_five (a b c : ZMod 5) :
    (if a + b = c then (1 : ℝ) else 0) =
      (1 + 2 * cos5 1 (a + b - c) + 2 * cos5 2 (a + b - c)) / 5 := by
  rw [delta_five]
  by_cases h : a + b = c
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.mpr h)]; norm_num

/-- Left tables of the nine-unit fit: a constant unit, then four units at frequency `1` and four
at frequency `2`. -/
noncomputable def nineX : Fin 9 → ZMod 5 → ℝ :=
  ![fun _ => 1, cos5 1, sin5 1, sin5 1, cos5 1, cos5 2, sin5 2, sin5 2, cos5 2]

/-- Right tables of the nine-unit fit. -/
noncomputable def nineY : Fin 9 → ZMod 5 → ℝ :=
  ![fun _ => 0, cos5 1, fun b => -sin5 1 b, cos5 1, sin5 1,
    cos5 2, fun b => -sin5 2 b, cos5 2, sin5 2]

/-- Readout of the nine-unit fit. The constant unit cancels the offsets of the two blocks. -/
noncomputable def nineV (c : ZMod 5) : Fin 9 → ℝ :=
  ![(1 - 2 * (cos5 1 c + sin5 1 c + cos5 2 c + sin5 2 c)) / 5,
    cos5 1 c / 5, cos5 1 c / 5, sin5 1 c / 5, sin5 1 c / 5,
    cos5 2 c / 5, cos5 2 c / 5, sin5 2 c / 5, sin5 2 c / 5]

/-- The nine-unit network adds exactly mod `5`. -/
lemma nine_fit : IsExactFitP 5 9 nineX nineY nineV := by
  intro a b c
  rw [indicator_five]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nineX, nineY, nineV, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  linear_combination (nine_block 1 a b c + nine_block 2 a b c) / 5

/-- Every table of the nine-unit fit is pure. -/
lemma nine_pure (j : Fin 9) : PureTable 5 (nineX j) ∧ PureTable 5 (nineY j) := by
  have hk (t : ℝ) : PureTable 5 (fun _ : ZMod 5 => t) :=
    pure_of_form 0 t 0 _ fun _ => by simp
  have hc (k : ZMod 5) : PureTable 5 (cos5 k) :=
    pure_of_form k 0 1 _ fun _ => by simp [cos5]
  have hs (k : ZMod 5) : PureTable 5 (sin5 k) :=
    pure_of_form k 0 (-Complex.I) _ fun _ => by simp [sin5, Complex.mul_re]
  have hn (k : ZMod 5) : PureTable 5 (fun b => -sin5 k b) :=
    pure_of_form k 0 Complex.I _ fun _ => by simp [sin5, Complex.mul_re]
  fin_cases j
  · exact ⟨hk 1, hk 0⟩
  · exact ⟨hc 1, hc 1⟩
  · exact ⟨hs 1, hn 1⟩
  · exact ⟨hs 1, hc 1⟩
  · exact ⟨hc 1, hs 1⟩
  · exact ⟨hc 2, hc 2⟩
  · exact ⟨hs 2, hn 2⟩
  · exact ⟨hs 2, hc 2⟩
  · exact ⟨hc 2, hs 2⟩

/-- **Audit: `PureTable` is satisfiable on a real fit** (critic note P8a). At `p = 5`, E007's
nine-unit fit (`lab/homes/phase/experiments/E007-sides/Nine.lean`, `Sides.nine`) is pure on
both sides. E007 is a separate Lean project, so its tables and readout are copied above
(`nineX`, `nineY`, `nineV`) and `IsExactFitP` and purity are proved directly. -/
theorem pure_satisfiable : ∃ (H : ℕ) (x y : Fin H → ZMod 5 → ℝ) (V : ZMod 5 → Fin H → ℝ),
    IsExactFitP 5 H x y V ∧ ∀ j, PureTable 5 (x j) ∧ PureTable 5 (y j) :=
  ⟨9, nineX, nineY, nineV, nine_fit, nine_pure⟩

/-- The transform of the indicator of `0` is `1` at every frequency. -/
lemma F_indicator_zero {p : ℕ} [NeZero p] (t : ZMod p) :
    F (fun a : ZMod p => if a = 0 then 1 else 0) t = 1 := by
  rw [F, Finset.sum_eq_single 0]
  · simp [ch_zero]
  · intro a _ ha; simp [ha]
  · simp

/-- **Audit: `PureTable` is a real restriction.** The indicator of `0` has `F = 1` at every
frequency, so it is mixed at `p = 5`. -/
theorem pure_nontrivial : ¬ PureTable 5 (fun a : ZMod 5 => if a = 0 then 1 else 0) := by
  rintro ⟨k, hk⟩
  -- Whatever the pair `±k`, some nonzero frequency of `ZMod 5` lies outside it.
  have hex : ∀ k : ZMod 5, ∃ t : ZMod 5, t ≠ 0 ∧ t ≠ k ∧ t ≠ -k := by decide
  obtain ⟨t, h0, h1, h2⟩ := hex k
  have := hk t h0 h1 h2
  rw [F_indicator_zero] at this
  exact one_ne_zero this

end O62Width.Pure
