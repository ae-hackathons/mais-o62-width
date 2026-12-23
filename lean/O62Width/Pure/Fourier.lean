import O62Width.Pure.Defs
import O62Width.Core

/-!
# E031: Fourier facts for pure-left fits (lemmas L2, L4, L5, L6)

Lemmas L2 (`pure_assign`), L4 (`block_eq1`, E006 eq. 1), L5 (`fit_F0`) and L6 (`edge_eq2`, E006 eq. 2)
of `BLUEPRINT-E031.md` (lab experiment `E031-lean-check-e006-single-frequency`). The paper proofs are
E006 `PROOF.md` and the blueprint's table. Lemma statements here are the prover's to shape; the
statements in `Pure/Main.lean` are frozen.

Notation as in the blueprint: `p = 2m + 1` (the instance `Fact (p = 2 * m + 1)`, as in `Core.lean`),
pairs are `b : Fin m` with frequency `fr b = b + 1`, and `σ` is `O62Width.sigma`. A unit `j` of an
exact fit whose left table sits on pair `κ j` (`OnPair`) belongs to block `block V κ (κ j)` when it
is active. For `j` in block `b`, `Z_j = F (x j) (fr b)`, `W_j = F (y j) (fr b)` and
`T_j = F (x j) 0 + F (y j) 0`.

Credit: L5 and L6 generalize, to every odd `p`, steps that Sai Arun Gunuganti's Lean proof of
`H(9) = 16` (MAIS #102, github.com/saiarung27/modular-addition-width-9 at f4f74d9) proves for `ZMod 9`:
`OneInput.one_input` (L5 at p = 9) and `Fifteen.sq_double`, `Fifteen.sq_far`, `Block.sq_self` (L6's
block step). Nothing is imported from there; those lemmas are decided on `ZMod 9`. `IsExactFitP`, `F`
and `ch` are Owen's (vendored in `Owen/`).

L4's consequences for later rounds: `exists_block_ne_zero` (some unit has `Z_j ≠ 0` and `W_j ≠ 0`),
`block_nonempty`, and `block_ker` (the real and imaginary parts of `Z conj W` are kernel vectors).
L6 also comes sign by sign, without `σ`: `edge_eq2_pos` and `edge_eq2_neg`.

Nothing here needs `p` prime: the only arithmetic used is that `2` is invertible mod `p`
(`eq_zero_of_two_mul`) and that `3 · fr b ≠ 0` for a pair not fixed by `σ`.
-/

namespace O62Width.Pure

open Finset ComplexConjugate MAIS.O62.LowerBound

/-! ### L2: every pure left table sits on one pair -/

section Assign

variable {p m H : ℕ} [NeZero p]

/-- The Fourier transform of `f` vanishes off `0` and the pair `±fr b`. -/
def OnPair (f : ZMod p → ℝ) (b : Fin m) : Prop :=
  ∀ t : ZMod p, t ≠ 0 → t ≠ fr b → t ≠ -fr b → F f t = 0

/-- A table on a pair is pure (`PureTable` with `k = fr b`). -/
lemma pureTable_of_onPair {f : ZMod p → ℝ} {b : Fin m} (h : OnPair f b) : PureTable p f :=
  ⟨fr b, fun t => h t⟩

variable [hpm : Fact (p = 2 * m + 1)]

/-- A pure table sits on some pair. A constant table (`k = 0`) sits on every pair, here pair `0`;
so `0 < m` is needed. -/
lemma exists_onPair_of_pure (hm : 0 < m) {f : ZMod p → ℝ} (h : PureTable p f) :
    ∃ b : Fin m, OnPair f b := by
  obtain ⟨k, hk⟩ := h
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨⟨0, hm⟩, fun t ht _ _ => hk t ht ht (by rwa [neg_zero])⟩
  · obtain ⟨b, hb | hb⟩ := exists_fr hpm.out hk0
    · subst hb
      exact ⟨b, hk⟩
    · subst hb
      exact ⟨b, fun t ht h1 h2 => hk t ht h2 (by rwa [neg_neg])⟩

/-- **L2 (`pure_assign`).** If every active unit has a pure left table, there is an assignment
`κ` of units to pairs such that every active unit's left table sits on pair `κ j`. -/
theorem pure_assign (hm : 0 < m) {x : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
    (hpure : ∀ j, Active V j → PureTable p (x j)) :
    ∃ κ : Fin H → Fin m, ∀ j, Active V j → OnPair (x j) (κ j) := by
  have h : ∀ j, ∃ b : Fin m, Active V j → OnPair (x j) b := by
    intro j
    by_cases hj : Active V j
    · obtain ⟨b, hb⟩ := exists_onPair_of_pure hm (hpure j hj)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨⟨0, hm⟩, fun h => absurd h hj⟩
  choose κ hκ using h
  exact ⟨κ, hκ⟩

end Assign

/-! ### Blocks -/

section Blocks

variable {p m H : ℕ}

/-- Block `b`: the active units assigned to pair `b`. The blocks partition the active units. -/
noncomputable def block (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (b : Fin m) :
    Finset (Fin H) := by
  classical exact univ.filter fun j => Active V j ∧ κ j = b

lemma mem_block {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m} {b : Fin m} {j : Fin H} :
    j ∈ block V κ b ↔ Active V j ∧ κ j = b := by
  simp [block]

/-- An inactive unit's readout column is zero. -/
lemma eq_zero_of_not_active {V : ZMod p → Fin H → ℝ} {j : Fin H} (hj : ¬ Active V j) (c : ZMod p) :
    V c j = 0 := by
  by_contra hc
  exact hj ⟨c, hc⟩

end Blocks

/-! ### L4: E006 eq. 1 on a block -/

section Eq1

variable {p m H : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

/-- **L4 (`block_eq1`, E006 eq. 1).** In block `b`, `∑ V c j · Z_j W_j = (p/2) e(−fr b · c)` and
`∑ V c j · Z_j conj(W_j) = 0`. Other blocks and inactive units contribute nothing to the `(fr b, ±fr b)`
coefficients of the fit. -/
theorem block_eq1 (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) (c : ZMod p) :
    ∑ j ∈ block V κ b, (V c j : ℂ) * (F (x j) (fr b) * F (y j) (fr b)) =
        (p : ℂ) / 2 * ch (-(fr b * c)) ∧
      ∑ j ∈ block V κ b, (V c j : ℂ) * (F (x j) (fr b) * conj (F (y j) (fr b))) = 0 := by
  have hb0 : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpm.out b
  -- Off block `b`, a unit is inactive or its left table vanishes at `fr b`.
  have hsum : ∀ g : Fin H → ℂ, ∑ j ∈ block V κ b, (V c j : ℂ) * (F (x j) (fr b) * g j) =
      ∑ j, (V c j : ℂ) * (F (x j) (fr b) * g j) := by
    intro g
    refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
    by_cases ha : Active V j
    · have hne : κ j ≠ b := fun e => hj (mem_block.mpr ⟨ha, e⟩)
      rw [hκ j ha (fr b) hb0 (fun e => hne (fr_inj hpm.out e).symm) (fr_ne_neg hpm.out _ _),
        zero_mul, mul_zero]
    · rw [eq_zero_of_not_active ha c, Complex.ofReal_zero, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum (fun j => F (y j) (fr b)), fit_F1 hfit c hb0 hb0, ite_eq_left rfl]
  · have h1 := fit_F1 hfit c hb0 (neg_ne_zero.mpr hb0)
    rw [ite_eq_right (fr_ne_neg hpm.out b b)] at h1
    simp_rw [F_neg] at h1
    rw [hsum (fun j => conj (F (y j) (fr b))), h1]

/-- `ch` never vanishes: `ch a · ch (−a) = 1`. -/
lemma ch_ne_zero (a : ZMod p) : ch a ≠ 0 := by
  intro h
  have e := ch_add a (-a)
  rw [add_neg_cancel, ch_zero, h, zero_mul] at e
  exact one_ne_zero e

/-- From L4: every block has a unit with `Z_j ≠ 0` and `W_j ≠ 0`, so `Z W ≠ 0` and `Z conj W ≠ 0`
on the block. In particular every block is nonempty. -/
theorem exists_block_ne_zero (hfit : IsExactFitP p H x y V)
    (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) (b : Fin m) :
    ∃ j ∈ block V κ b, F (x j) (fr b) ≠ 0 ∧ F (y j) (fr b) ≠ 0 := by
  by_contra hc
  push Not at hc
  have e := (block_eq1 hfit hκ b 0).1
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hz : F (x j) (fr b) = 0
    · rw [hz, zero_mul, mul_zero]
    · rw [hc j hj hz, mul_zero, mul_zero]] at e
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  exact mul_ne_zero (div_ne_zero hp two_ne_zero) (ch_ne_zero _) e.symm

/-- Every block is nonempty (from L4). -/
theorem block_nonempty (hfit : IsExactFitP p H x y V)
    (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) (b : Fin m) : (block V κ b).Nonempty := by
  obtain ⟨j, hj, -⟩ := exists_block_ne_zero hfit hκ b
  exact ⟨j, hj⟩

/-- From L4, in real form: the real and imaginary parts of `Z conj W` on block `b` are in the kernel
of the readout, `∑_{B_b} V c j · Re(Z_j conj W_j) = 0` and likewise for `Im`, for every `c`. -/
theorem block_ker (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) (c : ZMod p) :
    ∑ j ∈ block V κ b, V c j * (F (x j) (fr b) * conj (F (y j) (fr b))).re = 0 ∧
      ∑ j ∈ block V κ b, V c j * (F (x j) (fr b) * conj (F (y j) (fr b))).im = 0 := by
  have e := (block_eq1 hfit hκ b c).2
  refine ⟨?_, ?_⟩
  · simpa [Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re e
  · simpa [Complex.im_sum, Complex.im_ofReal_mul] using congrArg Complex.im e

end Eq1

/-! ### L5: the `(k, 0)` coefficient -/

section Eq0

variable {p H : ℕ} [NeZero p] {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- **L5 (`fit_F0`).** The `(k, 0)` Fourier coefficient of an exact fit, `k ≠ 0`: averaging over the
right input leaves a target constant in `a`, so for every output `c`,
`∑_j V c j · (∑_r F(x_j)(r) F(x_j)(k − r) + 2 F(x_j)(k) F(y_j)(0)) = 0`. -/
theorem fit_F0 (hfit : IsExactFitP p H x y V) (c : ZMod p) {k : ZMod p} (hk : k ≠ 0) :
    ∑ j, (V c j : ℂ) * (∑ r, F (x j) r * F (x j) (k - r) + 2 * (F (x j) k * F (y j) 0)) = 0 := by
  -- The `(k, 0)` coefficient of the target is `0`, by `table_coeff`.
  have key : ∑ a : ZMod p, ∑ b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-((0 : ZMod p) * b))) = 0 := by
    simp_rw [hfit _ _ c]
    rw [table_coeff c k 0, ite_eq_right hk]
  have hs : ∀ a b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-((0 : ZMod p) * b))) =
      ∑ j, (V c j : ℂ) * ((((x j a + y j b) ^ 2 : ℝ)) : ℂ) *
        (ch (-(k * a)) * ch (-((0 : ZMod p) * b))) := by
    intro a b
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul]
  simp_rw [hs] at key
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm] at key
  -- Each unit's `(k, 0)` coefficient, by `unit_coeff`, `sum_ch_neg_mul` and `conv_sq`.
  simp_rw [mul_assoc, ← Finset.mul_sum, unit_coeff, sum_ch_neg_mul, ite_eq_right hk,
    zero_mul, add_zero, ite_true] at key
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conv_sq]
  ring

end Eq0

/-! ### One unit's `(k, 0)` coefficient when its left table sits on a pair

For a table `f` on pair `b`, the convolution `∑_r F f r · F f (k − r)` has at most three terms,
`r ∈ {0, fr b, −fr b}`. The four lemmas below evaluate the unit's `(k, 0)` coefficient
`∑_r F f r · F f (k − r) + 2 F f k · F g 0` at the frequencies that L6 needs. -/

section Units

variable {p m : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)] {f g : ZMod p → ℝ}

/-- For a table on pair `b`, only `r ∈ {0, fr b, −fr b}` survive in the convolution. -/
lemma conv_onPair {b : Fin m} (hf : OnPair f b) (k : ZMod p) :
    ∑ r, F f r * F f (k - r) =
      F f 0 * F f k + F f (fr b) * F f (k - fr b) + F f (-fr b) * F f (k + fr b) := by
  have h0 : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpm.out b
  have hn : (fr b : ZMod p) ≠ -fr b := fr_ne_neg hpm.out b b
  rw [← Finset.sum_subset (subset_univ {0, fr b, -fr b}) ?_]
  · rw [Finset.sum_insert (by simp [Ne.symm h0, h0]), Finset.sum_insert (by simpa using hn),
      Finset.sum_singleton, sub_zero, sub_neg_eq_add, add_assoc]
  · intro r _ hr
    simp only [mem_insert, mem_singleton, not_or] at hr
    rw [hf r hr.1 hr.2.1 hr.2.2, zero_mul]

/-- In its own block, at `k = 2 fr b`, a unit contributes `Z²`. Needs `3 fr b ≠ 0` (`b` not
fixed by doubling); `4 fr b ≠ 0` holds because `p` is odd. -/
lemma unit_self {b : Fin m} (hf : OnPair f b) (h3 : 3 * fr b ≠ (0 : ZMod p)) :
    ∑ r, F f r * F f (2 * fr b - r) + 2 * (F f (2 * fr b) * F g 0) = F f (fr b) ^ 2 := by
  have h0 : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpm.out b
  have two := eq_zero_of_two_mul (a := (fr b : ZMod p)) hpm.out
  have e1 : F f (2 * fr b) = 0 := hf _ (fun e => h0 (two e)) (fun e => h0 (by linear_combination e))
    (fun e => h3 (by linear_combination e))
  have e2 : F f (2 * fr b + fr b) = 0 := hf _ (fun e => h3 (by linear_combination e))
    (fun e => h0 (two (by linear_combination e)))
    (fun e => h0 (two (eq_zero_of_two_mul hpm.out (by linear_combination e))))
  rw [conv_onPair hf, show (2 : ZMod p) * fr b - fr b = fr b by ring, e1, e2]
  ring

/-- At the head `h` of a `+` edge (`k = fr h`), a unit contributes `2 T Z`. Needs `3 fr h ≠ 0`. -/
lemma unit_pos {h : Fin m} (hf : OnPair f h) (h3 : 3 * fr h ≠ (0 : ZMod p)) :
    ∑ r, F f r * F f (fr h - r) + 2 * (F f (fr h) * F g 0) =
      2 * ((F f 0 + F g 0) * F f (fr h)) := by
  have h0 : (fr h : ZMod p) ≠ 0 := fr_ne_zero hpm.out h
  have two := eq_zero_of_two_mul (a := (fr h : ZMod p)) hpm.out
  have e2 : F f (fr h + fr h) = 0 := hf _ (fun e => h0 (two (by linear_combination e)))
    (fun e => h0 (by linear_combination e)) (fun e => h3 (by linear_combination e))
  rw [conv_onPair hf, sub_self, e2]
  ring

/-- At the head `h` of a `−` edge (`k = −fr h`), a unit contributes `2 T conj Z`.
Needs `3 fr h ≠ 0`. -/
lemma unit_neg {h : Fin m} (hf : OnPair f h) (h3 : 3 * fr h ≠ (0 : ZMod p)) :
    ∑ r, F f r * F f (-fr h - r) + 2 * (F f (-fr h) * F g 0) =
      2 * ((F f 0 + F g 0) * conj (F f (fr h))) := by
  have h0 : (fr h : ZMod p) ≠ 0 := fr_ne_zero hpm.out h
  have two := eq_zero_of_two_mul (a := (fr h : ZMod p)) hpm.out
  have e2 : F f (-fr h - fr h) = 0 := hf _ (fun e => h0 (two (by linear_combination -e)))
    (fun e => h3 (by linear_combination -e)) (fun e => h0 (by linear_combination -e))
  rw [conv_onPair hf, neg_add_cancel, e2, F_neg]
  ring

/-- Away from its own pair and from `±2 fr b`, a unit on pair `b` contributes nothing at `k`. -/
lemma unit_other {b : Fin m} (hf : OnPair f b) {k : ZMod p} (hk : k ≠ 0) (h1 : k ≠ fr b)
    (h2 : k ≠ -fr b) (h3 : k ≠ 2 * fr b) (h4 : k ≠ -(2 * fr b)) :
    ∑ r, F f r * F f (k - r) + 2 * (F f k * F g 0) = 0 := by
  have e0 : F f k = 0 := hf k hk h1 h2
  have e1 : F f (k - fr b) = 0 := hf _ (fun e => h1 (by linear_combination e))
    (fun e => h3 (by linear_combination e)) (fun e => hk (by linear_combination e))
  have e2 : F f (k + fr b) = 0 := hf _ (fun e => h2 (by linear_combination e))
    (fun e => hk (by linear_combination e)) (fun e => h4 (by linear_combination e))
  rw [conv_onPair hf, e0, e1, e2]
  ring

end Units

/-! ### L6: E006 eq. 2 on an edge of `σ` -/

section Eq2

variable {p m H : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

omit [NeZero p] hpm in
/-- A sum over all units splits into two block sums when each active unit's term is `u j` on
block `b`, `v j` on block `h` and zero elsewhere (inactive units have `V c j = 0`). -/
lemma sum_eq_two_blocks {b h : Fin m} (E u v : Fin H → ℂ) (c : ZMod p)
    (hE : ∀ j, Active V j → E j = (if κ j = b then u j else 0) + (if κ j = h then v j else 0)) :
    ∑ j, (V c j : ℂ) * E j =
      ∑ j ∈ block V κ b, (V c j : ℂ) * u j + ∑ j ∈ block V κ h, (V c j : ℂ) * v j := by
  classical
  have e : ∀ j, (V c j : ℂ) * E j = (if j ∈ block V κ b then (V c j : ℂ) * u j else 0) +
      (if j ∈ block V κ h then (V c j : ℂ) * v j else 0) := by
    intro j
    by_cases ha : Active V j
    · rw [hE j ha]
      simp only [mem_block, ha, true_and]
      split_ifs <;> ring
    · simp [mem_block, ha, eq_zero_of_not_active ha c]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_mem_eq]

/-- E006 eq. 2 from L5 at `k = 2 fr b`, given the head block's per-unit value `2 v j`. -/
lemma edge_core (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {b h : Fin m} (hne : b ≠ h) (h3 : 3 * fr b ≠ (0 : ZMod p))
    (hoff : ∀ b' : Fin m, b' ≠ h → 2 * fr b ≠ (fr b' : ZMod p) ∧ 2 * fr b ≠ -(fr b' : ZMod p))
    (v : Fin H → ℂ)
    (hv : ∀ j, Active V j → κ j = h → ∑ r, F (x j) r * F (x j) (2 * fr b - r) +
      2 * (F (x j) (2 * fr b) * F (y j) 0) = 2 * v j) (c : ZMod p) :
    ∑ j ∈ block V κ b, (V c j : ℂ) * F (x j) (fr b) ^ 2 +
      2 * ∑ j ∈ block V κ h, (V c j : ℂ) * v j = 0 := by
  have h0 : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpm.out b
  have key := fit_F0 hfit c (k := 2 * fr b) (fun e => h0 (eq_zero_of_two_mul hpm.out e))
  rw [sum_eq_two_blocks (b := b) (h := h) _ (fun j => F (x j) (fr b) ^ 2) (fun j => 2 * v j) c ?_]
    at key
  · rw [Finset.mul_sum, ← key]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro j hj
    by_cases eb : κ j = b
    · have hfj := hκ j hj
      rw [eb] at hfj
      rw [ite_eq_left eb, ite_eq_right (eb ▸ hne), unit_self hfj h3, add_zero]
    · by_cases eh : κ j = h
      · rw [ite_eq_right eb, ite_eq_left eh, hv j hj eh, zero_add]
      · rw [ite_eq_right eb, ite_eq_right eh, add_zero]
        obtain ⟨o1, o2⟩ := hoff (κ j) eh
        refine unit_other (hκ j hj) (fun e => h0 (eq_zero_of_two_mul hpm.out e)) o1 o2
          (fun e => eb (fr_inj hpm.out (eq_zero_of_two_mul hpm.out
            (by linear_combination e) |> sub_eq_zero.mp)).symm) ?_
        intro e
        exact fr_add_ne_zero hpm.out b (κ j) (eq_zero_of_two_mul hpm.out (by linear_combination e))

/-- **L6, `+` edge (E006 eq. 2).** If `2 · fr b = fr h`, then for every output `c`,
`∑_{B_b} V c j · Z_j² + 2 ∑_{B_h} V c j · T_j Z_j = 0`. -/
theorem edge_eq2_pos (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {b h : Fin m} (hbh : 2 * fr b = (fr h : ZMod p)) (c : ZMod p) :
    ∑ j ∈ block V κ b, (V c j : ℂ) * F (x j) (fr b) ^ 2 +
      2 * ∑ j ∈ block V κ h, (V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * F (x j) (fr h)) = 0 := by
  have h0 : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpm.out b
  have hne : b ≠ h := fun e => h0 (by subst e; linear_combination hbh)
  have h3 : 3 * fr b ≠ (0 : ZMod p) := fun e => fr_ne_neg hpm.out h b (by linear_combination e - hbh)
  have h3h : 3 * fr h ≠ (0 : ZMod p) := fun e =>
    h3 (eq_zero_of_two_mul hpm.out (by linear_combination 3 * hbh + e))
  refine edge_core hfit hκ hne h3 ?_ _ ?_ c
  · intro b' hb'
    rw [hbh]
    exact ⟨fun e => hb' (fr_inj hpm.out e).symm, fr_ne_neg hpm.out h b'⟩
  · intro j hj ej
    have hfj := hκ j hj
    rw [ej] at hfj
    rw [hbh]
    exact unit_pos hfj h3h

/-- **L6, `−` edge (E006 eq. 2).** If `2 · fr b = −fr h` and `b ≠ h` (that is, `b` is not fixed),
then for every output `c`, `∑_{B_b} V c j · Z_j² + 2 ∑_{B_h} V c j · T_j conj(Z_j) = 0`. -/
theorem edge_eq2_neg (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {b h : Fin m} (hbh : 2 * fr b = -(fr h : ZMod p)) (hne : b ≠ h) (c : ZMod p) :
    ∑ j ∈ block V κ b, (V c j : ℂ) * F (x j) (fr b) ^ 2 +
      2 * ∑ j ∈ block V κ h, (V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * conj (F (x j) (fr h))) = 0 := by
  have h3 : 3 * fr b ≠ (0 : ZMod p) := fun e => hne (fr_inj hpm.out (by linear_combination e - hbh))
  have h3h : 3 * fr h ≠ (0 : ZMod p) := fun e =>
    h3 (eq_zero_of_two_mul hpm.out (by linear_combination 3 * hbh - e))
  refine edge_core hfit hκ hne h3 ?_ _ ?_ c
  · intro b' hb'
    rw [hbh]
    exact ⟨fun e => fr_ne_neg hpm.out b' h e.symm,
      fun e => hb' (fr_inj hpm.out (neg_injective e)).symm⟩
  · intro j hj ej
    have hfj := hκ j hj
    rw [ej] at hfj
    rw [hbh]
    exact unit_neg hfj h3h

/-- **L6 (`edge_eq2`, E006 eq. 2).** For a pair `b` not fixed by doubling, with `h = σ b`:
either `2 · fr b = fr h` and `∑_{B_b} V c j · Z_j² + 2 ∑_{B_h} V c j · T_j Z_j = 0` for all `c`,
or `2 · fr b = −fr h` and the same holds with `conj Z_j` in block `h`. -/
theorem edge_eq2 (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {b : Fin m} (hb : sigma (p := p) b ≠ b) :
    (2 * fr b = (fr (sigma (p := p) b) : ZMod p) ∧ ∀ c : ZMod p,
      ∑ j ∈ block V κ b, (V c j : ℂ) * F (x j) (fr b) ^ 2 +
        2 * ∑ j ∈ block V κ (sigma (p := p) b),
          (V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * F (x j) (fr (sigma (p := p) b))) = 0) ∨
    (2 * fr b = -(fr (sigma (p := p) b) : ZMod p) ∧ ∀ c : ZMod p,
      ∑ j ∈ block V κ b, (V c j : ℂ) * F (x j) (fr b) ^ 2 +
        2 * ∑ j ∈ block V κ (sigma (p := p) b),
          (V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * conj (F (x j) (fr (sigma (p := p) b)))) = 0) := by
  rcases (sigma_eq_iff b (sigma (p := p) b)).mp rfl with e | e
  · exact Or.inl ⟨e, edge_eq2_pos hfit hκ e⟩
  · exact Or.inr ⟨e, edge_eq2_neg hfit hκ e (Ne.symm hb)⟩

end Eq2

end O62Width.Pure
