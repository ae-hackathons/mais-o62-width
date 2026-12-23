import O62Width.Pure.Fourier

/-!
# E031: the linear algebra of one block (lemmas L7, L10)

The subspaces of `BLUEPRINT-E031.md`'s notation (the readout as a linear map, rows of a block,
`K_b`, `L_b`, `S_b`, `D_b`, `P_b`), and lemmas L7 (`one_kernel`) and L10 (`no_common_line`) of
`BLUEPRINT-E031.md` (lab experiment `E031-lean-check-e006-single-frequency`). Count.lean (L3, L8,
L9, L11) and Main.lean (L12) build on these definitions. L10 uses `Mixing.four_lines` from
E004 (`lab/homes/phase/experiments/E004-mixing/Cubic.lean`), copied here with credit.

## Notation

`p = 2m + 1` (instance `Fact (p = 2 * m + 1)`), pairs `b : Fin m` with frequency `fr b`, `σ` is
`O62Width.sigma`, `κ` assigns active units to pairs (`pure_assign`) and `block V κ b` is block `b`.

* `readout V : (Fin H → ℝ) →ₗ[ℝ] (ZMod p → ℝ)`, `v ↦ (c ↦ ∑ j, V c j * v j)`;
  `creadout V z` is the same sum on a complex vector.
* `rows B`: real vectors supported on a `Finset` `B`.
* `reImSpan z`: the real span of the real and imaginary parts of a complex vector `z`.
* `Zb`, `Wb`, `Tb`: on block `b`, `Z_j = F (x j) (fr b)`, `W_j = F (y j) (fr b)` and
  `T_j = F (x j) 0 + F (y j) 0`; all three are `0` off the block (`cut`).
* `Kb = ker V ⊓ rows B_b` (so `c_b = finrank ℝ (Kb V κ b)`), `Lb = V (rows B_b)`,
  `Sb = reImSpan (Z²)`, `Db = V (Sb)`, `Pb = reImSpan (c ↦ ch (−(fr b · c)))`.

## For later files

* Block facts: `Sb_le_rows`, `Kb_le_rows`, `Kb_le_ker`, `Db_le_Lb`, `finrank_Db_le_two`,
  `block_disjoint`, `rows_block_disjoint`, `rows_disjoint`.
* From L4: `one_le_finrank_Kb` (`c_b ≥ 1`), `map_reImSpan_ZW` (`V(ZW)` spans `P_b`),
  `reImSpan_ZWbar_le_Kb`, `finrank_Pb`, `Pb_inf_Pb`.
* From L6: `Db_eq_map_TZ` and `Db_le_Lb_sigma` (`D_a ≤ L_{σ a}` when `σ a ≠ a`).
* L7 `one_kernel`; L10 `no_common_line`, and its one-edge form `line_in_plane`.
* Linear algebra: `finrank_map_add_finrank_inf_ker` (rank-nullity on a subspace).

Nothing here needs `p` prime: the Fourier facts use only that `2` is invertible mod `p` (through
`fr_add_ne_zero`, `fr_inj`) and character orthogonality (`sum_ch_mul`), so composite `p`
(9, 15, 25, ...) is covered, including pairs with `gcd(fr b, p) > 1`.
-/

namespace O62Width.Pure

open Finset ComplexConjugate MAIS.O62.LowerBound Module

/-! ### Vectors supported on a set, and the real span of a complex vector -/

section General

variable {ι : Type*}

/-- `rows B`: the real vectors supported on `B` (zero off `B`). -/
def rows (B : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ j, j ∉ B → v j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv j hj
    simp [hu j hj, hv j hj]
  smul_mem' := by
    intro c v hv j hj
    simp [hv j hj]

lemma mem_rows {B : Finset ι} {v : ι → ℝ} : v ∈ rows B ↔ ∀ j, j ∉ B → v j = 0 := Iff.rfl

/-- Rows of disjoint sets are disjoint subspaces. -/
lemma rows_disjoint {B B' : Finset ι} (h : Disjoint B B') : Disjoint (rows B) (rows B') := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  funext j
  by_cases hj : j ∈ B
  · exact hv' j (Finset.disjoint_left.mp h hj)
  · exact hv j hj

/-- Rows grow with the set. -/
lemma rows_mono {B B' : Finset ι} (h : B ⊆ B') : rows B ≤ rows B' :=
  fun _ hv j hj => hv j fun h' => hj (h h')

/-- `reImSpan z`: the real span of the real and imaginary parts of a complex vector `z`. -/
def reImSpan (z : ι → ℂ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {fun j => (z j).re, fun j => (z j).im}

/-- A complex vector cut to `B`: `z` on `B`, `0` off it. -/
def cut [DecidableEq ι] (B : Finset ι) (z : ι → ℂ) : ι → ℂ := fun j => if j ∈ B then z j else 0

lemma re_mem_reImSpan (z : ι → ℂ) : (fun j => (z j).re) ∈ reImSpan z :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma im_mem_reImSpan (z : ι → ℂ) : (fun j => (z j).im) ∈ reImSpan z :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- `reImSpan z ≤ E` iff both parts of `z` lie in `E`. -/
lemma reImSpan_le {z : ι → ℂ} {E : Submodule ℝ (ι → ℝ)} :
    reImSpan z ≤ E ↔ (fun j => (z j).re) ∈ E ∧ (fun j => (z j).im) ∈ E := by
  rw [reImSpan, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  rfl

/-- Multiplying by a complex scalar stays in the real span of the parts. -/
lemma reImSpan_mul_le (w : ℂ) (z : ι → ℂ) : reImSpan (fun j => w * z j) ≤ reImSpan z := by
  rw [reImSpan_le]
  constructor
  · have e : (fun j => (w * z j).re) = w.re • (fun j => (z j).re) - w.im • (fun j => (z j).im) := by
      funext j
      simp [Complex.mul_re]
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ (re_mem_reImSpan z))
      (Submodule.smul_mem _ _ (im_mem_reImSpan z))
  · have e : (fun j => (w * z j).im) = w.re • (fun j => (z j).im) + w.im • (fun j => (z j).re) := by
      funext j
      simp [Complex.mul_im]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (im_mem_reImSpan z))
      (Submodule.smul_mem _ _ (re_mem_reImSpan z))

/-- Multiplying by a nonzero complex scalar keeps the real span of the parts. -/
lemma reImSpan_mul {w : ℂ} (hw : w ≠ 0) (z : ι → ℂ) : reImSpan (fun j => w * z j) = reImSpan z := by
  refine le_antisymm (reImSpan_mul_le w z) ?_
  have h := reImSpan_mul_le w⁻¹ (fun j => w * z j)
  simp only [← mul_assoc, inv_mul_cancel₀ hw, one_mul] at h
  exact h

/-- Conjugating keeps the real span of the parts. -/
lemma reImSpan_conj (z : ι → ℂ) : reImSpan (fun j => conj (z j)) = reImSpan z := by
  have h : ∀ z : ι → ℂ, reImSpan (fun j => conj (z j)) ≤ reImSpan z := by
    intro z
    rw [reImSpan_le]
    refine ⟨by simpa using re_mem_reImSpan z, ?_⟩
    have e : (fun j => (conj (z j)).im) = -(fun j => (z j).im) := by
      funext j
      simp
    rw [e]
    exact neg_mem (im_mem_reImSpan z)
  refine le_antisymm (h z) ?_
  simpa using h (fun j => conj (z j))

/-- A complex multiple of a real vector `σ` spans at most the line of `σ`. -/
lemma reImSpan_mul_ofReal_le (μ : ℂ) (σ : ι → ℝ) :
    reImSpan (fun j => μ * σ j) ≤ Submodule.span ℝ {σ} := by
  rw [reImSpan_le]
  constructor
  · have e : (fun j => (μ * σ j).re) = μ.re • σ := by
      funext j
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self σ)
  · have e : (fun j => (μ * σ j).im) = μ.im • σ := by
      funext j
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self σ)

/-- The zero vector spans nothing. -/
lemma reImSpan_zero : reImSpan (fun _ => (0 : ℂ) : ι → ℂ) = ⊥ := by
  rw [eq_bot_iff, reImSpan_le]
  refine ⟨?_, ?_⟩ <;> rw [Submodule.mem_bot] <;> funext j <;> simp

/-- A nonzero complex vector spans something. -/
lemma reImSpan_ne_bot {z : ι → ℂ} (hz : z ≠ 0) : reImSpan z ≠ ⊥ := by
  intro h
  apply hz
  have hre := re_mem_reImSpan z
  have him := im_mem_reImSpan z
  rw [h, Submodule.mem_bot] at hre him
  funext j
  exact Complex.ext (congrFun hre j) (congrFun him j)

/-- A complex vector that vanishes off `B` has its parts in `rows B`. -/
lemma reImSpan_le_rows {B : Finset ι} {z : ι → ℂ} (h : ∀ j, j ∉ B → z j = 0) :
    reImSpan z ≤ rows B := by
  rw [reImSpan_le]
  exact ⟨fun j hj => by simp [h j hj], fun j hj => by simp [h j hj]⟩

/-- If the parts of `w` lie in the real span of the parts of `z`, then `w = 𝒜 z` for one real
linear map `𝒜 = [a b; c d]` acting on (real part, imaginary part), the same at every index. -/
lemma exists_realLinear {z w : ι → ℂ} (h : reImSpan w ≤ reImSpan z) :
    ∃ a b c d : ℝ, ∀ j, (w j).re = a * (z j).re + b * (z j).im ∧
      (w j).im = c * (z j).re + d * (z j).im := by
  rw [reImSpan_le] at h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h.1
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp h.2
  refine ⟨a, b, c, d, fun j => ⟨?_, ?_⟩⟩
  · have e := congrFun hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    linarith
  · have e := congrFun hcd j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    linarith

/-- The real span of the two parts has dimension at most two. -/
lemma finrank_reImSpan_le [Finite ι] (z : ι → ℂ) : finrank ℝ (reImSpan z) ≤ 2 := by
  have h := finrank_range_le_card (R := ℝ) ![fun j => (z j).re, fun j => (z j).im]
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h
  exact h

/-- A line has dimension at most one. -/
lemma finrank_span_singleton_le_one (v : ι → ℝ) : finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := by
  have h := finrank_span_le_card (R := ℝ) ({v} : Set (ι → ℝ))
  simpa using h

/-! #### Vectors fixed by their values at a few representatives -/

/-- `repSub r μ`: the vectors `u` with `u j = μ j * u (r j)` for every `j`, so each entry is a
fixed multiple of the entry at a representative `r j`. -/
def repSub (r : ι → ι) (μ : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {u | ∀ j, u j = μ j * u (r j)}
  zero_mem' := fun j => by simp
  add_mem' := by
    intro u v hu hv j
    have h1 : u j = μ j * u (r j) := hu j
    have h2 : v j = μ j * v (r j) := hv j
    show u j + v j = μ j * (u (r j) + v (r j))
    linear_combination h1 + h2
  smul_mem' := by
    intro c u hu j
    have h1 : u j = μ j * u (r j) := hu j
    show c * u j = μ j * (c * u (r j))
    linear_combination c * h1

/-- If every representative with a nonzero factor lies in `R`, a vector of `repSub r μ` is fixed
by its values on `R`, so `repSub r μ` has dimension at most `#R`. -/
lemma finrank_repSub_le [Fintype ι] {r : ι → ι} {μ : ι → ℝ} (R : Finset ι)
    (hr : ∀ j, μ j = 0 ∨ r j ∈ R) : finrank ℝ (repSub r μ) ≤ R.card := by
  let ev : repSub r μ →ₗ[ℝ] (R → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : R → ι)).comp (repSub r μ).subtype
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hR : ∀ i ∈ R, u.1 i = 0 := fun i hi => congrFun hu ⟨i, hi⟩
    ext j
    rw [u.2 j]
    rcases hr j with h | h
    · simp [h]
    · simp [hR _ h]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-- A complex vector whose entries are the multiples `μ j` of its entries at `r j` has its parts in
`repSub r μ`. -/
lemma reImSpan_le_repSub {r : ι → ι} {μ : ι → ℝ} {z : ι → ℂ}
    (h : ∀ j, z j = (μ j : ℂ) * z (r j)) : reImSpan z ≤ repSub r μ := by
  rw [reImSpan_le]
  constructor
  · intro j
    simp only
    rw [h j, Complex.re_ofReal_mul]
  · intro j
    simp only
    rw [h j, Complex.im_ofReal_mul]

/-! #### Rank-nullity on a subspace -/

/-- Rank-nullity for a linear map restricted to a subspace `E`:
`dim f(E) + dim (E ∩ ker f) = dim E`. -/
lemma finrank_map_add_finrank_inf_ker {M N : Type} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (f : M →ₗ[ℝ] N) (E : Submodule ℝ M) :
    finrank ℝ (E.map f) + finrank ℝ (E ⊓ LinearMap.ker f : Submodule ℝ M) = finrank ℝ E := by
  have h := LinearMap.rank_map_add_rank_inf_ker f E
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

end General

/-! ### The readout as a linear map -/

section Readout

variable {p H : ℕ}

/-- The readout `V` as a real linear map, `v ↦ (c ↦ ∑ j, V c j * v j)`. -/
noncomputable def readout (V : ZMod p → Fin H → ℝ) : (Fin H → ℝ) →ₗ[ℝ] (ZMod p → ℝ) :=
  Matrix.mulVecLin (Matrix.of V)

@[simp] lemma readout_apply (V : ZMod p → Fin H → ℝ) (v : Fin H → ℝ) (c : ZMod p) :
    readout V v c = ∑ j, V c j * v j := rfl

/-- The readout on a complex vector, `c ↦ ∑ j, V c j * z j`. It acts on the real and imaginary
parts separately (`readout_re`, `readout_im`). -/
noncomputable def creadout (V : ZMod p → Fin H → ℝ) (z : Fin H → ℂ) : ZMod p → ℂ :=
  fun c => ∑ j, (V c j : ℂ) * z j

lemma readout_re (V : ZMod p → Fin H → ℝ) (z : Fin H → ℂ) :
    readout V (fun j => (z j).re) = fun c => (creadout V z c).re := by
  funext c
  simp [creadout, Complex.re_sum]

lemma readout_im (V : ZMod p → Fin H → ℝ) (z : Fin H → ℂ) :
    readout V (fun j => (z j).im) = fun c => (creadout V z c).im := by
  funext c
  simp [creadout, Complex.im_sum]

/-- The readout maps the real span of the parts of `z` onto that of `V z`. -/
lemma map_reImSpan (V : ZMod p → Fin H → ℝ) (z : Fin H → ℂ) :
    (reImSpan z).map (readout V) = reImSpan (creadout V z) := by
  rw [reImSpan, Submodule.map_span, Set.image_pair, readout_re, readout_im]
  rfl

/-- The complex readout of a vector cut to `B` is the sum over `B`. -/
lemma creadout_cut (V : ZMod p → Fin H → ℝ) (B : Finset (Fin H)) (g : Fin H → ℂ) (c : ZMod p) :
    creadout V (cut B g) c = ∑ j ∈ B, (V c j : ℂ) * g j := by
  simp only [creadout, cut, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Readout

/-! ### Complex numbers on one real line -/

section Lines

/-- `cdet z w = Re z · Im w − Im z · Re w`: zero iff `z` and `w` lie on one real line through `0`. -/
def cdet (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- If `cdet z w = 0` and `z ≠ 0`, then `w` is a real multiple of `z`. -/
lemma exists_real_of_cdet {z w : ℂ} (hz : z ≠ 0) (h : cdet z w = 0) : ∃ t : ℝ, w = t * z := by
  have hn : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.mpr hz).ne'
  refine ⟨(w.re * z.re + w.im * z.im) / (z.re * z.re + z.im * z.im), ?_⟩
  unfold cdet at h
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-z.im) * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination z.re * h

variable {ι : Type*}

/-- The directions of a complex vector: either four entries on pairwise distinct real lines, or
at most three nonzero representatives `R` such that every nonzero entry is on the line of one. -/
lemma four_or_three (z : ι → ℂ) :
    (∃ j₁ j₂ j₃ j₄ : ι, cdet (z j₁) (z j₂) ≠ 0 ∧ cdet (z j₁) (z j₃) ≠ 0 ∧
      cdet (z j₁) (z j₄) ≠ 0 ∧ cdet (z j₂) (z j₃) ≠ 0 ∧ cdet (z j₂) (z j₄) ≠ 0 ∧
      cdet (z j₃) (z j₄) ≠ 0) ∨
    ∃ R : Finset ι, R.card ≤ 3 ∧ ∀ j, z j = 0 ∨ ∃ i ∈ R, z i ≠ 0 ∧ cdet (z i) (z j) = 0 := by
  classical
  have hnz : ∀ {i j : ι}, cdet (z i) (z j) ≠ 0 → z j ≠ 0 := fun h e => h (by simp [cdet, e])
  by_cases h1 : ∃ j₁, z j₁ ≠ 0
  swap
  · push Not at h1
    exact Or.inr ⟨∅, by simp, fun j => Or.inl (h1 j)⟩
  obtain ⟨j₁, hz₁⟩ := h1
  by_cases h2 : ∃ j₂, cdet (z j₁) (z j₂) ≠ 0
  swap
  · push Not at h2
    exact Or.inr ⟨{j₁}, by simp, fun j => Or.inr ⟨j₁, by simp, hz₁, h2 j⟩⟩
  obtain ⟨j₂, h12⟩ := h2
  by_cases h3 : ∃ j₃, cdet (z j₁) (z j₃) ≠ 0 ∧ cdet (z j₂) (z j₃) ≠ 0
  swap
  · push Not at h3
    refine Or.inr ⟨{j₁, j₂}, Finset.card_le_two.trans (by norm_num), fun j => Or.inr ?_⟩
    by_cases h : cdet (z j₁) (z j) = 0
    · exact ⟨j₁, by simp, hz₁, h⟩
    · exact ⟨j₂, by simp, hnz h12, h3 j h⟩
  obtain ⟨j₃, h13, h23⟩ := h3
  by_cases h4 : ∃ j₄, cdet (z j₁) (z j₄) ≠ 0 ∧ cdet (z j₂) (z j₄) ≠ 0 ∧ cdet (z j₃) (z j₄) ≠ 0
  · obtain ⟨j₄, h14, h24, h34⟩ := h4
    exact Or.inl ⟨j₁, j₂, j₃, j₄, h12, h13, h14, h23, h24, h34⟩
  · push Not at h4
    refine Or.inr ⟨{j₁, j₂, j₃}, Finset.card_le_three, fun j => Or.inr ?_⟩
    by_cases ha : cdet (z j₁) (z j) = 0
    · exact ⟨j₁, by simp, hz₁, ha⟩
    by_cases hb : cdet (z j₂) (z j) = 0
    · exact ⟨j₂, by simp, hnz h12, hb⟩
    exact ⟨j₃, by simp, hnz h13, h4 j ha hb⟩

/-- **The algebraic core of L7 (E006 §1).** If every `Z_j²` lies on one real line (`ξ Z_j²` is
imaginary for a fixed `ξ ≠ 0`) and `Z conj W = δ r` with `r` real, then `Z W` is a fixed complex
multiple of a real vector: `Z_j W_j = Z_j² conj(Z_j conj W_j) / |Z_j|²`. -/
lemma mul_on_line (Z W : ι → ℂ) (r : ι → ℝ) {δ ξ : ℂ} (hξ : ξ ≠ 0)
    (hZW : ∀ j, Z j * conj (W j) = δ * r j) (hline : ∀ j, (ξ * Z j ^ 2).re = 0) :
    ∃ (μ : ℂ) (σ : ι → ℝ), ∀ j, Z j * W j = μ * σ j := by
  refine ⟨Complex.I * conj δ / ξ,
    fun j => (ξ * Z j ^ 2).im * r j / Complex.normSq (Z j), fun j => ?_⟩
  by_cases hz : Z j = 0
  · simp [hz]
  have hn : (Complex.normSq (Z j) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hz).ne'
  -- `ξ Z² = i · Im(ξ Z²)`, and the conjugate of `Z conj W = δ r`.
  have h2 : ξ * Z j ^ 2 = ((ξ * Z j ^ 2).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hline j]
  have h1 : conj (Z j) * W j = conj δ * r j := by
    have := congrArg conj (hZW j)
    simpa [mul_comm] using this
  have hN : (Complex.normSq (Z j) : ℂ) = Z j * conj (Z j) := (Complex.mul_conj _).symm
  push_cast
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hξ hn), hN]
  linear_combination (Complex.I * ((ξ * Z j ^ 2).im : ℂ)) * h1 + (conj (Z j) * W j) * h2

/-- **W scales with Z inside a direction (E006, L10's three-direction case).** If
`Z_j conj W_j = 𝒰 (Z_j²)` for one real linear map `𝒰 = [a b; c d]`, and `Z_j = t Z_i ≠ 0`
with `t` real, then `W_j = t W_i`. -/
lemma scale_of_realLinear {Z W : ι → ℂ} {a b c d : ℝ}
    (hU : ∀ j, (Z j * conj (W j)).re = a * (Z j ^ 2).re + b * (Z j ^ 2).im ∧
      (Z j * conj (W j)).im = c * (Z j ^ 2).re + d * (Z j ^ 2).im)
    {i j : ι} {t : ℝ} (hj : Z j ≠ 0) (hji : Z j = t * Z i) : W j = t * W i := by
  have hsq : Z j ^ 2 = (t ^ 2 : ℝ) * Z i ^ 2 := by rw [hji]; push_cast; ring
  have hU' : Z j * conj (W j) = (t ^ 2 : ℝ) * (Z i * conj (W i)) := by
    apply Complex.ext
    · rw [(hU j).1, hsq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
        (hU i).1]
      ring
    · rw [(hU j).2, hsq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        (hU i).2]
      ring
  have hti : (t : ℂ) * Z i ≠ 0 := hji ▸ hj
  have hc : conj (W j) = t * conj (W i) := by
    apply mul_left_cancel₀ hti
    rw [← hji, hU', hji]
    push_cast
    ring
  have := congrArg conj hc
  simpa using this

end Lines

/-! ### E004's cubic lemma

Copied from `Mixing.four_lines` (E004, `lab/homes/phase/experiments/E004-mixing/Cubic.lean`),
unchanged except for the namespace: a real matrix `[a b; c d]` acting on `(Re z², Im z²)` whose
cubic `Q(z) = det(𝒯(z²), z)` vanishes on four distinct real lines is zero. -/

namespace Mixing

/-- The plane `ℝ²`, standing for `ℂ`. -/
abbrev Plane := ℝ × ℝ

/-- The determinant of two vectors of the plane. -/
noncomputable def det (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

/-- The real matrix `[a b; c d]` acting on the real and imaginary parts of `z²`. -/
noncomputable def sqMap (a b c d : ℝ) (p : Plane) : Plane :=
  (a * (p.1 ^ 2 - p.2 ^ 2) + b * (2 * p.1 * p.2), c * (p.1 ^ 2 - p.2 ^ 2) + d * (2 * p.1 * p.2))

/-- The homogeneous cubic `det(𝒯(z²), z)`. -/
noncomputable def Q (a b c d : ℝ) (p : Plane) : ℝ := det (sqMap a b c d p) p

/-- Homogeneous cubic interpolation cleared of denominators (E004). -/
lemma interpolate (a b c d : ℝ) (p q r s t : Plane) :
    Q a b c d t * (det p q * det p r * det p s * det q r * det q s * det r s) =
      Q a b c d p * (det t q * det t r * det t s * det q r * det q s * det r s)
    - Q a b c d q * (det t p * det t r * det t s * det p r * det p s * det r s)
    + Q a b c d r * (det t p * det t q * det t s * det p q * det p s * det q s)
    - Q a b c d s * (det t p * det t q * det t r * det p q * det p r * det q r) := by
  simp only [Q, det, sqMap]
  ring

/-- **E004's cubic lemma.** If `Q` vanishes at four points on pairwise distinct lines through
the origin, then the matrix is zero. -/
theorem four_lines (a b c d : ℝ) (p q r s : Plane)
    (pq : det p q ≠ 0) (pr : det p r ≠ 0) (ps : det p s ≠ 0)
    (qr : det q r ≠ 0) (qs : det q s ≠ 0) (rs : det r s ≠ 0)
    (hp : Q a b c d p = 0) (hq : Q a b c d q = 0)
    (hr : Q a b c d r = 0) (hs : Q a b c d s = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h (t : Plane) : Q a b c d t = 0 := by
    have eq := interpolate a b c d p q r s t
    rw [hp, hq, hr, hs] at eq
    simp only [zero_mul, sub_zero, add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero pq pr) ps) qr) qs) rs)
  have h1 := h (1, 0)
  have hi := h (0, 1)
  have hu := h (1, 1)
  have hv := h (1, -1)
  norm_num [Q, det, sqMap] at h1 hi hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hi
  · linear_combination hu / 4 + hv / 4
  · exact h1
  · linear_combination hv / 4 - hu / 4

/-- `Mixing.det` on the parts of two complex numbers is `cdet`. -/
lemma det_eq_cdet (z w : ℂ) : det (z.re, z.im) (w.re, w.im) = cdet z w := rfl

end Mixing

/-! ### The frequency planes -/

section Plane

variable {p : ℕ} [NeZero p]

/-- `plane k`: the real plane of the cosine and sine at frequency `k`,
the real span of `Re, Im of c ↦ ch (−(k c))`. -/
noncomputable def plane (k : ZMod p) : Submodule ℝ (ZMod p → ℝ) :=
  reImSpan fun c => ch (-(k * c))

/-- `F` is real-linear in the table. -/
lemma F_lin (s t : ℝ) (u v : ZMod p → ℝ) (k : ZMod p) :
    F (s • u + t • v) k = s * F u k + t * F v k := by
  simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Orthogonality in product form: `∑_c e(−hc) e(−kc) = p [h + k = 0]`. -/
lemma sum_ch_mul_ch (h k : ZMod p) :
    ∑ c : ZMod p, ch (-(h * c)) * ch (-(k * c)) = if h + k = 0 then (p : ℂ) else 0 := by
  rw [← sum_ch_neg_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ch_add]
  congr 1
  ring

/-- `F` of the cosine at `h`, read at `k`. -/
lemma F_re_ch (h k : ZMod p) :
    F (fun c => (ch (-(h * c))).re) k =
      ((if h + k = 0 then (p : ℂ) else 0) + (if -h + k = 0 then (p : ℂ) else 0)) / 2 := by
  have e : ∀ c : ZMod p, (((ch (-(h * c))).re : ℝ) : ℂ) =
      (ch (-(h * c)) + ch (-(-h * c))) / 2 := by
    intro c
    rw [Complex.re_eq_add_conj, ← ch_neg]
    congr 3
    ring
  simp only [F, e, add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
    sum_ch_mul_ch]

/-- `F` of the sine at `h`, read at `k`. -/
lemma F_im_ch (h k : ZMod p) :
    F (fun c => (ch (-(h * c))).im) k =
      ((if h + k = 0 then (p : ℂ) else 0) - (if -h + k = 0 then (p : ℂ) else 0)) /
        (2 * Complex.I) := by
  have e : ∀ c : ZMod p, (((ch (-(h * c))).im : ℝ) : ℂ) =
      (ch (-(h * c)) - ch (-(-h * c))) / (2 * Complex.I) := by
    intro c
    rw [Complex.im_eq_sub_conj, ← ch_neg]
    congr 3
    ring
  simp only [F, e, sub_div, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
    sum_ch_mul_ch]

/-- On its own plane, `F · k` reads off the coordinates: `F (s cos + t sin) k = (p/2)(s + i t)`.
Needs `2k ≠ 0`. -/
lemma F_plane_self {k : ZMod p} (hk : k + k ≠ 0) (s t : ℝ) :
    F (s • (fun c => (ch (-(k * c))).re) + t • (fun c => (ch (-(k * c))).im)) k =
      (p : ℂ) / 2 * (s + t * Complex.I) := by
  rw [F_lin, F_re_ch, F_im_ch, ite_eq_right hk, ite_eq_left (neg_add_cancel k)]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Off its plane, `F · k` vanishes: for `h ≠ ±k`, `F (s cos_h + t sin_h) k = 0`. -/
lemma F_plane_other {h k : ZMod p} (h1 : h + k ≠ 0) (h2 : -h + k ≠ 0) (s t : ℝ) :
    F (s • (fun c => (ch (-(h * c))).re) + t • (fun c => (ch (-(h * c))).im)) k = 0 := by
  rw [F_lin, F_re_ch, F_im_ch, ite_eq_right h1, ite_eq_right h2]
  simp

/-- The cosine and sine at `k` are independent when `2k ≠ 0`. -/
lemma plane_indep {k : ZMod p} (hk : k + k ≠ 0) :
    LinearIndependent ℝ ![fun c => (ch (-(k * c))).re, fun c => (ch (-(k * c))).im] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e := F_plane_self hk s t
  rw [hst] at e
  have hp : (p : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) two_ne_zero
  have h0 : F (0 : ZMod p → ℝ) k = 0 := by simp [F]
  rw [h0, eq_comm, mul_eq_zero, or_iff_right hp] at e
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp at hre him
  exact ⟨hre, him⟩

/-- **`P_k` is a plane**: `finrank ℝ (plane k) = 2` when `2k ≠ 0`. -/
lemma finrank_plane {k : ZMod p} (hk : k + k ≠ 0) : finrank ℝ (plane k) = 2 := by
  rw [plane, reImSpan, ← Matrix.range_cons_cons_empty _ _ ![], finrank_span_eq_card (plane_indep hk),
    Fintype.card_fin]

/-- **Distinct planes are independent** (character orthogonality): `P_k ∩ P_h = 0` when
`2k ≠ 0` and `h ≠ ±k`. -/
lemma plane_inf_plane {h k : ZMod p} (hk : k + k ≠ 0) (h1 : h + k ≠ 0) (h2 : -h + k ≠ 0) :
    plane k ⊓ plane h = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hv, hv'⟩
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hv
  obtain ⟨s', t', e⟩ := Submodule.mem_span_pair.mp hv'
  have e1 := F_plane_self hk s t
  rw [← e, F_plane_other h1 h2] at e1
  have hp : (p : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) two_ne_zero
  rw [eq_comm, mul_eq_zero, or_iff_right hp] at e1
  have hre := congrArg Complex.re e1
  have him := congrArg Complex.im e1
  simp at hre him
  rw [Submodule.mem_bot, hre, him, zero_smul, zero_smul, add_zero]

end Plane

/-! ### The subspaces of one block -/

section BlockDefs

variable {p m H : ℕ}

/-- `Z` on block `b`: `Z_j = F (x j) (fr b)` for `j` in the block, `0` off it. -/
noncomputable def Zb [NeZero p] (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (x : Fin H → ZMod p → ℝ)
    (b : Fin m) : Fin H → ℂ :=
  cut (block V κ b) fun j => F (x j) (fr b)

/-- `W` on block `b`: `W_j = F (y j) (fr b)` for `j` in the block, `0` off it. -/
noncomputable def Wb [NeZero p] (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (y : Fin H → ZMod p → ℝ)
    (b : Fin m) : Fin H → ℂ :=
  cut (block V κ b) fun j => F (y j) (fr b)

/-- `T` on block `b`: `T_j = F (x j) 0 + F (y j) 0` (the sum of the two means, times `p`; real)
for `j` in the block, `0` off it. -/
noncomputable def Tb [NeZero p] (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (x y : Fin H → ZMod p → ℝ)
    (b : Fin m) : Fin H → ℂ :=
  cut (block V κ b) fun j => F (x j) 0 + F (y j) 0

/-- `K_b = ker V ⊓ rows B_b`, the block's readout kernel. `c_b = finrank ℝ (Kb V κ b)`. -/
noncomputable def Kb (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (b : Fin m) :
    Submodule ℝ (Fin H → ℝ) :=
  LinearMap.ker (readout V) ⊓ rows (block V κ b)

/-- `L_b = V (rows B_b)`, the block's readout image. -/
noncomputable def Lb (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (b : Fin m) :
    Submodule ℝ (ZMod p → ℝ) :=
  (rows (block V κ b)).map (readout V)

/-- `S_b = span_ℝ {Re Z², Im Z²}` on block `b` (a subspace of `rows B_b`, `Sb_le_rows`). -/
noncomputable def Sb [NeZero p] (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (x : Fin H → ZMod p → ℝ)
    (b : Fin m) : Submodule ℝ (Fin H → ℝ) :=
  reImSpan fun j => Zb V κ x b j ^ 2

/-- `D_b = V (S_b)`. -/
noncomputable def Db [NeZero p] (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (x : Fin H → ZMod p → ℝ)
    (b : Fin m) : Submodule ℝ (ZMod p → ℝ) :=
  (Sb V κ x b).map (readout V)

/-- `P_b`: the plane of frequency `fr b` on the output index. -/
noncomputable def Pb [NeZero p] (b : Fin m) : Submodule ℝ (ZMod p → ℝ) :=
  plane (fr b)

end BlockDefs

/-! ### Facts about one block that need no fit -/

section BlockFacts

variable {p m H : ℕ} [NeZero p]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

lemma cut_of_not_mem {B : Finset (Fin H)} {g : Fin H → ℂ} {j : Fin H} (hj : j ∉ B) :
    cut B g j = 0 :=
  ite_eq_right hj

/-- `S_b ≤ rows B_b`. -/
lemma Sb_le_rows (b : Fin m) : Sb V κ x b ≤ rows (block V κ b) :=
  reImSpan_le_rows fun j hj => by simp [Zb, cut_of_not_mem hj]

omit [NeZero p] in
lemma Kb_le_rows (b : Fin m) : Kb V κ b ≤ rows (block V κ b) := inf_le_right

omit [NeZero p] in
lemma Kb_le_ker (b : Fin m) : Kb V κ b ≤ LinearMap.ker (readout V) := inf_le_left

/-- `D_b ≤ L_b`. -/
lemma Db_le_Lb (b : Fin m) : Db V κ x b ≤ Lb V κ b := Submodule.map_mono (Sb_le_rows b)

/-- `D_b` is the real span of the parts of `V (Z²)`. -/
lemma Db_eq_reImSpan (b : Fin m) :
    Db V κ x b = reImSpan (creadout V fun j => Zb V κ x b j ^ 2) :=
  map_reImSpan V _

/-- `D_b` has dimension at most two. -/
lemma finrank_Db_le_two (b : Fin m) : finrank ℝ (Db V κ x b) ≤ 2 := by
  rw [Db_eq_reImSpan]
  exact finrank_reImSpan_le _

omit [NeZero p] in
/-- Blocks of distinct pairs are disjoint. -/
lemma block_disjoint {b b' : Fin m} (h : b ≠ b') : Disjoint (block V κ b) (block V κ b') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact h ((mem_block.mp hj).2.symm.trans (mem_block.mp hj').2)

omit [NeZero p] in
/-- Rows of distinct blocks are disjoint subspaces. -/
lemma rows_block_disjoint {b b' : Fin m} (h : b ≠ b') :
    Disjoint (rows (block V κ b)) (rows (block V κ b')) :=
  rows_disjoint (block_disjoint h)

/-- `F f 0 = ∑ f` is real. -/
lemma conj_F_zero (f : ZMod p → ℝ) : conj (F f 0) = F f 0 := by
  have h := F_neg f 0
  rw [neg_zero] at h
  exact h.symm

/-- `T` is real. -/
lemma conj_Tb (b : Fin m) (j : Fin H) : conj (Tb V κ x y b j) = Tb V κ x y b j := by
  unfold Tb cut
  split_ifs
  · rw [map_add, conj_F_zero, conj_F_zero]
  · exact map_zero _

lemma Tb_im (b : Fin m) (j : Fin H) : (Tb V κ x y b j).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_Tb b j)

/-! The block products, cut to the block. -/

lemma Zb_sq (b : Fin m) : (fun j => Zb V κ x b j ^ 2) =
    cut (block V κ b) fun j => F (x j) (fr b) ^ 2 := by
  funext j
  simp only [Zb, cut]
  split_ifs <;> simp

lemma Zb_mul_Wb (b : Fin m) : (fun j => Zb V κ x b j * Wb V κ y b j) =
    cut (block V κ b) fun j => F (x j) (fr b) * F (y j) (fr b) := by
  funext j
  simp only [Zb, Wb, cut]
  split_ifs <;> simp

lemma Zb_mul_conj_Wb (b : Fin m) : (fun j => Zb V κ x b j * conj (Wb V κ y b j)) =
    cut (block V κ b) fun j => F (x j) (fr b) * conj (F (y j) (fr b)) := by
  funext j
  simp only [Zb, Wb, cut]
  split_ifs <;> simp

lemma Tb_mul_Zb (b : Fin m) : (fun j => Tb V κ x y b j * Zb V κ x b j) =
    cut (block V κ b) fun j => (F (x j) 0 + F (y j) 0) * F (x j) (fr b) := by
  funext j
  simp only [Tb, Zb, cut]
  split_ifs <;> simp

/-- The parts of `T Z` lie in the block's rows. -/
lemma reImSpan_TZ_le_rows (b : Fin m) :
    reImSpan (fun j => Tb V κ x y b j * Zb V κ x b j) ≤ rows (block V κ b) :=
  reImSpan_le_rows fun j hj => by simp [Tb, cut_of_not_mem hj]

end BlockFacts

/-! ### Facts about one block of an exact fit (from L4 and L6) -/

section FitFacts

variable {p m H : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

/-- `P_b` is a plane. -/
lemma finrank_Pb (b : Fin m) : finrank ℝ (Pb (p := p) b) = 2 :=
  finrank_plane (fr_add_ne_zero hpm.out b b)

/-- The planes of distinct pairs are independent: `P_b ∩ P_b' = 0`. -/
lemma Pb_inf_Pb {b b' : Fin m} (h : b ≠ b') : Pb (p := p) b ⊓ Pb b' = ⊥ :=
  plane_inf_plane (fr_add_ne_zero hpm.out b b) (fr_add_ne_zero hpm.out b' b)
    (fun e => h (fr_inj hpm.out (by linear_combination e)))

/-- **L4 in vector form**: `V (Z W) = (p/2) e(−fr b ·)`. -/
lemma creadout_ZW (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) :
    creadout V (fun j => Zb V κ x b j * Wb V κ y b j) = fun c => (p : ℂ) / 2 * ch (-(fr b * c)) := by
  funext c
  rw [Zb_mul_Wb, creadout_cut]
  exact (block_eq1 hfit hκ b c).1

/-- **L4 in vector form**: `V (Z conj W) = 0`. -/
lemma creadout_ZWbar (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) : creadout V (fun j => Zb V κ x b j * conj (Wb V κ y b j)) = fun _ => 0 := by
  funext c
  rw [Zb_mul_conj_Wb, creadout_cut]
  exact (block_eq1 hfit hκ b c).2

/-- From L4: the readout maps the parts of `Z W` onto `P_b`. -/
lemma map_reImSpan_ZW (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) :
    (reImSpan fun j => Zb V κ x b j * Wb V κ y b j).map (readout V) = Pb b := by
  rw [map_reImSpan, creadout_ZW hfit hκ, Pb, plane]
  exact reImSpan_mul (div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) two_ne_zero) _

/-- From L4: the parts of `Z conj W` lie in `K_b`. -/
lemma reImSpan_ZWbar_le_Kb (hfit : IsExactFitP p H x y V)
    (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) (b : Fin m) :
    reImSpan (fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≤ Kb V κ b := by
  refine le_inf ?_ ?_
  · rw [LinearMap.le_ker_iff_map, map_reImSpan, creadout_ZWbar hfit hκ]
    exact reImSpan_zero
  · exact reImSpan_le_rows fun j hj => by simp [Zb, cut_of_not_mem hj]

/-- From L4: `Z conj W ≠ 0` on every block. -/
lemma ZWbar_ne_zero (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) : (fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≠ 0 := by
  obtain ⟨j, hj, hz, hw⟩ := exists_block_ne_zero hfit hκ b
  intro h
  have e := congrFun h j
  simp only [Zb, Wb, cut, ite_eq_left hj, Pi.zero_apply, mul_eq_zero, map_eq_zero] at e
  exact e.elim hz hw

/-- From L4: `c_b ≥ 1`, through the parts of `Z conj W`. -/
lemma one_le_finrank_Kb (hfit : IsExactFitP p H x y V)
    (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) (b : Fin m) : 1 ≤ finrank ℝ (Kb V κ b) := by
  have h := Submodule.finrank_mono (reImSpan_ZWbar_le_Kb hfit hκ b)
  have h0 : finrank ℝ (reImSpan fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≠ 0 := fun e =>
    reImSpan_ne_bot (ZWbar_ne_zero hfit hκ b) (Submodule.finrank_eq_zero.mp e)
  omega

/-- **L6 in subspace form.** For a pair `a` not fixed by `σ`,
`D_a = V (span {Re TZ, Im TZ})` with `T, Z` on block `σ a`. -/
lemma Db_eq_map_TZ (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {a : Fin m} (ha : sigma (p := p) a ≠ a) :
    Db V κ x a = (reImSpan fun j => Tb V κ x y (sigma (p := p) a) j *
      Zb V κ x (sigma (p := p) a) j).map (readout V) := by
  rw [Db, Sb, map_reImSpan, map_reImSpan]
  rcases edge_eq2 hfit hκ ha with ⟨-, he⟩ | ⟨-, he⟩
  · have e : creadout V (fun j => Zb V κ x a j ^ 2) = fun c => (-2 : ℂ) *
        creadout V (fun j => Tb V κ x y (sigma (p := p) a) j * Zb V κ x (sigma (p := p) a) j) c := by
      funext c
      rw [Zb_sq, Tb_mul_Zb, creadout_cut, creadout_cut]
      linear_combination he c
    rw [e, reImSpan_mul (by norm_num)]
  · have e : creadout V (fun j => Zb V κ x a j ^ 2) = fun c => (-2 : ℂ) * conj
        (creadout V (fun j => Tb V κ x y (sigma (p := p) a) j * Zb V κ x (sigma (p := p) a) j) c) := by
      funext c
      rw [Zb_sq, Tb_mul_Zb, creadout_cut, creadout_cut, map_sum]
      have hT : ∀ j, conj ((V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * F (x j) (fr (sigma (p := p) a)))) =
          (V c j : ℂ) * ((F (x j) 0 + F (y j) 0) * conj (F (x j) (fr (sigma (p := p) a)))) := by
        intro j
        rw [map_mul, map_mul, Complex.conj_ofReal, map_add, conj_F_zero, conj_F_zero]
      simp_rw [hT]
      linear_combination he c
    rw [e, reImSpan_mul (by norm_num), reImSpan_conj]

/-- `D_a ≤ L_{σ a}` for a pair `a` not fixed by `σ` (from L6): with `D_a ≤ L_a`, the relation
tuple `(v at a, −v at σ a)` of L9 exists for every `v ∈ D_a`. -/
lemma Db_le_Lb_sigma (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {a : Fin m} (ha : sigma (p := p) a ≠ a) : Db V κ x a ≤ Lb V κ (sigma (p := p) a) := by
  rw [Db_eq_map_TZ hfit hκ ha]
  exact Submodule.map_mono (reImSpan_TZ_le_rows _)

end FitFacts

/-! ### L7 and L10 -/

section Main

variable {p m H : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

/-- **L7 (`one_kernel`, E006 §1).** If block `b`'s kernel is a line (`c_b = 1`), then `Re Z²`
and `Im Z²` are independent (`finrank S_b = 2`) and `D_b ≠ 0`.

Proof: write `K_b = ℝ r`; by L4 `Z conj W = δ r`. If the parts of `Z²` were dependent, every
`Z_j²` would lie on one real line, and then so would every `Z_j W_j` (`mul_on_line`). The readout
would then map the parts of `Z W` into a line, but by L4 it maps them onto the plane `P_b`.
If `D_b = 0` then `S_b ≤ K_b`, so `finrank S_b ≤ 1`. -/
theorem one_kernel (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) (hc : finrank ℝ (Kb V κ b) = 1) :
    finrank ℝ (Sb V κ x b) = 2 ∧ Db V κ x b ≠ ⊥ := by
  have hS : finrank ℝ (Sb V κ x b) = 2 := by
    have hli : LinearIndependent ℝ
        ![fun j => (Zb V κ x b j ^ 2).re, fun j => (Zb V κ x b j ^ 2).im] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_contra hne
      -- `K_b` is a line `ℝ r`, and the parts of `Z conj W` lie on it: `Z conj W = δ r`.
      obtain ⟨r, -, hr⟩ := finrank_eq_one_iff'.mp hc
      have hK := reImSpan_le.mp (reImSpan_ZWbar_le_Kb hfit hκ b)
      obtain ⟨α, hα⟩ := hr ⟨_, hK.1⟩
      obtain ⟨β, hβ⟩ := hr ⟨_, hK.2⟩
      have hZW : ∀ j, Zb V κ x b j * conj (Wb V κ y b j) =
          (⟨α, β⟩ : ℂ) * (((r : Fin H → ℝ) j : ℝ) : ℂ) := by
        intro j
        have e1 := congrFun (congrArg Subtype.val hα) j
        have e2 := congrFun (congrArg Subtype.val hβ) j
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at e1 e2
        apply Complex.ext
        · rw [← e1]
          simp
        · rw [← e2]
          simp
      -- The dependence says `Re((s − i t) Z_j²) = 0` for every `j`.
      have hξ : (⟨s, -t⟩ : ℂ) ≠ 0 := by
        intro h
        apply hne
        have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.im h
        simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero] at h1 h2
        exact ⟨h1, h2⟩
      have hline : ∀ j, ((⟨s, -t⟩ : ℂ) * Zb V κ x b j ^ 2).re = 0 := by
        intro j
        have e := congrFun hst j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
        simp only [Complex.mul_re]
        linarith
      -- So `Z W` lies on one real line, and its image cannot be the plane `P_b`.
      obtain ⟨μ, σ, hμ⟩ := mul_on_line _ _ _ hξ hZW hline
      have h1 : reImSpan (fun j => Zb V κ x b j * Wb V κ y b j) ≤ Submodule.span ℝ {σ} := by
        have e : (fun j => Zb V κ x b j * Wb V κ y b j) = fun j => μ * σ j := funext hμ
        rw [e]
        exact reImSpan_mul_ofReal_le μ σ
      have h2 := Submodule.finrank_map_le (readout V)
        (reImSpan fun j => Zb V κ x b j * Wb V κ y b j)
      rw [map_reImSpan_ZW hfit hκ, finrank_Pb] at h2
      have h3 := (Submodule.finrank_mono h1).trans (finrank_span_singleton_le_one σ)
      omega
    rw [Sb, reImSpan, ← Matrix.range_cons_cons_empty _ _ ![], finrank_span_eq_card hli,
      Fintype.card_fin]
  refine ⟨hS, fun hD => ?_⟩
  have hle : Sb V κ x b ≤ Kb V κ b := le_inf (LinearMap.le_ker_iff_map.mpr hD) (Sb_le_rows b)
  have := Submodule.finrank_mono hle
  omega

omit hpm in
/-- With `c_b = 1`, `finrank S_b = 2` and `finrank D_b ≤ 1`, the block's kernel lies in `S_b`:
`S_b + K_b` maps into `D_b` with kernel inside `K_b`, so it has dimension at most two. -/
lemma Kb_le_Sb {b : Fin m} (hS : finrank ℝ (Sb V κ x b) = 2) (hc : finrank ℝ (Kb V κ b) = 1)
    (hD : finrank ℝ (Db V κ x b) ≤ 1) : Kb V κ b ≤ Sb V κ x b := by
  have h1 := finrank_map_add_finrank_inf_ker (readout V) (Sb V κ x b ⊔ Kb V κ b)
  have h2 : (Sb V κ x b ⊔ Kb V κ b).map (readout V) ≤ Db V κ x b := by
    rw [Submodule.map_sup, LinearMap.le_ker_iff_map.mp (Kb_le_ker b), sup_bot_eq]
    rfl
  have h3 : (Sb V κ x b ⊔ Kb V κ b) ⊓ LinearMap.ker (readout V) ≤ Kb V κ b :=
    fun v hv => ⟨hv.2, sup_le (Sb_le_rows b) (Kb_le_rows b) hv.1⟩
  have h4 := Submodule.finrank_mono h2
  have h5 := Submodule.finrank_mono h3
  have h6 : Sb V κ x b = Sb V κ x b ⊔ Kb V κ b :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  rw [h6]
  exact le_sup_right

omit hpm in
/-- Once `K_b ≤ S_b`, a subspace of the block's rows that the readout sends into `D_b` lies in
`S_b` (so `S_b = V⁻¹(D_b) ∩ rows B_b`). -/
lemma le_Sb_of_map_le {b : Fin m} {E : Submodule ℝ (Fin H → ℝ)} (hE : E ≤ rows (block V κ b))
    (hmap : E.map (readout V) ≤ Db V κ x b) (hK : Kb V κ b ≤ Sb V κ x b) : E ≤ Sb V κ x b := by
  intro u hu
  obtain ⟨s, hs, hsu⟩ := Submodule.mem_map.mp (hmap (Submodule.mem_map_of_mem hu))
  have hk : u - s ∈ Kb V κ b :=
    ⟨LinearMap.mem_ker.mpr (by rw [map_sub, hsu, sub_self]), sub_mem (hE hu) (Sb_le_rows b hs)⟩
  simpa using add_mem (hK hk) hs

/-- **L10 at one edge (E006, "Why a common line cannot save a dimension").** Let `a` be a pair
not fixed by `σ`, with `c_a = c_{σ a} = 1`, `D_a ≤ D_{σ a}` and `D_{σ a}` at most a line. Then
`D_{σ a} ≤ P_{σ a}`.

On block `b = σ a`, `S_b = V⁻¹(D_b) ∩ rows B_b` contains `K_b` and, by L6, the parts of `T Z`; so
`T Z = 𝒯(Z²)` and `Z conj W = 𝒰(Z²)` for real linear maps `𝒯, 𝒰`. If the nonzero `Z_j` take four
real directions, E004's cubic lemma gives `𝒯 = 0`, so `T Z = 0` and `D_a = 0`, against L7 at `a`.
Otherwise `W` scales with `Z` in each direction, so `Z², Z W` span at most three dimensions, one
of them (`Z conj W`) in the kernel; the image is at most a plane and contains `P_b` (L4), so it is
`P_b`, and it contains `D_b`. -/
theorem line_in_plane (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {a : Fin m} (ha : sigma (p := p) a ≠ a)
    (hca : finrank ℝ (Kb V κ a) = 1) (hcb : finrank ℝ (Kb V κ (sigma (p := p) a)) = 1)
    (hDa : Db V κ x a ≤ Db V κ x (sigma (p := p) a))
    (hDb : finrank ℝ (Db V κ x (sigma (p := p) a)) ≤ 1) :
    Db V κ x (sigma (p := p) a) ≤ Pb (sigma (p := p) a) := by
  set b := sigma (p := p) a with hb
  obtain ⟨hSb, -⟩ := one_kernel hfit hκ b hcb
  obtain ⟨-, hDa0⟩ := one_kernel hfit hκ a hca
  have hK := Kb_le_Sb hSb hcb hDb
  -- `T Z` and `Z conj W` are real-linear images of `Z²` on block `b`.
  have hTZ : reImSpan (fun j => Tb V κ x y b j * Zb V κ x b j) ≤ Sb V κ x b :=
    le_Sb_of_map_le (reImSpan_TZ_le_rows b) (by rw [← Db_eq_map_TZ hfit hκ ha]; exact hDa) hK
  have hU : reImSpan (fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≤ Sb V κ x b :=
    (reImSpan_ZWbar_le_Kb hfit hκ b).trans hK
  obtain ⟨a₁, b₁, c₁, d₁, hT⟩ := exists_realLinear hTZ
  obtain ⟨a₂, b₂, c₂, d₂, hUj⟩ := exists_realLinear hU
  rcases four_or_three (Zb V κ x b) with
    ⟨j₁, j₂, j₃, j₄, h12, h13, h14, h23, h24, h34⟩ | ⟨R, hR, hRj⟩
  · -- Four directions: the cubic `det(𝒯(z²), z)` vanishes on four lines, so `𝒯 = 0`.
    exfalso
    have hQ : ∀ j, Mixing.Q a₁ b₁ c₁ d₁ ((Zb V κ x b j).re, (Zb V κ x b j).im) = 0 := by
      intro j
      obtain ⟨e1, e2⟩ := hT j
      have hTi : (Tb V κ x y b j).im = 0 := Tb_im b j
      simp only [Complex.mul_re, Complex.mul_im, hTi, zero_mul, sub_zero, add_zero,
        pow_two] at e1 e2
      simp only [Mixing.Q, Mixing.det, Mixing.sqMap]
      linear_combination (-(Zb V κ x b j).im) * e1 + (Zb V κ x b j).re * e2
    have hd : ∀ i j, cdet (Zb V κ x b i) (Zb V κ x b j) ≠ 0 →
        Mixing.det ((Zb V κ x b i).re, (Zb V κ x b i).im)
          ((Zb V κ x b j).re, (Zb V κ x b j).im) ≠ 0 := fun i j h => by
      rwa [Mixing.det_eq_cdet]
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Mixing.four_lines a₁ b₁ c₁ d₁ _ _ _ _ (hd _ _ h12) (hd _ _ h13)
      (hd _ _ h14) (hd _ _ h23) (hd _ _ h24) (hd _ _ h34) (hQ j₁) (hQ j₂) (hQ j₃) (hQ j₄)
    -- So `T Z = 0` on block `b`, and by L6 `D_a = 0`, against L7 at `a`.
    have h0 : (fun j => Tb V κ x y b j * Zb V κ x b j) = fun _ => 0 := by
      funext j
      obtain ⟨e1, e2⟩ := hT j
      apply Complex.ext
      · rw [e1]
        simp
      · rw [e2]
        simp
    apply hDa0
    rw [Db_eq_map_TZ hfit hκ ha, h0, reImSpan_zero, Submodule.map_bot]
  · -- At most three directions: `W` scales with `Z` inside each direction, so every vector of
    -- `S_b + span{Re ZW, Im ZW}` is fixed by its values at the (at most three) representatives.
    have hrep : ∀ j, ∃ i : Fin H, ∃ μ : ℝ, (μ = 0 ∨ i ∈ R) ∧
        Zb V κ x b j ^ 2 = (μ : ℂ) * Zb V κ x b i ^ 2 ∧
        Zb V κ x b j * Wb V κ y b j = (μ : ℂ) * (Zb V κ x b i * Wb V κ y b i) := by
      intro j
      by_cases hz : Zb V κ x b j = 0
      · exact ⟨j, 0, Or.inl rfl, by simp [hz], by simp [hz]⟩
      obtain ⟨i, hi, hzi, hdet⟩ := (hRj j).resolve_left hz
      obtain ⟨t, ht⟩ := exists_real_of_cdet hzi hdet
      have hw := scale_of_realLinear hUj hz ht
      refine ⟨i, t ^ 2, Or.inr hi, ?_, ?_⟩
      · rw [ht]
        push_cast
        ring
      · rw [ht, hw]
        push_cast
        ring
    choose r μ hrR hsq hzw using hrep
    set E := Sb V κ x b ⊔ reImSpan (fun j => Zb V κ x b j * Wb V κ y b j) with hE
    have hErep : E ≤ repSub r μ := sup_le (reImSpan_le_repSub hsq) (reImSpan_le_repSub hzw)
    have hE3 : finrank ℝ E ≤ 3 :=
      (Submodule.finrank_mono hErep).trans ((finrank_repSub_le R hrR).trans hR)
    -- One direction of `E` is in the kernel: the parts of `Z conj W` (L4).
    have hEk : 1 ≤ finrank ℝ (E ⊓ LinearMap.ker (readout V) : Submodule ℝ (Fin H → ℝ)) := by
      have hle : reImSpan (fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≤
          E ⊓ LinearMap.ker (readout V) :=
        le_inf (hU.trans le_sup_left) ((reImSpan_ZWbar_le_Kb hfit hκ b).trans (Kb_le_ker b))
      have h0 : finrank ℝ (reImSpan fun j => Zb V κ x b j * conj (Wb V κ y b j)) ≠ 0 := fun e =>
        reImSpan_ne_bot (ZWbar_ne_zero hfit hκ b) (Submodule.finrank_eq_zero.mp e)
      have := Submodule.finrank_mono hle
      omega
    -- So `V E` is at most a plane, and it contains `P_b`, so it is `P_b`.
    have hrn := finrank_map_add_finrank_inf_ker (readout V) E
    have hPE : Pb b ≤ E.map (readout V) := by
      rw [← map_reImSpan_ZW hfit hκ b]
      exact Submodule.map_mono le_sup_right
    have hPeq : Pb b = E.map (readout V) :=
      Submodule.eq_of_le_of_finrank_le hPE (by rw [finrank_Pb]; omega)
    rw [hPeq]
    exact Submodule.map_mono le_sup_left

/-- **L10 (`no_common_line`, E006 "Why a common line cannot save a dimension").** Let `O` be a
set of pairs closed under `σ` that `σ` does not fix pointwise (for example a `σ`-orbit with at
least two pairs). If every block of `O` has `c_b = 1` and every `D_b` is the same line `D`,
we have a contradiction.

Proof: take `b ∈ O` with `σ b ≠ b` and its predecessor `a ∈ O` (`σ` permutes the finite set
`O`). `line_in_plane` on the edges `a → b` and `b → σ b` puts `D` in `P_b ∩ P_{σ b} = 0`. -/
theorem no_common_line (hfit : IsExactFitP p H x y V)
    (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) {O : Finset (Fin m)}
    (hO : ∀ b ∈ O, sigma (p := p) b ∈ O) (hmove : ∃ b ∈ O, sigma (p := p) b ≠ b)
    (hc : ∀ b ∈ O, finrank ℝ (Kb V κ b) = 1) {D : Submodule ℝ (ZMod p → ℝ)}
    (hD : ∀ b ∈ O, Db V κ x b = D) (hD1 : finrank ℝ D = 1) : False := by
  obtain ⟨b, hb, hbm⟩ := hmove
  -- `σ` maps `O` onto itself, so `b` has a predecessor `a` in `O`.
  have himg : O.image (sigma (p := p)) = O :=
    Finset.eq_of_subset_of_card_le
      (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        exact hO a ha)
      (by rw [Finset.card_image_of_injective _ (Equiv.injective _)])
  have hb' : b ∈ O.image (sigma (p := p)) := by rw [himg]; exact hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
  have haf : sigma (p := p) a ≠ a := fun h => hbm (by rw [h, h])
  have hc' := hO _ hb
  have L1 := line_in_plane hfit hκ haf (hc a ha) (hc _ hb) (by rw [hD a ha, hD _ hb])
    (by rw [hD _ hb, hD1])
  have L2 := line_in_plane hfit hκ hbm (hc _ hb) (hc _ hc') (by rw [hD _ hb, hD _ hc'])
    (by rw [hD _ hc', hD1])
  rw [hD _ hb] at L1
  rw [hD _ hc'] at L2
  have hle : D ≤ Pb (sigma (p := p) a) ⊓ Pb (sigma (p := p) (sigma (p := p) a)) := le_inf L1 L2
  rw [Pb_inf_Pb (Ne.symm hbm)] at hle
  have := Submodule.finrank_mono hle
  rw [finrank_bot] at this
  omega

end Main

end O62Width.Pure
