import O62Width.Defs

/-!
# Component lemma (E021, Section 2)

A connected group of outputs `O`, written in linearly independent rank-one tensors
`x j ⊗ y j` (`j ∈ I`), uses at least `2·|O| − 1` rows. With fewer than `2·|O|` rows,
every row is supported on the coordinates in `O`.

For a frequency pair `{i, −i}` this is the bound `4h − 1` for `h` pairs.
Blueprint: `BLUEPRINT-A.md`, Section 2b.

## Proof outline (Section 2b′ of the blueprint)

Pair vectors with the plain dot product `⬝ᵥ`. For a subspace `U` and rows `J`,
`rrk a U J = dim U − dim (U ∩ annih a J)` is the rank of the forms `⟪a j, ·⟫` (`j ∈ J`)
restricted to `U`, and `frk a J = dim span {a j | j ∈ J}` is the full rank.
Let `Ω = span {e_o | o ∈ O}` and suppose `|I| < 2|O|`.

1. `(Ω, Ω)` is violating (`Violating`): fewer rows survive on it than its total dimension.
   Take a violating pair `(U, V)` of least total dimension (`exists_min_violating`);
   `A` is the set of surviving rows.
2. Inequality (4), `card_add_one_le_rrk`: `|J| + 1 ≤ rrk x U J + rrk y V J` for nonempty `J ⊆ A`.
3. Sylvester's rank inequality for `v ↦ ∑ j ∈ J, (d j ⟪b j, v⟫) • a j` (`sylvester`).
4. Steps 4–5, `supp_subset_and_good`: an output whose support meets `A` lies inside `A`, and its
   support is `Good` (tight in (4), with full ranks kept by restriction).
5. Step 6: some output meets `A` (`finrank_eq_zero_of_orth`), so by connectivity all do.
6. Step 7, uncrossing (`Good.union`, `good_of_connected`): `I` itself is `Good`.
7. Step 8, `final_count`: `|I| + 1 = 2|O|` and both row spans equal `Ω`.
-/

namespace O62Width

open Finset Module

namespace ComponentAux

variable {ι K : Type*} [Fintype K]

/-- The vectors orthogonal (plain dot product, no conjugation) to `a j` for every `j ∈ J`. -/
def annih (a : ι → K → ℂ) (J : Finset ι) : Submodule ℂ (K → ℂ) where
  carrier := {u | ∀ j ∈ J, a j ⬝ᵥ u = 0}
  add_mem' := by
    intro u v hu hv j hj
    simp [dotProduct_add, hu j hj, hv j hj]
  zero_mem' := by
    intro j _
    simp
  smul_mem' := by
    intro r u hu j hj
    simp [dotProduct_smul, hu j hj]

lemma mem_annih {a : ι → K → ℂ} {J : Finset ι} {u : K → ℂ} :
    u ∈ annih a J ↔ ∀ j ∈ J, a j ⬝ᵥ u = 0 := Iff.rfl

/-- Restricted rank of the forms `⟪a j, ·⟫` (`j ∈ J`) on `U`: `dim U − dim (U ∩ annih a J)`. -/
noncomputable def rrk (a : ι → K → ℂ) (U : Submodule ℂ (K → ℂ)) (J : Finset ι) : ℕ :=
  finrank ℂ U - finrank ℂ (U ⊓ annih a J : Submodule ℂ (K → ℂ))

/-- Full rank: the dimension of the span of `a j`, `j ∈ J`. -/
noncomputable def frk (a : ι → K → ℂ) (J : Finset ι) : ℕ :=
  finrank ℂ (Submodule.span ℂ (a '' (J : Set ι)))

/-- `dim (U ∩ annih a J) + rrk a U J = dim U`. -/
lemma finrank_inf_add_rrk (a : ι → K → ℂ) (U : Submodule ℂ (K → ℂ)) (J : Finset ι) :
    finrank ℂ (U ⊓ annih a J : Submodule ℂ (K → ℂ)) + rrk a U J = finrank ℂ U := by
  have := Submodule.finrank_mono (inf_le_left : U ⊓ annih a J ≤ U)
  unfold rrk; omega

lemma rrk_le_finrank (a : ι → K → ℂ) (U : Submodule ℂ (K → ℂ)) (J : Finset ι) :
    rrk a U J ≤ finrank ℂ U := by
  unfold rrk; omega

/-- Dimension formula for the image of a subspace: `dim φ(W) + dim (W ∩ ker φ) = dim W`. -/
lemma finrank_map_add_finrank_inf_ker {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] (φ : E →ₗ[ℂ] F) (W : Submodule ℂ E) :
    finrank ℂ (W.map φ) + finrank ℂ (W ⊓ LinearMap.ker φ : Submodule ℂ E) = finrank ℂ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_subtype] at h
  exact h

/-- The scaled evaluation map `u ↦ (d j * ⟪b j, u⟫)_{j ∈ J}`. -/
noncomputable def rowMap (b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) :
    (K → ℂ) →ₗ[ℂ] (J → ℂ) :=
  (Matrix.of fun (j : J) k => d j * b j k).mulVecLin

lemma rowMap_apply (b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (u : K → ℂ) (j : J) :
    rowMap b d J u j = d j * (b j ⬝ᵥ u) := by
  simp [rowMap, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma ker_rowMap (b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (hd : ∀ j ∈ J, d j ≠ 0) :
    LinearMap.ker (rowMap b d J) = annih b J := by
  ext u
  simp only [LinearMap.mem_ker, mem_annih]
  constructor
  · intro h j hj
    have := congrFun h ⟨j, hj⟩
    rw [rowMap_apply] at this
    simpa [hd j hj] using this
  · intro h
    funext j
    rw [rowMap_apply, h j j.2]
    simp

lemma rrk_eq_finrank_map (b : ι → K → ℂ) (d : ι → ℂ) (V : Submodule ℂ (K → ℂ)) (J : Finset ι)
    (hd : ∀ j ∈ J, d j ≠ 0) : rrk b V J = finrank ℂ (V.map (rowMap b d J)) := by
  have := finrank_map_add_finrank_inf_ker (rowMap b d J) V
  rw [ker_rowMap b d J hd] at this
  unfold rrk; omega

/-- Row rank equals column rank: the evaluation map at `J` has rank `frk b J`. -/
lemma finrank_range_rowMap (b : ι → K → ℂ) (J : Finset ι) :
    finrank ℂ (LinearMap.range (rowMap b (fun _ => 1) J)) = frk b J := by
  have h := Matrix.rank_eq_finrank_span_row
    (Matrix.of fun (j : J) k => (fun _ => (1 : ℂ)) (j : ι) * b j k)
  have hs : Set.range (Matrix.of fun (j : J) k => (fun _ => (1 : ℂ)) (j : ι) * b j k).row =
      b '' (J : Set ι) := by
    rw [Set.image_eq_range]
    congr 1
    funext j k
    simp [Matrix.row]
  rw [Matrix.rank, hs] at h
  exact h

/-- Restriction never increases rank: `rrk a U J ≤ frk a J`. -/
lemma rrk_le_frk (a : ι → K → ℂ) (U : Submodule ℂ (K → ℂ)) (J : Finset ι) :
    rrk a U J ≤ frk a J := by
  rw [rrk_eq_finrank_map a (fun _ => 1) U J (fun _ _ => one_ne_zero), ← finrank_range_rowMap]
  exact Submodule.finrank_mono (LinearMap.map_le_range)


/-- The composite `v ↦ ∑_{j ∈ J} (d j * ⟪b j, v⟫) • a j`, factored through `J → ℂ`. -/
noncomputable def sylMap (a b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) :
    (K → ℂ) →ₗ[ℂ] (K → ℂ) :=
  Fintype.linearCombination ℂ (fun j : J => a j) ∘ₗ rowMap b d J

lemma sylMap_apply (a b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (v : K → ℂ) :
    sylMap a b d J v = ∑ j ∈ J, (d j * (b j ⬝ᵥ v)) • a j := by
  simp only [sylMap, LinearMap.comp_apply, Fintype.linearCombination_apply, rowMap_apply]
  exact Finset.sum_coe_sort J (fun j => (d j * (b j ⬝ᵥ v)) • a j)

/-- Sylvester's rank inequality for the composite `sylMap`, restricted to `V`:
`rank ≥ rrk b V J + frk a J − |J|`. -/
lemma sylvester (a b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (V : Submodule ℂ (K → ℂ))
    (hd : ∀ j ∈ J, d j ≠ 0) :
    rrk b V J + frk a J ≤ finrank ℂ (V.map (sylMap a b d J)) + J.card := by
  set g := Fintype.linearCombination ℂ (fun j : J => a j)
  set W := V.map (rowMap b d J)
  have h1 : rrk b V J = finrank ℂ W := rrk_eq_finrank_map b d V J hd
  have h2 := finrank_map_add_finrank_inf_ker g W
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  have h4 : finrank ℂ (W ⊓ LinearMap.ker g : Submodule ℂ (J → ℂ)) ≤
      finrank ℂ (LinearMap.ker g) := Submodule.finrank_mono inf_le_right
  have h5 : finrank ℂ (LinearMap.range g) = frk a J := by
    rw [Fintype.range_linearCombination]; unfold frk; rw [Set.image_eq_range]; rfl
  have h6 : finrank ℂ (J → ℂ) = J.card := by simp
  have h7 : V.map (sylMap a b d J) = W.map g := Submodule.map_comp _ _ _
  rw [h7]; omega

/-- If restriction to `V` keeps the rank of the `b j` (`j ∈ J`), then a vector of their span
orthogonal to `V` is zero. -/
lemma eq_zero_of_orth [DecidableEq K] (b : ι → K → ℂ) (V : Submodule ℂ (K → ℂ)) (J : Finset ι)
    (hrk : frk b J ≤ rrk b V J) {w : K → ℂ}
    (hw : w ∈ Submodule.span ℂ (b '' (J : Set ι))) (hV : ∀ v ∈ V, w ⬝ᵥ v = 0) : w = 0 := by
  set h := rowMap b (fun _ => 1) J
  have hmap : V.map h = LinearMap.range h := by
    apply Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range
    rw [finrank_range_rowMap, ← rrk_eq_finrank_map b _ V J (fun _ _ => one_ne_zero)]
    exact hrk
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨β, rfl⟩ := hw
  have key : ∀ z, (∑ j, β j • b j) ⬝ᵥ z = β ⬝ᵥ h z := by
    intro z
    simp only [dotProduct, h, rowMap_apply, one_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hz : ∀ z, (∑ j, β j • b j) ⬝ᵥ z = 0 := by
    intro z
    obtain ⟨v, hv, hvz⟩ : h z ∈ V.map h := hmap ▸ LinearMap.mem_range_self h z
    rw [key, ← hvz, ← key]
    exact hV v hv
  funext k
  have := hz (Pi.single k 1)
  rw [dotProduct_single, mul_one] at this
  simpa using this

/-- Submodularity of the full rank. -/
lemma frk_union_add_inter [DecidableEq ι] (a : ι → K → ℂ) (J₁ J₂ : Finset ι) :
    frk a (J₁ ∪ J₂) + frk a (J₁ ∩ J₂) ≤ frk a J₁ + frk a J₂ := by
  unfold frk
  rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (a '' ↑J₁))
    (Submodule.span ℂ (a '' ↑J₂))
  have hle : Submodule.span ℂ (a '' ↑(J₁ ∩ J₂)) ≤
      Submodule.span ℂ (a '' ↑J₁) ⊓ Submodule.span ℂ (a '' ↑J₂) :=
    le_inf (Submodule.span_mono (Set.image_mono (by simp)))
      (Submodule.span_mono (Set.image_mono (by simp)))
  have := Submodule.finrank_mono hle
  omega

lemma annih_union [DecidableEq ι] (a : ι → K → ℂ) (J₁ J₂ : Finset ι) :
    annih a (J₁ ∪ J₂) = annih a J₁ ⊓ annih a J₂ := by
  ext u
  simp only [mem_annih, Submodule.mem_inf, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  · rintro ⟨h₁, h₂⟩ j (hj | hj)
    exacts [h₁ j hj, h₂ j hj]

lemma annih_anti (a : ι → K → ℂ) {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) : annih a J₂ ≤ annih a J₁ :=
  fun _ hu j hj => hu j (h hj)

/-- Submodularity of the restricted rank. -/
lemma rrk_union_add_inter [DecidableEq ι] (a : ι → K → ℂ) (U : Submodule ℂ (K → ℂ))
    (J₁ J₂ : Finset ι) :
    rrk a U (J₁ ∪ J₂) + rrk a U (J₁ ∩ J₂) ≤ rrk a U J₁ + rrk a U J₂ := by
  have hU : U ⊓ annih a (J₁ ∪ J₂) = (U ⊓ annih a J₁) ⊓ (U ⊓ annih a J₂) := by
    rw [annih_union, inf_inf_distrib_left]
  have hI : (U ⊓ annih a J₁) ⊔ (U ⊓ annih a J₂) ≤ U ⊓ annih a (J₁ ∩ J₂) :=
    sup_le (inf_le_inf_left _ (annih_anti a Finset.inter_subset_left))
      (inf_le_inf_left _ (annih_anti a Finset.inter_subset_right))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ annih a J₁) (U ⊓ annih a J₂)
  have m := Submodule.finrank_mono hI
  have r1 := finrank_inf_add_rrk a U J₁
  have r2 := finrank_inf_add_rrk a U J₂
  have r3 := finrank_inf_add_rrk a U (J₁ ∪ J₂)
  have r4 := finrank_inf_add_rrk a U (J₁ ∩ J₂)
  rw [hU] at r3
  omega


/-! ### Entry identities and pairings -/

/-- The rows `J` with coefficients `d` give the diagonal unit at `o`, entry by entry. -/
def Ident [DecidableEq K] (a b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (o : K) : Prop :=
  ∀ k l, ∑ j ∈ J, d j * (a j k * b j l) = if k = o ∧ l = o then 1 else 0

omit [Fintype K] in
/-- The hypothesis `∑ j ∈ I, d j • tens x y j = diagT o`, read entry by entry. -/
lemma ident_of_eq [DecidableEq K] {x y : ι → K → ℂ} {d : ι → ℂ} {I : Finset ι} {o : K}
    (h : ∑ j ∈ I, d j • tens x y j = diagT o) : Ident x y d I o := by
  intro k l
  have := congrFun h (k, l)
  simpa [Finset.sum_apply, tens, diagT] using this

omit [Fintype K] in
/-- Swapping the two sides of an entry identity. -/
lemma Ident.symm [DecidableEq K] {a b : ι → K → ℂ} {d : ι → ℂ} {J : Finset ι} {o : K}
    (h : Ident a b d J o) : Ident b a d J o := by
  intro k l
  rw [show (if k = o ∧ l = o then (1 : ℂ) else 0) = if l = o ∧ k = o then 1 else 0 by
    by_cases hk : k = o <;> by_cases hl : l = o <;> simp [hk, hl], ← h l k]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Pairing an entry identity on the right with `v`:
`∑_{j ∈ J} (d j * ⟪b j, v⟫) • a j = v o • e_o`. -/
lemma Ident.pair [DecidableEq K] {a b : ι → K → ℂ} {d : ι → ℂ} {J : Finset ι} {o : K}
    (h : Ident a b d J o) (v : K → ℂ) :
    ∑ j ∈ J, (d j * (b j ⬝ᵥ v)) • a j = v o • Pi.single o 1 := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  have e : ∀ j ∈ J, (d j * ∑ l, b j l * v l) * a j k = ∑ l, d j * (a j k * b j l) * v l := by
    intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  simp only [← Finset.sum_mul, h k]
  by_cases hk : k = o <;> simp [hk]

omit [Fintype K] in
/-- If every `w ∈ W` is sent to `w o • e_o`, the image of `W` has dimension at most one. -/
lemma finrank_map_le_one [DecidableEq K] (L : (K → ℂ) →ₗ[ℂ] (K → ℂ)) (W : Submodule ℂ (K → ℂ))
    (o : K) (hW : ∀ w ∈ W, L w = w o • Pi.single o 1) : finrank ℂ (W.map L) ≤ 1 := by
  have hle : W.map L ≤ Submodule.span ℂ {(Pi.single o 1 : K → ℂ)} := by
    rw [Submodule.map_le_iff_le_comap]
    intro w hw
    rw [Submodule.mem_comap, hW w hw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h1 : finrank ℂ (Submodule.span ℂ {(Pi.single o 1 : K → ℂ)}) = 1 :=
    finrank_span_singleton (by simp)
  have := Submodule.finrank_mono hle
  omega

omit [Fintype K] in
/-- If every `w ∈ W` is sent to `w o • e_o` and the image is nonzero, some `w ∈ W` has
`w o ≠ 0`. -/
lemma exists_ne_of_finrank_pos [DecidableEq K] (L : (K → ℂ) →ₗ[ℂ] (K → ℂ))
    (W : Submodule ℂ (K → ℂ)) (o : K) (hW : ∀ w ∈ W, L w = w o • Pi.single o 1)
    (hpos : 0 < finrank ℂ (W.map L)) : ∃ w ∈ W, w o ≠ 0 := by
  by_contra hno
  push Not at hno
  have hbot : W.map L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    rw [hW w hw, hno w hw, zero_smul]
  rw [hbot, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

/-- Step 5 of the blueprint. Suppose the identity for `o` holds after pairing on the left with any
`u ∈ U` and after pairing on the right with any `v ∈ V`, some `u ∈ U` has `u o ≠ 0`, and restriction
to `V` keeps the rank of the `b j`. Then the identity holds outright. -/
lemma ident_of_restricted [DecidableEq K] (a b : ι → K → ℂ) (d : ι → ℂ) (J : Finset ι) (o : K)
    (U V : Submodule ℂ (K → ℂ))
    (hU : ∀ u ∈ U, sylMap b a d J u = u o • Pi.single o 1)
    (hV : ∀ v ∈ V, sylMap a b d J v = v o • Pi.single o 1)
    (hu₀ : ∃ u ∈ U, u o ≠ 0) (hrk : frk b J ≤ rrk b V J) : Ident a b d J o := by
  have hspan : ∀ u, sylMap b a d J u ∈ Submodule.span ℂ (b '' (J : Set ι)) := by
    intro u
    rw [sylMap_apply]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  obtain ⟨u₀, hu₀U, hu₀⟩ := hu₀
  have heo : (Pi.single o 1 : K → ℂ) ∈ Submodule.span ℂ (b '' (J : Set ι)) := by
    have h := Submodule.smul_mem _ (u₀ o)⁻¹ (hspan u₀)
    rwa [hU u₀ hu₀U, smul_smul, inv_mul_cancel₀ hu₀, one_smul] at h
  have hall : ∀ u, sylMap b a d J u = u o • Pi.single o 1 := by
    intro u
    rw [← sub_eq_zero]
    apply eq_zero_of_orth b V J hrk
    · exact Submodule.sub_mem _ (hspan u) (Submodule.smul_mem _ _ heo)
    · intro v hv
      have h := congrArg (· ⬝ᵥ u) (hV v hv)
      simp only [sylMap_apply, sum_dotProduct, smul_dotProduct, single_dotProduct,
        smul_eq_mul] at h
      rw [sub_dotProduct, sylMap_apply, sum_dotProduct, smul_dotProduct, single_dotProduct,
        smul_eq_mul, sub_eq_zero]
      simp only [smul_dotProduct, smul_eq_mul]
      calc ∑ j ∈ J, d j * (a j ⬝ᵥ u) * (b j ⬝ᵥ v)
          = ∑ j ∈ J, d j * (b j ⬝ᵥ v) * (a j ⬝ᵥ u) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = u o * (1 * v o) := by rw [h]; ring
  intro k l
  have h := congrFun (hall (Pi.single k 1)) l
  rw [sylMap_apply] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one] at h
  rw [show (∑ j ∈ J, d j * (a j k * b j l)) = ∑ j ∈ J, d j * a j k * b j l from
    Finset.sum_congr rfl fun j _ => by ring, h]
  by_cases hk : k = o <;> by_cases hl : l = o <;> simp [hk, hl]

omit [Fintype K] in
/-- Uniqueness of coefficients: two expansions of the same diagonal unit, over `I` and over
`J ⊆ I`, force the coefficients off `J` to vanish. -/
lemma coeff_zero_of_ident [DecidableEq ι] [DecidableEq K] {x y : ι → K → ℂ} {I J : Finset ι}
    {d : ι → ℂ} {o : K} (hind : LinearIndependent ℂ (fun j : I => tens x y (j : ι)))
    (h1 : Ident x y d I o) (h2 : Ident x y d J o) (hJI : J ⊆ I) :
    ∀ j ∈ I, j ∉ J → d j = 0 := by
  have hsum : ∑ j : I, (if (j : ι) ∈ J then 0 else d j) • tens x y (j : ι) = 0 := by
    funext ⟨k, l⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens, Pi.zero_apply]
    rw [Finset.sum_coe_sort I (fun j => (if j ∈ J then 0 else d j) * (x j k * y j l))]
    have e : ∀ j, (if j ∈ J then 0 else d j) * (x j k * y j l) =
        d j * (x j k * y j l) - (if j ∈ J then d j * (x j k * y j l) else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hJI, h1 k l, h2 k l, sub_self]
  intro j hjI hjJ
  have := Fintype.linearIndependent_iff.1 hind _ hsum ⟨j, hjI⟩
  simpa [hjJ] using this


/-! ### The coordinate subspace `Ω` -/

/-- The coordinate subspace spanned by the unit vectors `e_o`, `o ∈ O`. -/
noncomputable def omega [DecidableEq K] (O : Finset K) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ (Set.range fun o : O => (Pi.single (o : K) (1 : ℂ) : K → ℂ))

omit [Fintype K] in
/-- `dim Ω = |O|`. -/
lemma finrank_omega [DecidableEq K] (O : Finset K) : finrank ℂ (omega O) = O.card := by
  rw [omega, finrank_span_eq_card]
  · simp
  · exact (Pi.linearIndependent_single_one K ℂ).comp _ Subtype.val_injective

omit [Fintype K] in
/-- Vectors of `Ω` vanish off `O`. -/
lemma apply_eq_zero_of_mem_omega [DecidableEq K] {O : Finset K} {u : K → ℂ} (hu : u ∈ omega O)
    {k : K} (hk : k ∉ O) : u k = 0 := by
  have hle : omega O ≤ LinearMap.ker (LinearMap.proj k : (K → ℂ) →ₗ[ℂ] ℂ) := by
    rw [omega, Submodule.span_le]
    rintro _ ⟨⟨o, ho⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    rw [Pi.single_apply, if_neg (by rintro rfl; exact hk ho)]
  exact hle hu

omit [Fintype K] in
/-- A vector of `Ω` that vanishes on `O` is zero. -/
lemma eq_zero_of_mem_omega [DecidableEq K] {O : Finset K} {u : K → ℂ} (hu : u ∈ omega O)
    (h : ∀ o ∈ O, u o = 0) : u = 0 := by
  funext k
  by_cases hk : k ∈ O
  · exact h k hk
  · exact apply_eq_zero_of_mem_omega hu hk

/-- If the identity for every `o ∈ O` holds over `I`, then `Ω` lies in the span of the `a j`. -/
lemma omega_le_span [DecidableEq K] {a b : ι → K → ℂ} {d : K → ι → ℂ} {I : Finset ι}
    {O : Finset K} (h : ∀ o ∈ O, Ident a b (d o) I o) :
    omega O ≤ Submodule.span ℂ (a '' (I : Set ι)) := by
  rw [omega, Submodule.span_le]
  rintro _ ⟨⟨o, ho⟩, rfl⟩
  have e := (h o ho).pair (Pi.single o 1)
  rw [Pi.single_eq_same, one_smul] at e
  show (Pi.single o 1 : K → ℂ) ∈ Submodule.span ℂ (a '' (I : Set ι))
  rw [← e]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Step 6: if the identities for `o ∈ O` only use rows whose `a j` is orthogonal to `W ≤ Ω`,
then `W = 0`. -/
lemma finrank_eq_zero_of_orth [DecidableEq K] {a b : ι → K → ℂ} {d : K → ι → ℂ} {I : Finset ι}
    {O : Finset K} {W : Submodule ℂ (K → ℂ)} (hId : ∀ o ∈ O, Ident a b (d o) I o)
    (hW : W ≤ omega O) (horth : ∀ o ∈ O, ∀ j ∈ I, d o j ≠ 0 → ∀ w ∈ W, a j ⬝ᵥ w = 0) :
    finrank ℂ W = 0 := by
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro w hw
  apply eq_zero_of_mem_omega (hW hw)
  intro o ho
  have e := (hId o ho).symm.pair w
  have hz : ∑ j ∈ I, (d o j * (a j ⬝ᵥ w)) • b j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hc : d o j = 0
    · simp [hc]
    · simp [horth o ho j hj hc w hw]
  rw [hz] at e
  have := congrFun e o
  simpa using this.symm

/-! ### Surviving rows and a minimal violating pair -/

/-- Row `j` survives on `(U, V)`: `x j` is not orthogonal to `U`, or `y j` is not orthogonal
to `V`. -/
def Survives (x y : ι → K → ℂ) (U V : Submodule ℂ (K → ℂ)) (j : ι) : Prop :=
  (∃ u ∈ U, x j ⬝ᵥ u ≠ 0) ∨ (∃ v ∈ V, y j ⬝ᵥ v ≠ 0)

open Classical in
/-- The rows of `I` that survive on `(U, V)`. -/
noncomputable def surv (x y : ι → K → ℂ) (I : Finset ι) (U V : Submodule ℂ (K → ℂ)) :
    Finset ι :=
  I.filter (Survives x y U V)

lemma mem_surv {x y : ι → K → ℂ} {I : Finset ι} {U V : Submodule ℂ (K → ℂ)} {j : ι} :
    j ∈ surv x y I U V ↔ j ∈ I ∧ Survives x y U V j := by
  unfold surv
  simp only [Finset.mem_filter]

/-- A row of `I` that does not survive is orthogonal to `U` on the left and to `V` on the
right. -/
lemma orth_of_not_mem_surv {x y : ι → K → ℂ} {I : Finset ι} {U V : Submodule ℂ (K → ℂ)} {j : ι}
    (hjI : j ∈ I) (hj : j ∉ surv x y I U V) :
    (∀ u ∈ U, x j ⬝ᵥ u = 0) ∧ (∀ v ∈ V, y j ⬝ᵥ v = 0) := by
  have h : ¬ Survives x y U V j := fun hs => hj (mem_surv.2 ⟨hjI, hs⟩)
  simp only [Survives, not_or, not_exists, not_and, not_not] at h
  exact h

/-- `(U, V)` is violating: both lie in `Ω`, the total dimension is positive, and fewer rows
survive than that dimension. -/
def Violating (x y : ι → K → ℂ) (I : Finset ι) (Ω U V : Submodule ℂ (K → ℂ)) : Prop :=
  U ≤ Ω ∧ V ≤ Ω ∧ 0 < finrank ℂ U + finrank ℂ V ∧
    (surv x y I U V).card < finrank ℂ U + finrank ℂ V

/-- If some pair is violating, there is a violating pair of least total dimension. -/
lemma exists_min_violating {x y : ι → K → ℂ} {I : Finset ι} {Ω U₀ V₀ : Submodule ℂ (K → ℂ)}
    (h : Violating x y I Ω U₀ V₀) :
    ∃ U V, Violating x y I Ω U V ∧ ∀ U' V', Violating x y I Ω U' V' →
      finrank ℂ U + finrank ℂ V ≤ finrank ℂ U' + finrank ℂ V' := by
  classical
  have hP : ∃ n, ∃ U V, Violating x y I Ω U V ∧ finrank ℂ U + finrank ℂ V = n :=
    ⟨_, U₀, V₀, h, rfl⟩
  obtain ⟨U, V, hv, hn⟩ := Nat.find_spec hP
  refine ⟨U, V, hv, fun U' V' h' => ?_⟩
  rw [hn]
  exact Nat.find_min' hP ⟨U', V', h', rfl⟩

/-- Inequality (4): for a violating pair of least total dimension, every nonempty set `J` of
surviving rows has `|J| + 1 ≤ rrk x U J + rrk y V J`. -/
lemma card_add_one_le_rrk [DecidableEq ι] {x y : ι → K → ℂ} {I : Finset ι}
    {Ω U V : Submodule ℂ (K → ℂ)} (hv : Violating x y I Ω U V)
    (hmin : ∀ U' V', Violating x y I Ω U' V' →
      finrank ℂ U + finrank ℂ V ≤ finrank ℂ U' + finrank ℂ V')
    {J : Finset ι} (hJA : J ⊆ surv x y I U V) (hJ : J.Nonempty) :
    J.card + 1 ≤ rrk x U J + rrk y V J := by
  obtain ⟨hUΩ, hVΩ, -, hlt⟩ := hv
  have hU := finrank_inf_add_rrk x U J
  have hV := finrank_inf_add_rrk y V J
  -- some row of `J` survives, so cutting `U, V` down by `J` loses dimension
  have hdrop : 0 < rrk x U J + rrk y V J := by
    obtain ⟨j, hj⟩ := hJ
    rcases (mem_surv.1 (hJA hj)).2 with ⟨u, hu, hne⟩ | ⟨v, hv, hne⟩
    · have hlt' : U ⊓ annih x J < U := lt_of_le_of_ne inf_le_left fun heq =>
        hne ((Submodule.mem_inf.1 (heq.ge hu)).2 j hj)
      have := Submodule.finrank_lt_finrank_of_lt hlt'
      omega
    · have hlt' : V ⊓ annih y J < V := lt_of_le_of_ne inf_le_left fun heq =>
        hne ((Submodule.mem_inf.1 (heq.ge hv)).2 j hj)
      have := Submodule.finrank_lt_finrank_of_lt hlt'
      omega
  -- the rows surviving on the cut pair survive on `(U, V)` and lie outside `J`
  have hsub : surv x y I (U ⊓ annih x J) (V ⊓ annih y J) ⊆ surv x y I U V \ J := by
    intro j hj
    obtain ⟨hjI, hs⟩ := mem_surv.1 hj
    rw [Finset.mem_sdiff, mem_surv]
    rcases hs with ⟨u, hu, hne⟩ | ⟨v, hv, hne⟩
    · exact ⟨⟨hjI, Or.inl ⟨u, (Submodule.mem_inf.1 hu).1, hne⟩⟩,
        fun hjJ => hne ((Submodule.mem_inf.1 hu).2 j hjJ)⟩
    · exact ⟨⟨hjI, Or.inr ⟨v, (Submodule.mem_inf.1 hv).1, hne⟩⟩,
        fun hjJ => hne ((Submodule.mem_inf.1 hv).2 j hjJ)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hJA] at hcard
  have hJle := Finset.card_le_card hJA
  by_cases h0 : 0 < finrank ℂ (U ⊓ annih x J : Submodule ℂ (K → ℂ)) +
      finrank ℂ (V ⊓ annih y J : Submodule ℂ (K → ℂ))
  · -- by minimality the cut pair is not violating
    have hnot : ¬ (surv x y I (U ⊓ annih x J) (V ⊓ annih y J)).card <
        finrank ℂ (U ⊓ annih x J : Submodule ℂ (K → ℂ)) +
          finrank ℂ (V ⊓ annih y J : Submodule ℂ (K → ℂ)) := by
      intro hlt'
      have := hmin _ _ ⟨inf_le_left.trans hUΩ, inf_le_left.trans hVΩ, h0, hlt'⟩
      omega
    omega
  · omega


/-! ### Output supports, good sets and uncrossing -/

/-- The rows of `I` used by coefficients `d`. -/
noncomputable def supp (d : ι → ℂ) (I : Finset ι) : Finset ι :=
  I.filter (fun j => d j ≠ 0)

omit [Fintype K] in
lemma mem_supp {d : ι → ℂ} {I : Finset ι} {j : ι} : j ∈ supp d I ↔ j ∈ I ∧ d j ≠ 0 :=
  Finset.mem_filter

/-- `J` is good for `(U, V)`: equality in (4), and restriction keeps both full ranks. -/
def Good (x y : ι → K → ℂ) (U V : Submodule ℂ (K → ℂ)) (J : Finset ι) : Prop :=
  J.card + 1 = rrk x U J + rrk y V J ∧ frk x J ≤ rrk x U J ∧ frk y J ≤ rrk y V J

/-- Steps 4–5: let `A` be a set of rows satisfying (4), such that every row of `I` outside `A`
is orthogonal to `U` (left) and `V` (right). An output whose support meets `A` has its whole
support inside `A`, and that support is good. -/
lemma supp_subset_and_good [DecidableEq ι] [DecidableEq K] {x y : ι → K → ℂ} {I A : Finset ι}
    {d : ι → ℂ} {o : K} {U V : Submodule ℂ (K → ℂ)}
    (hind : LinearIndependent ℂ (fun j : I => tens x y (j : ι)))
    (hId : Ident x y d I o)
    (h4 : ∀ J ⊆ A, J.Nonempty → J.card + 1 ≤ rrk x U J + rrk y V J)
    (hout : ∀ j ∈ I, j ∉ A → (∀ u ∈ U, x j ⬝ᵥ u = 0) ∧ (∀ v ∈ V, y j ⬝ᵥ v = 0))
    (hne : (supp d I ∩ A).Nonempty) :
    supp d I ⊆ A ∧ Good x y U V (supp d I) := by
  set J := supp d I ∩ A with hJdef
  have hJI : J ⊆ I := fun j hj => (mem_supp.1 (Finset.mem_inter.1 hj).1).1
  have hdJ : ∀ j ∈ J, d j ≠ 0 := fun j hj => (mem_supp.1 (Finset.mem_inter.1 hj).1).2
  have hJA : J ⊆ A := Finset.inter_subset_right
  have hoff : ∀ j ∈ I, j ∉ J → d j = 0 ∨ j ∉ A := by
    intro j hjI hjJ
    by_cases hd : d j = 0
    · exact Or.inl hd
    · exact Or.inr fun hjA => hjJ (Finset.mem_inter.2 ⟨mem_supp.2 ⟨hjI, hd⟩, hjA⟩)
  -- pairing on the right with `v ∈ V`, and on the left with `u ∈ U`, only rows of `J` remain
  have hV : ∀ v ∈ V, sylMap x y d J v = v o • Pi.single o 1 := by
    intro v hv
    rw [sylMap_apply, ← hId.pair v]
    refine Finset.sum_subset hJI fun j hjI hjJ => ?_
    rcases hoff j hjI hjJ with h0 | h0
    · simp [h0]
    · simp [(hout j hjI h0).2 v hv]
  have hU : ∀ u ∈ U, sylMap y x d J u = u o • Pi.single o 1 := by
    intro u hu
    rw [sylMap_apply, ← hId.symm.pair u]
    refine Finset.sum_subset hJI fun j hjI hjJ => ?_
    rcases hoff j hjI hjJ with h0 | h0
    · simp [h0]
    · simp [(hout j hjI h0).1 u hu]
  -- Sylvester on both sides, against images of dimension at most one
  have s1 := sylvester x y d J V hdJ
  have s2 := sylvester y x d J U hdJ
  have b1 := finrank_map_le_one _ V o hV
  have b2 := finrank_map_le_one _ U o hU
  have h4J := h4 J hJA hne
  have l1 := rrk_le_frk x U J
  have l2 := rrk_le_frk y V J
  have hu₀ := exists_ne_of_finrank_pos _ U o hU (by omega)
  have hIdJ := ident_of_restricted x y d J o U V hU hV hu₀ (by omega)
  -- uniqueness of the expansion: the support lies in `J`
  have hzero := coeff_zero_of_ident hind hId hIdJ hJI
  have hsub : supp d I ⊆ J := fun j hj => by
    by_contra hjJ
    exact (mem_supp.1 hj).2 (hzero j (mem_supp.1 hj).1 hjJ)
  have hJeq : J = supp d I := Finset.Subset.antisymm Finset.inter_subset_left hsub
  refine ⟨hsub.trans hJA, ?_⟩
  rw [← hJeq]
  exact ⟨by omega, by omega, by omega⟩

/-- Uncrossing: the union of two good sets of rows inside `A` that meet is good. -/
lemma Good.union [DecidableEq ι] {x y : ι → K → ℂ} {U V : Submodule ℂ (K → ℂ)}
    {A J₁ J₂ : Finset ι} (h4 : ∀ J ⊆ A, J.Nonempty → J.card + 1 ≤ rrk x U J + rrk y V J)
    (h₁ : Good x y U V J₁) (h₂ : Good x y U V J₂) (hA₁ : J₁ ⊆ A) (hA₂ : J₂ ⊆ A)
    (hne : (J₁ ∩ J₂).Nonempty) : Good x y U V (J₁ ∪ J₂) := by
  have u4 := h4 (J₁ ∪ J₂) (Finset.union_subset hA₁ hA₂)
    (hne.mono (Finset.inter_subset_left.trans Finset.subset_union_left))
  have i4 := h4 (J₁ ∩ J₂) (Finset.inter_subset_left.trans hA₁) hne
  have c := Finset.card_union_add_card_inter J₁ J₂
  have sx := rrk_union_add_inter x U J₁ J₂
  have sy := rrk_union_add_inter y V J₁ J₂
  have fx := frk_union_add_inter x J₁ J₂
  have fy := frk_union_add_inter y J₁ J₂
  have lx := rrk_le_frk x U (J₁ ∩ J₂)
  have ly := rrk_le_frk y V (J₁ ∩ J₂)
  obtain ⟨a₁, b₁, c₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂⟩ := h₂
  exact ⟨by omega, by omega, by omega⟩

/-- Step 7: if every output support is good and lies inside `A`, connectivity makes all of `I`
good (grow a good union of supports one sharing output at a time). -/
lemma good_of_connected [DecidableEq ι] [DecidableEq K] {x y : ι → K → ℂ}
    {U V : Submodule ℂ (K → ℂ)} {I A : Finset ι} {O : Finset K} {c : K → ι → ℂ}
    (hconn : SharesConnected I c O) (hO : O.Nonempty) (hcov : ∀ j ∈ I, ∃ o ∈ O, c o j ≠ 0)
    (h4 : ∀ J ⊆ A, J.Nonempty → J.card + 1 ≤ rrk x U J + rrk y V J)
    (hsupp : ∀ o ∈ O, supp (c o) I ⊆ A ∧ Good x y U V (supp (c o) I)) :
    Good x y U V I := by
  classical
  let F : K → Finset ι := fun o => supp (c o) I
  let 𝒯 := O.powerset.filter (fun T => T.Nonempty ∧ Good x y U V (T.biUnion F))
  obtain ⟨o₀, ho₀⟩ := hO
  have h𝒯 : 𝒯.Nonempty := ⟨{o₀}, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 ho₀), Finset.singleton_nonempty _,
      by simpa [F] using (hsupp o₀ ho₀).2⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card h𝒯
  obtain ⟨hTO, hTne, hTgood⟩ : T ⊆ O ∧ T.Nonempty ∧ Good x y U V (T.biUnion F) := by
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact ⟨hT.1, hT.2⟩
  have hTA : T.biUnion F ⊆ A := Finset.biUnion_subset.2 fun o ho => (hsupp o (hTO ho)).1
  have hclosed : ∀ o ∈ T, ∀ o' ∈ O, Shares I c o o' → o' ∈ T := by
    rintro o ho o' ho' ⟨j, hjI, hj, hj'⟩
    by_contra hnot
    have hgood' : Good x y U V ((insert o' T).biUnion F) := by
      rw [Finset.biUnion_insert]
      refine Good.union h4 (hsupp o' ho').2 hTgood (hsupp o' ho').1 hTA ⟨j, ?_⟩
      exact Finset.mem_inter.2 ⟨mem_supp.2 ⟨hjI, hj'⟩,
        Finset.mem_biUnion.2 ⟨o, ho, mem_supp.2 ⟨hjI, hj⟩⟩⟩
    have hmem : insert o' T ∈ 𝒯 := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset ho' hTO), Finset.insert_nonempty _ _, hgood'⟩
    have := hmax _ hmem
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hTeq : T = O := hconn T hTO hTne hclosed
  have hI : T.biUnion F = I := by
    rw [hTeq]
    ext j
    simp only [Finset.mem_biUnion, F, mem_supp]
    constructor
    · rintro ⟨o, _, hj, _⟩
      exact hj
    · intro hj
      obtain ⟨o, ho, hc⟩ := hcov j hj
      exact ⟨o, ho, hj, hc⟩
  rw [← hI]
  exact hTgood

/-- Step 8: if `I` is good for a pair `(U, V)` inside `Ω` and `Ω` lies in both row spans, then
`|I| + 1 = 2|O|` and every row is supported on `O`. -/
lemma final_count [DecidableEq K] {x y : ι → K → ℂ} {I : Finset ι} {O : Finset K}
    {U V : Submodule ℂ (K → ℂ)} (hG : Good x y U V I) (hU : U ≤ omega O) (hV : V ≤ omega O)
    (hx : omega O ≤ Submodule.span ℂ (x '' (I : Set ι)))
    (hy : omega O ≤ Submodule.span ℂ (y '' (I : Set ι))) :
    I.card + 1 = 2 * O.card ∧ ∀ j ∈ I, ∀ k ∉ O, x j k = 0 ∧ y j k = 0 := by
  obtain ⟨hc, hfx, hfy⟩ := hG
  have hΩ := finrank_omega O
  have u1 := rrk_le_finrank x U I
  have u2 := Submodule.finrank_mono hU
  have v1 := rrk_le_finrank y V I
  have v2 := Submodule.finrank_mono hV
  have fx : finrank ℂ (omega O) ≤ frk x I := Submodule.finrank_mono hx
  have fy : finrank ℂ (omega O) ≤ frk y I := Submodule.finrank_mono hy
  have ex : Submodule.span ℂ (x '' (I : Set ι)) = omega O :=
    (Submodule.eq_of_le_of_finrank_le hx (show frk x I ≤ _ by omega)).symm
  have ey : Submodule.span ℂ (y '' (I : Set ι)) = omega O :=
    (Submodule.eq_of_le_of_finrank_le hy (show frk y I ≤ _ by omega)).symm
  refine ⟨by omega, fun j hj k hk => ⟨?_, ?_⟩⟩
  · exact apply_eq_zero_of_mem_omega (ex ▸ Submodule.subset_span ⟨j, hj, rfl⟩) hk
  · exact apply_eq_zero_of_mem_omega (ey ▸ Submodule.subset_span ⟨j, hj, rfl⟩) hk


end ComponentAux

open ComponentAux in
theorem component_card {ι K : Type*} [DecidableEq ι] [Fintype K] [DecidableEq K]
    (x y : ι → K → ℂ) (I : Finset ι) (O : Finset K) (c : K → ι → ℂ)
    (hind : LinearIndependent ℂ (fun j : I => tens x y (j : ι)))
    (hexp : ∀ o ∈ O, ∑ j ∈ I, c o j • tens x y j = diagT o)
    (hcov : ∀ j ∈ I, ∃ o ∈ O, c o j ≠ 0)
    (hconn : SharesConnected I c O)
    (hO : O.Nonempty) :
    2 * O.card ≤ I.card + 1 ∧
      (I.card < 2 * O.card → ∀ j ∈ I, ∀ k ∉ O, x j k = 0 ∧ y j k = 0) := by
  have hId : ∀ o ∈ O, Ident x y (c o) I o := fun o ho => ident_of_eq (hexp o ho)
  have hId' : ∀ o ∈ O, Ident y x (c o) I o := fun o ho => (hId o ho).symm
  suffices key : I.card < 2 * O.card →
      I.card + 1 = 2 * O.card ∧ ∀ j ∈ I, ∀ k ∉ O, x j k = 0 ∧ y j k = 0 by
    refine ⟨?_, fun h => (key h).2⟩
    by_cases h : I.card < 2 * O.card
    · have := (key h).1
      omega
    · omega
  intro hsmall
  -- Step 1: `(Ω, Ω)` is violating; take a violating pair `(U, V)` of least total dimension.
  have hv₀ : Violating x y I (omega O) (omega O) (omega O) := by
    have hΩ := finrank_omega O
    have hsurv := Finset.card_le_card (fun j hj => (mem_surv.1 hj).1 :
      surv x y I (omega O) (omega O) ⊆ I)
    have := hO.card_pos
    exact ⟨le_rfl, le_rfl, by omega, by omega⟩
  obtain ⟨U, V, hv, hmin⟩ := exists_min_violating hv₀
  set A := surv x y I U V with hA
  -- Step 2: inequality (4) on the survivors `A`.
  have h4 : ∀ J ⊆ A, J.Nonempty → J.card + 1 ≤ rrk x U J + rrk y V J :=
    fun J hJA hJ => card_add_one_le_rrk hv hmin hJA hJ
  have hout : ∀ j ∈ I, j ∉ A → (∀ u ∈ U, x j ⬝ᵥ u = 0) ∧ (∀ v ∈ V, y j ⬝ᵥ v = 0) :=
    fun j hjI hj => orth_of_not_mem_surv hjI hj
  -- Steps 4–5: an output meeting `A` has its support inside `A`, and that support is good.
  have hstep : ∀ o ∈ O, (supp (c o) I ∩ A).Nonempty →
      supp (c o) I ⊆ A ∧ Good x y U V (supp (c o) I) :=
    fun o ho hne => supp_subset_and_good hind (hId o ho) h4 hout hne
  -- Step 6: some output meets `A`, else `U = V = 0`.
  have hmeet : ∃ o ∈ O, (supp (c o) I ∩ A).Nonempty := by
    by_contra hno
    have hoff : ∀ o ∈ O, ∀ j ∈ I, c o j ≠ 0 → j ∉ A := fun o ho j hj hc hjA =>
      hno ⟨o, ho, j, Finset.mem_inter.2 ⟨mem_supp.2 ⟨hj, hc⟩, hjA⟩⟩
    have hU0 : finrank ℂ U = 0 := finrank_eq_zero_of_orth hId hv.1
      fun o ho j hj hc => (hout j hj (hoff o ho j hj hc)).1
    have hV0 : finrank ℂ V = 0 := finrank_eq_zero_of_orth hId' hv.2.1
      fun o ho j hj hc => (hout j hj (hoff o ho j hj hc)).2
    have := hv.2.2.1
    omega
  -- By connectivity every output meets `A`.
  have hall : ∀ o ∈ O, (supp (c o) I ∩ A).Nonempty := by
    let S := O.filter (fun o => (supp (c o) I ∩ A).Nonempty)
    have hS : S = O := by
      apply hconn S (Finset.filter_subset _ _)
      · obtain ⟨o, ho, hne⟩ := hmeet
        exact ⟨o, Finset.mem_filter.2 ⟨ho, hne⟩⟩
      · rintro o ho o' ho' ⟨j, hjI, hj, hj'⟩
        obtain ⟨hoO, hne⟩ := Finset.mem_filter.1 ho
        have hjA : j ∈ A := (hstep o hoO hne).1 (mem_supp.2 ⟨hjI, hj⟩)
        exact Finset.mem_filter.2 ⟨ho', ⟨j, Finset.mem_inter.2 ⟨mem_supp.2 ⟨hjI, hj'⟩, hjA⟩⟩⟩
    intro o ho
    rw [← hS] at ho
    exact (Finset.mem_filter.1 ho).2
  -- Step 7: `I` is good. Step 8: the count.
  have hG := good_of_connected hconn hO hcov h4 fun o ho => hstep o ho (hall o ho)
  exact final_count hG hv.1 hv.2.1 (omega_le_span hId) (omega_le_span hId')

end O62Width

