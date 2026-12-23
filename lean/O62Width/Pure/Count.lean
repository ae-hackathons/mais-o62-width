import O62Width.Pure.Block

/-!
# E031: counting the kernel (lemmas L3, L8, L9, L11)

Lemmas L3 (`readout_onto`), L8 (`kernel_split`), L9 (`orbit_cost`) and L11 (`fixed_cost`) of
`BLUEPRINT-E031.md` (lab experiment `E031-lean-check-e006-single-frequency`), on the subspaces of
`Pure/Block.lean`. Main.lean's `pure_width` (L12) adds them up. L9 and L11
generalize E007's p = 5 counting (`budget`, `localKer`, `row_disjoint`, lab experiment E007).

## Definitions

* `active V`: the active units `A`; `blocks V κ O = ⋃_{b ∈ O} B_b`.
* `NO V κ O = ker V ⊓ rows B_O` (the blueprint's `N_O`).
* `RO V κ O`: tuples `(l_b)_{b : Fin m}` with `l_b ∈ L_b`, `l_b = 0` off `O` and `∑ l_b = 0`, the
  kernel of the sum map `∏_{b ∈ O} L_b → ℝ^p` (one slot per pair, so an external sum).
* `blockMap V κ : v ↦ (V (v cut to B_b))_b`, which maps `N_O` onto `R_O` (`map_NO`) with kernel
  `⊕_{b ∈ O} K_b` (`inf_ker_NO`).
* `tuples D G = ⊕_{b ∈ G} D_b` and `relMap σ : v ↦ (v_k − v_{σ⁻¹ k})_k`, for L9.

## Results

* L3: `readout_onto` (`V` is onto), `active_count` (`p + dim (ker V ⊓ rows A) = #A`),
  `readout_count` (`p + dim (ker V ⊓ rows A) ≤ H`).
* L8: `kernel_split` (`dim N_O = ∑_{b ∈ O} c_b + dim R_O`, any `O`), `kernel_sum` (the `N_O` of
  pairwise disjoint sets of pairs add up below `dim (ker V ⊓ rows A)`).
* L9: `orbit_cost` (`∑_{b ∈ O} c_b + dim R_O ≥ 2d` on a `σ`-orbit of `d ≥ 2` pairs) and
  `orbit_cost_NO` (`dim N_O ≥ 2d`).
* L11: `fixed_cost` (`1 ≤ c_b ≤ dim N_{b}`; true for every pair, used at the fixed one).
* All of them over the orbits: `kernel_count`, `2m ≤ dim (ker V ⊓ rows A) + #fixed`.

L12 is then `readout_count`, `kernel_count` and `card_fixed_le` with `omega` (after
`pure_assign` and `Fact (p = 2m+1)` from `Odd p`). Nothing here needs `p` prime.
-/

namespace O62Width.Pure

open Finset ComplexConjugate MAIS.O62.LowerBound Module

/-! ### Linear algebra: subspaces on disjoint supports -/

section Support

variable {ι κ M : Type} [AddCommGroup M] [Module ℝ M]

/-- `supp S`: the vectors `ι → M` that vanish off `S`. -/
def supp (S : Finset ι) : Submodule ℝ (ι → M) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv i hi
    simp [hu i hi, hv i hi]
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

/-- Subspaces supported on pairwise disjoint sets: the dimension of their sum is the sum of
their dimensions. -/
lemma finrank_sup_of_disjoint [Fintype ι] [FiniteDimensional ℝ M] (s : Finset κ)
    (B : κ → Finset ι) (E : κ → Submodule ℝ (ι → M))
    (hE : ∀ k ∈ s, ∀ v ∈ E k, ∀ i, i ∉ B k → v i = 0)
    (hB : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (B a) (B b)) :
    finrank ℝ (s.sup E : Submodule ℝ (ι → M)) = ∑ k ∈ s, finrank ℝ (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha,
      ← ih (fun k hk => hE k (mem_insert_of_mem hk))
        (fun a' ha' b hb => hB a' (mem_insert_of_mem ha') b (mem_insert_of_mem hb))]
    -- The rest vanishes on `B a`, so it meets `E a` only in `0`.
    have hle : t.sup E ≤ supp (t.biUnion B) := by
      refine Finset.sup_le fun k hk v hv i hi => hE k (mem_insert_of_mem hk) v hv i ?_
      exact fun h => hi (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)
    have hinf : E a ⊓ t.sup E = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      rw [Submodule.mem_bot]
      funext i
      by_cases hi : i ∈ B a
      · refine hle hv.2 i fun h => ?_
        obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp h
        exact Finset.disjoint_left.mp (hB a (mem_insert_self a t) k (mem_insert_of_mem hk)
          (fun e => ha (e ▸ hk))) hi hik
      · exact hE a (mem_insert_self a t) v hv.1 i hi
    have h := Submodule.finrank_sup_add_finrank_inf_eq (E a) (t.sup E)
    rw [hinf, finrank_bot, add_zero] at h
    exact h

/-- `rows B` has dimension `#B`. -/
lemma finrank_rows [Fintype ι] [DecidableEq ι] (B : Finset ι) : finrank ℝ (rows B) = B.card := by
  have hsup : rows B = B.sup fun j => Submodule.span ℝ {Pi.single j (1 : ℝ)} := by
    refine le_antisymm (fun v hv => ?_) (Finset.sup_le fun j hj => ?_)
    · have e : v = ∑ j ∈ B, v j • Pi.single j (1 : ℝ) := by
        funext i
        by_cases hi : i ∈ B
        · simp [Finset.sum_apply, Pi.single_apply, hi]
        · simp [Finset.sum_apply, Pi.single_apply, hi, hv i hi]
      rw [e, Finset.sup_eq_iSup]
      exact Submodule.sum_mem_biSup fun j _ =>
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      intro i hi
      simp [show i ≠ j from fun h => hi (h ▸ hj)]
  rw [hsup, finrank_sup_of_disjoint B (fun j => {j}) _ ?_ ?_]
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun j _ => finrank_span_singleton (by simp)
  · intro k _ v hv i hi
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [show i ≠ k by simpa using hi]
  · intro a _ b _ hab
    simpa using hab

end Support

/-! ### Cutting a real vector to a set -/

section Restrict

variable {ι : Type} [DecidableEq ι]

/-- `restrict B v`: `v` on `B`, zero off it. -/
def restrict (B : Finset ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v j := if j ∈ B then v j else 0
  map_add' u v := by
    funext j
    by_cases h : j ∈ B <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j ∈ B <;> simp [h]

lemma restrict_apply (B : Finset ι) (v : ι → ℝ) (j : ι) :
    restrict B v j = if j ∈ B then v j else 0 := rfl

lemma restrict_mem_rows (B : Finset ι) (v : ι → ℝ) : restrict B v ∈ rows B :=
  fun j hj => by simp [restrict_apply, hj]

lemma restrict_of_mem_rows {B : Finset ι} {v : ι → ℝ} (hv : v ∈ rows B) : restrict B v = v := by
  funext j
  by_cases h : j ∈ B
  · simp [restrict_apply, h]
  · simp [restrict_apply, h, hv j h]

lemma restrict_of_disjoint {B B' : Finset ι} (h : Disjoint B B') {v : ι → ℝ} (hv : v ∈ rows B') :
    restrict B v = 0 := by
  funext j
  by_cases hj : j ∈ B
  · simp [restrict_apply, hj, hv j (Finset.disjoint_left.mp h hj)]
  · simp [restrict_apply, hj]

end Restrict

/-! ### The kernel on a set of pairs, and its relation space -/

section Defs

variable {p m H : ℕ}

/-- The active units (nonzero readout column). -/
noncomputable def active (V : ZMod p → Fin H → ℝ) : Finset (Fin H) := by
  classical exact univ.filter (Active V)

/-- `B_O`: the units of the blocks of a set `O` of pairs. -/
noncomputable def blocks (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (O : Finset (Fin m)) :
    Finset (Fin H) := by
  classical exact O.biUnion (block V κ)

/-- `N_O = ker V ⊓ rows B_O`, the readout kernel on the blocks of `O`. -/
noncomputable def NO (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (O : Finset (Fin m)) :
    Submodule ℝ (Fin H → ℝ) :=
  LinearMap.ker (readout V) ⊓ rows (blocks V κ O)

/-- `R_O`: the tuples `(l_b)_b` with `l_b ∈ L_b`, `l_b = 0` off `O`, and `∑ l_b = 0`. This is the
kernel of the sum map `∏_{b ∈ O} L_b → ℝ^p` (an external direct sum: one slot per pair). -/
noncomputable def RO (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) (O : Finset (Fin m)) :
    Submodule ℝ (Fin m → ZMod p → ℝ) where
  carrier := {t | (∀ b, t b ∈ Lb V κ b) ∧ (∀ b, b ∉ O → t b = 0) ∧ ∑ b, t b = 0}
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
    refine ⟨fun b => add_mem (hu1 b) (hv1 b), fun b hb => ?_, ?_⟩
    · simp [hu2 b hb, hv2 b hb]
    · simp [Finset.sum_add_distrib, hu3, hv3]
  smul_mem' := by
    rintro c v ⟨hv1, hv2, hv3⟩
    refine ⟨fun b => Submodule.smul_mem _ c (hv1 b), fun b hb => ?_, ?_⟩
    · simp [hv2 b hb]
    · simp [← Finset.smul_sum, hv3]

/-- The block readouts `v ↦ (V (v cut to B_b))_b`. -/
noncomputable def blockMap (V : ZMod p → Fin H → ℝ) (κ : Fin H → Fin m) :
    (Fin H → ℝ) →ₗ[ℝ] (Fin m → ZMod p → ℝ) :=
  LinearMap.pi fun b => (readout V).comp (restrict (block V κ b))

end Defs

/-! ### Blocks of a set of pairs -/

section Blocks

variable {p m H : ℕ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

lemma mem_active {j : Fin H} : j ∈ active V ↔ Active V j := by
  classical
  simp [active]

lemma mem_blocks {O : Finset (Fin m)} {j : Fin H} : j ∈ blocks V κ O ↔ Active V j ∧ κ j ∈ O := by
  classical
  simp only [blocks, Finset.mem_biUnion, mem_block]
  constructor
  · rintro ⟨b, hb, ha, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨κ j, hb, ha, rfl⟩

lemma mem_RO {O : Finset (Fin m)} {t : Fin m → ZMod p → ℝ} :
    t ∈ RO V κ O ↔ (∀ b, t b ∈ Lb V κ b) ∧ (∀ b, b ∉ O → t b = 0) ∧ ∑ b, t b = 0 := Iff.rfl

lemma blockMap_apply (v : Fin H → ℝ) (b : Fin m) :
    blockMap V κ v b = readout V (restrict (block V κ b) v) := rfl

lemma block_subset_blocks {O : Finset (Fin m)} {b : Fin m} (hb : b ∈ O) :
    block V κ b ⊆ blocks V κ O := fun j hj => by
  obtain ⟨ha, rfl⟩ := mem_block.mp hj
  exact mem_blocks.mpr ⟨ha, hb⟩

lemma blocks_subset_active (O : Finset (Fin m)) : blocks V κ O ⊆ active V := fun _ hj =>
  mem_active.mpr (mem_blocks.mp hj).1

lemma blocks_subset_univ (O : Finset (Fin m)) : blocks V κ O ⊆ blocks V κ univ := fun _ hj =>
  mem_blocks.mpr ⟨(mem_blocks.mp hj).1, mem_univ _⟩

lemma disjoint_block_blocks {O : Finset (Fin m)} {b : Fin m} (hb : b ∉ O) :
    Disjoint (block V κ b) (blocks V κ O) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨-, rfl⟩ := mem_block.mp hj
  exact hb (mem_blocks.mp hj').2

lemma disjoint_blocks {O O' : Finset (Fin m)} (h : Disjoint O O') :
    Disjoint (blocks V κ O) (blocks V κ O') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact Finset.disjoint_left.mp h (mem_blocks.mp hj).2 (mem_blocks.mp hj').2

/-- A vector on the blocks of `O` is the sum of its cuts to those blocks. -/
lemma sum_restrict_blocks {O : Finset (Fin m)} {v : Fin H → ℝ} (hv : v ∈ rows (blocks V κ O)) :
    ∑ b ∈ O, restrict (block V κ b) v = v := by
  funext j
  rw [Finset.sum_apply]
  simp only [restrict_apply]
  by_cases hj : Active V j ∧ κ j ∈ O
  · rw [Finset.sum_eq_single (κ j)]
    · rw [ite_eq_left (mem_block.mpr ⟨hj.1, rfl⟩)]
    · intro b _ hb
      rw [ite_eq_right fun h => hb (mem_block.mp h).2.symm]
    · intro h
      exact absurd hj.2 h
  · rw [hv j fun h => hj (mem_blocks.mp h)]
    simp

/-- The block readouts map `N_O` onto `R_O`. -/
lemma map_NO (O : Finset (Fin m)) : (NO V κ O).map (blockMap V κ) = RO V κ O := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, ⟨hker, hv⟩, rfl⟩
    refine mem_RO.mpr ⟨fun b => ⟨_, restrict_mem_rows _ v, rfl⟩, fun b hb => ?_, ?_⟩
    · rw [blockMap_apply, restrict_of_disjoint (disjoint_block_blocks hb) hv, map_zero]
    · simp only [blockMap_apply]
      rw [← map_sum, sum_restrict_blocks (rows_mono (blocks_subset_univ O) hv)]
      exact hker
  · intro t ht
    obtain ⟨hL, hO, hsum⟩ := mem_RO.mp ht
    choose u hu hut using hL
    refine ⟨∑ b ∈ O, u b, ⟨?_, ?_⟩, ?_⟩
    · show readout V (∑ b ∈ O, u b) = 0
      rw [map_sum]
      simp_rw [hut]
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ O) fun b _ hb => hO b hb
    · exact Submodule.sum_mem _ fun b hb => rows_mono (block_subset_blocks hb) (hu b)
    · funext b'
      rw [blockMap_apply, map_sum, map_sum, Finset.sum_eq_single b']
      · rw [restrict_of_mem_rows (hu b'), hut]
      · intro b _ hb
        rw [restrict_of_disjoint (block_disjoint (Ne.symm hb)) (hu b), map_zero]
      · intro hb'
        rw [restrict_of_mem_rows (hu b'), hut, hO b' hb']

/-- The part of `N_O` that every block readout kills is the sum of the block kernels `K_b`. -/
lemma inf_ker_NO (O : Finset (Fin m)) :
    NO V κ O ⊓ LinearMap.ker (blockMap V κ) = O.sup (Kb V κ) := by
  classical
  apply le_antisymm
  · rintro v ⟨⟨-, hv⟩, hΦ⟩
    rw [← sum_restrict_blocks hv, Finset.sup_eq_iSup]
    refine Submodule.sum_mem_biSup fun b _ => ⟨?_, restrict_mem_rows _ v⟩
    exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hΦ) b)
  · refine Finset.sup_le fun b hb v hv => ⟨⟨hv.1, rows_mono (block_subset_blocks hb) hv.2⟩, ?_⟩
    show blockMap V κ v = 0
    funext b'
    rw [blockMap_apply]
    by_cases h : b' = b
    · subst h
      rw [restrict_of_mem_rows hv.2]
      exact hv.1
    · rw [restrict_of_disjoint (block_disjoint h) hv.2, map_zero]
      rfl

end Blocks

/-! ### L3 -/

section L3

variable {p m H : ℕ} [NeZero p]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- **L3 (`readout_onto`).** The readout of an exact fit is onto: the input pair `(s, 0)` is
mapped to the basis vector `e_s`. -/
theorem readout_onto (hfit : IsExactFitP p H x y V) : LinearMap.range (readout V) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (ZMod p)).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  refine ⟨fun j => (x j s + y j 0) ^ 2, ?_⟩
  funext c
  rw [readout_apply, hfit s 0 c, add_zero, Pi.basisFun_apply, Pi.single_apply]
  simp only [eq_comm]

/-- **L3, counted.** `#A = p + dim (ker V ⊓ rows A)` for the active units `A`. Inactive columns
are zero, so `V` already maps `rows A` onto `ℝ^p`; nothing is deleted. -/
theorem active_count (hfit : IsExactFitP p H x y V) :
    p + finrank ℝ (LinearMap.ker (readout V) ⊓ rows (active V) : Submodule ℝ (Fin H → ℝ)) =
      (active V).card := by
  classical
  have h := finrank_map_add_finrank_inf_ker (readout V) (rows (active V))
  have hmap : (rows (active V)).map (readout V) = ⊤ := by
    rw [eq_top_iff, ← readout_onto hfit]
    rintro _ ⟨v, rfl⟩
    refine ⟨restrict (active V) v, restrict_mem_rows _ v, ?_⟩
    funext c
    simp only [readout_apply, restrict_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ active V
    · simp [hj]
    · have hj' : ¬ Active V j := by simpa [active] using hj
      simp [hj, eq_zero_of_not_active hj' c]
  rw [hmap, finrank_top, Module.finrank_fintype_fun_eq_card, ZMod.card, inf_comm,
    finrank_rows] at h
  exact h

/-- **L3, as L12 uses it.** `p + dim (ker V ⊓ rows A) ≤ H`. -/
theorem readout_count (hfit : IsExactFitP p H x y V) :
    p + finrank ℝ (LinearMap.ker (readout V) ⊓ rows (active V) : Submodule ℝ (Fin H → ℝ)) ≤ H := by
  rw [active_count hfit]
  simpa using Finset.card_le_univ (active V)

end L3

/-! ### L8 -/

section L8

variable {p m H : ℕ} [NeZero p] {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

/-- **L8 (`kernel_split`, E006 eq. 3 on `O`).** For any set `O` of pairs,
`dim N_O = ∑_{b ∈ O} c_b + dim R_O`. -/
theorem kernel_split (O : Finset (Fin m)) :
    finrank ℝ (NO V κ O) = ∑ b ∈ O, finrank ℝ (Kb V κ b) + finrank ℝ (RO V κ O) := by
  have h := finrank_map_add_finrank_inf_ker (blockMap V κ) (NO V κ O)
  rw [map_NO, inf_ker_NO, finrank_sup_of_disjoint O (block V κ) (Kb V κ)
    (fun b _ v hv i hi => Kb_le_rows b hv i hi) (fun a _ b _ hab => block_disjoint hab)] at h
  omega

omit [NeZero p] in
/-- **L8, second half.** The `N_O` of pairwise disjoint sets of pairs sit on disjoint rows inside
`ker V ⊓ rows A`, so their dimensions add up below its dimension. -/
theorem kernel_sum (S : Finset (Finset (Fin m)))
    (hS : ∀ O ∈ S, ∀ O' ∈ S, O ≠ O' → Disjoint O O') :
    ∑ O ∈ S, finrank ℝ (NO V κ O) ≤
      finrank ℝ (LinearMap.ker (readout V) ⊓ rows (active V) : Submodule ℝ (Fin H → ℝ)) := by
  rw [← finrank_sup_of_disjoint S (blocks V κ) (NO V κ) (fun O _ v hv i hi => hv.2 i hi)
    (fun O hO O' hO' h => disjoint_blocks (hS O hO O' hO' h))]
  exact Submodule.finrank_mono
    (Finset.sup_le fun O _ => inf_le_inf_left _ (rows_mono (blocks_subset_active O)))

end L8

/-! ### Relation tuples around a cycle -/

section Relations

variable {m : ℕ} {X : Type} [AddCommGroup X] [Module ℝ X]

/-- `tuples D G`: tuples with entry `b` in `D b` for `b ∈ G` and `0` off `G`
(the external direct sum `⊕_{b ∈ G} D_b`). -/
def tuples (D : Fin m → Submodule ℝ X) (G : Finset (Fin m)) : Submodule ℝ (Fin m → X) where
  carrier := {v | ∀ b, (b ∈ G → v b ∈ D b) ∧ (b ∉ G → v b = 0)}
  zero_mem' := fun _ => ⟨fun _ => zero_mem _, fun _ => rfl⟩
  add_mem' := by
    intro u v hu hv b
    refine ⟨fun hb => add_mem ((hu b).1 hb) ((hv b).1 hb), fun hb => ?_⟩
    simp [(hu b).2 hb, (hv b).2 hb]
  smul_mem' := by
    intro c v hv b
    refine ⟨fun hb => Submodule.smul_mem _ c ((hv b).1 hb), fun hb => ?_⟩
    simp [(hv b).2 hb]

/-- The relation map `v ↦ (v_k − v_{σ⁻¹ k})_k`: the tuple `v_b` at `b`, `−v_b` at `σ b`,
summed over `b`. -/
def relMap (σ : Equiv.Perm (Fin m)) : (Fin m → X) →ₗ[ℝ] (Fin m → X) :=
  LinearMap.id - LinearMap.funLeft ℝ X σ.symm

lemma relMap_apply (σ : Equiv.Perm (Fin m)) (v : Fin m → X) (k : Fin m) :
    relMap σ v k = v k - v (σ.symm k) := rfl

/-- `dim ⊕_{b ∈ G} D_b ≥ ∑_{b ∈ G} dim D_b`. -/
lemma finrank_tuples [FiniteDimensional ℝ X] (D : Fin m → Submodule ℝ X) (G : Finset (Fin m)) :
    ∑ b ∈ G, finrank ℝ (D b) ≤ finrank ℝ (tuples D G) := by
  classical
  let E : Fin m → Submodule ℝ (Fin m → X) := fun b => (D b).map (LinearMap.single ℝ (fun _ => X) b)
  have hE : ∀ b, finrank ℝ (E b) = finrank ℝ (D b) := fun b =>
    ((D b).equivMapOfInjective _ fun u w h => by simpa using congrFun h b).finrank_eq.symm
  have hsup := finrank_sup_of_disjoint G (fun b => {b}) E ?_ ?_
  · calc ∑ b ∈ G, finrank ℝ (D b) = ∑ b ∈ G, finrank ℝ (E b) := by simp only [hE]
      _ = finrank ℝ (G.sup E : Submodule ℝ (Fin m → X)) := hsup.symm
      _ ≤ finrank ℝ (tuples D G) := Submodule.finrank_mono (Finset.sup_le fun b hb => ?_)
    rintro _ ⟨w, hw, rfl⟩ c
    refine ⟨fun _ => ?_, fun hc => ?_⟩
    · by_cases h : c = b
      · subst h
        simpa using hw
      · simp [h]
    · have h : c ≠ b := fun h => hc (h ▸ hb)
      simp [h]
  · rintro b _ _ ⟨w, _, rfl⟩ i hi
    simp [show i ≠ b by simpa using hi]
  · intro a _ b _ hab
    simpa using hab

/-- A tuple killed by the relation map is constant along cycles of `σ`. -/
lemma const_of_relMap {σ : Equiv.Perm (Fin m)} {v : Fin m → X} (hv : relMap σ v = 0)
    {a b : Fin m} (h : σ.SameCycle a b) : v a = v b := by
  have hs : ∀ k, v (σ k) = v k := fun k => by
    have e := congrFun hv (σ k)
    rw [relMap_apply, Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at e
    exact e
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]

/-- E006's count for `g = d`: if `d ≥ 2` subspaces of dimension 1 or 2 are not all one line,
`∑ dim D_b ≥ d + dim ⋂ D_b`. -/
lemma sum_finrank_ge [FiniteDimensional ℝ X] (O : Finset (Fin m)) (D : Fin m → Submodule ℝ X)
    (hd : 2 ≤ O.card) (h1 : ∀ b ∈ O, 1 ≤ finrank ℝ (D b)) (h2 : ∀ b ∈ O, finrank ℝ (D b) ≤ 2)
    (hline : ∀ L : Submodule ℝ X, (∀ b ∈ O, D b = L) → finrank ℝ L = 1 → False) :
    O.card + finrank ℝ (O.inf D : Submodule ℝ X) ≤ ∑ b ∈ O, finrank ℝ (D b) := by
  classical
  have hI : ∀ b ∈ O, finrank ℝ (O.inf D : Submodule ℝ X) ≤ finrank ℝ (D b) :=
    fun b hb => Submodule.finrank_mono (Finset.inf_le hb)
  have hsum1 : O.card ≤ ∑ b ∈ O, finrank ℝ (D b) := by
    simpa using Finset.card_nsmul_le_sum O (fun b => finrank ℝ (D b)) 1 h1
  obtain ⟨b0, hb0⟩ : O.Nonempty := Finset.card_pos.mp (by omega)
  have hi2 : finrank ℝ (O.inf D : Submodule ℝ X) ≤ 2 := (hI b0 hb0).trans (h2 b0 hb0)
  by_cases hi0 : finrank ℝ (O.inf D : Submodule ℝ X) = 0
  · omega
  by_cases hall : ∀ b ∈ O, finrank ℝ (D b) = 1
  · exfalso
    have hi1 : finrank ℝ (O.inf D : Submodule ℝ X) = 1 := by
      have := hI b0 hb0
      rw [hall b0 hb0] at this
      omega
    refine hline (O.inf D) (fun b hb => ?_) hi1
    exact (Submodule.eq_of_le_of_finrank_eq (Finset.inf_le hb) (by rw [hi1, hall b hb])).symm
  push Not at hall
  obtain ⟨b1, hb1, hne⟩ := hall
  have hb1' : finrank ℝ (D b1) = 2 := by
    have := h1 b1 hb1
    have := h2 b1 hb1
    omega
  have hsum2 : O.card + 1 ≤ ∑ b ∈ O, finrank ℝ (D b) := by
    rw [← Finset.add_sum_erase O _ hb1, hb1']
    have h := Finset.card_nsmul_le_sum (O.erase b1) (fun b => finrank ℝ (D b)) 1
      (fun b hb => h1 b (Finset.mem_of_mem_erase hb))
    have hc := Finset.card_erase_of_mem hb1
    simp only [smul_eq_mul, mul_one] at h
    omega
  by_cases hi : finrank ℝ (O.inf D : Submodule ℝ X) = 2
  · have h := Finset.card_nsmul_le_sum O (fun b => finrank ℝ (D b)) 2 (fun b hb => hi ▸ hI b hb)
    simp only [smul_eq_mul] at h
    omega
  · omega

end Relations

/-! ### L9 and L11 -/

section Cost

variable {p m H : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)]
variable {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ} {κ : Fin H → Fin m}

/-- **L11 (`fixed_cost`).** Every pair `b`, in particular a fixed one, has
`dim N_{b} ≥ c_b ≥ 1`. -/
theorem fixed_cost (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    (b : Fin m) : 1 ≤ finrank ℝ (Kb V κ b) ∧ finrank ℝ (Kb V κ b) ≤ finrank ℝ (NO V κ {b}) := by
  refine ⟨one_le_finrank_Kb hfit hκ b, ?_⟩
  rw [kernel_split, Finset.sum_singleton]
  omega

/-- The relation tuples of the pairs `G ⊆ O` lie in `R_O`: for `v ∈ D_b`, the tuple with `v` at `b`
and `−v` at `σ b` is in `R_O`, because `D_b ≤ L_b` and `D_b ≤ L_{σ b}` (L6). -/
lemma relMap_le_RO (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {O G : Finset (Fin m)} (hO : ∀ b ∈ O, sigma (p := p) b ∈ O)
    (hmove : ∀ b ∈ O, sigma (p := p) b ≠ b) (hG : G ⊆ O) :
    (tuples (Db V κ x) G).map (relMap (sigma (p := p))) ≤ RO V κ O := by
  rintro _ ⟨v, hv, rfl⟩
  have hL : ∀ k, v k ∈ Lb V κ k := fun k => by
    by_cases hk : k ∈ G
    · exact Db_le_Lb k ((hv k).1 hk)
    · rw [(hv k).2 hk]
      exact zero_mem _
  have hL' : ∀ k, v ((sigma (p := p)).symm k) ∈ Lb V κ k := fun k => by
    by_cases hk : (sigma (p := p)).symm k ∈ G
    · have h := Db_le_Lb_sigma hfit hκ (hmove _ (hG hk)) ((hv _).1 hk)
      rwa [Equiv.apply_symm_apply] at h
    · rw [(hv _).2 hk]
      exact zero_mem _
  refine mem_RO.mpr ⟨fun k => sub_mem (hL k) (hL' k), fun k hk => ?_, ?_⟩
  · have h1 : k ∉ G := fun h => hk (hG h)
    have h2 : (sigma (p := p)).symm k ∉ G := fun h => by
      have := hO _ (hG h)
      rw [Equiv.apply_symm_apply] at this
      exact hk this
    rw [relMap_apply, (hv k).2 h1, (hv _).2 h2, sub_zero]
  · simp only [relMap_apply, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (sigma (p := p)).symm v, sub_self]

/-- **L9 (`orbit_cost`, E006 "Counting the cost").** A `σ`-orbit `O` with `d ≥ 2` pairs has
`∑_{b ∈ O} c_b + dim R_O ≥ 2d`. -/
theorem orbit_cost (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {O : Finset (Fin m)} (hO : ∀ b ∈ O, sigma (p := p) b ∈ O)
    (hcyc : ∀ a ∈ O, ∀ b ∈ O, (sigma (p := p)).SameCycle a b) (hd : 2 ≤ O.card) :
    2 * O.card ≤ ∑ b ∈ O, finrank ℝ (Kb V κ b) + finrank ℝ (RO V κ O) := by
  classical
  -- No pair of `O` is fixed: a fixed pair is alone in its orbit.
  have hmove : ∀ b ∈ O, sigma (p := p) b ≠ b := by
    intro b hb hfix
    have hall : ∀ a ∈ O, a = b := fun a ha => by
      obtain ⟨i, hi⟩ := hcyc b hb a ha
      rw [← hi, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix]
    have : O.card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha a' ha' => (hall a ha).trans (hall a' ha').symm
    omega
  have hc1 : ∀ b ∈ O, 1 ≤ finrank ℝ (Kb V κ b) := fun b _ => one_le_finrank_Kb hfit hκ b
  have hD1 : ∀ b, finrank ℝ (Kb V κ b) = 1 → 1 ≤ finrank ℝ (Db V κ x b) := fun b hb => by
    have h := (one_kernel hfit hκ b hb).2
    rw [Ne, ← Submodule.finrank_eq_zero] at h
    omega
  -- `G`: the pairs of `O` with `c_b = 1`; `T = ⊕_{b ∈ G} D_b`; `ψ` the relation map.
  set G := O.filter fun b => finrank ℝ (Kb V κ b) = 1 with hG
  have hGO : G ⊆ O := Finset.filter_subset _ _
  set T := tuples (Db V κ x) G with hTdef
  set ψ := relMap (X := ZMod p → ℝ) (sigma (p := p) (m := m)) with hψ
  have hT : ∑ b ∈ G, finrank ℝ (Db V κ x b) ≤ finrank ℝ T := finrank_tuples _ _
  have hR : finrank ℝ (T.map ψ) ≤ finrank ℝ (RO V κ O) :=
    Submodule.finrank_mono (relMap_le_RO hfit hκ hO hmove hGO)
  have hrn := finrank_map_add_finrank_inf_ker ψ T
  -- A kernel element is constant on `O` and zero off `G`; so it is zero if it vanishes somewhere
  -- on `O`.
  have hzero : ∀ v ∈ T ⊓ LinearMap.ker ψ, ∀ b0 ∈ O, v b0 = 0 → v = 0 := by
    rintro v ⟨hvT, hvk⟩ b0 hb0 h0
    funext b
    by_cases hb : b ∈ O
    · rw [← const_of_relMap (LinearMap.mem_ker.mp hvk) (hcyc b0 hb0 b hb), h0]
      rfl
    · exact (hvT b).2 fun h => hb (hGO h)
  by_cases hGall : ∀ b ∈ O, finrank ℝ (Kb V κ b) = 1
  · -- `g = d`: the kernel embeds in `⋂ D_b`, and L10 rules out one common line.
    obtain ⟨b0, hb0⟩ : O.Nonempty := Finset.card_pos.mp (by omega)
    have hGeq : G = O := Finset.filter_true_of_mem hGall
    have hker : finrank ℝ (T ⊓ LinearMap.ker ψ : Submodule ℝ (Fin m → ZMod p → ℝ)) ≤
        finrank ℝ (O.inf (Db V κ x) : Submodule ℝ (ZMod p → ℝ)) := by
      have h := finrank_map_add_finrank_inf_ker
        (LinearMap.proj b0 : (Fin m → ZMod p → ℝ) →ₗ[ℝ] (ZMod p → ℝ)) (T ⊓ LinearMap.ker ψ)
      have h0 : (T ⊓ LinearMap.ker ψ) ⊓
          LinearMap.ker (LinearMap.proj b0 : (Fin m → ZMod p → ℝ) →ₗ[ℝ] (ZMod p → ℝ)) = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨hv, hv0⟩
        rw [Submodule.mem_bot]
        exact hzero v hv b0 hb0 hv0
      rw [h0, finrank_bot, add_zero] at h
      rw [← h]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_finsetInf]
      intro b hb
      rw [LinearMap.proj_apply, const_of_relMap (LinearMap.mem_ker.mp hv.2) (hcyc b0 hb0 b hb)]
      exact (hv.1 b).1 (hGeq ▸ hb)
    have hlines := sum_finrank_ge O (Db V κ x) hd (fun b hb => hD1 b (hGall b hb))
      (fun b _ => finrank_Db_le_two b)
      (fun L hL hL1 => no_common_line hfit hκ hO ⟨b0, hb0, hmove b0 hb0⟩ hGall hL hL1)
    have hcsum : ∑ b ∈ O, finrank ℝ (Kb V κ b) = O.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl hGall
    rw [hGeq] at hT
    omega
  · -- `g < d`: the relation map is injective on `T`.
    push Not at hGall
    obtain ⟨b0, hb0, hc0⟩ := hGall
    have hker : finrank ℝ (T ⊓ LinearMap.ker ψ : Submodule ℝ (Fin m → ZMod p → ℝ)) = 0 := by
      rw [Submodule.finrank_eq_zero, eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      exact hzero v hv b0 hb0 ((hv.1 b0).2 fun h => hc0 (Finset.mem_filter.mp h).2)
    have hkey : 2 * O.card ≤
        ∑ b ∈ O, finrank ℝ (Kb V κ b) + ∑ b ∈ G, finrank ℝ (Db V κ x b) := by
      rw [hG, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      split_ifs with h
      · have := hD1 b h
        omega
      · have := hc1 b hb
        omega
    omega

/-- **L9 with L8.** A `σ`-orbit `O` with `d ≥ 2` pairs has `dim N_O ≥ 2d`. -/
theorem orbit_cost_NO (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j))
    {O : Finset (Fin m)} (hO : ∀ b ∈ O, sigma (p := p) b ∈ O)
    (hcyc : ∀ a ∈ O, ∀ b ∈ O, (sigma (p := p)).SameCycle a b) (hd : 2 ≤ O.card) :
    2 * O.card ≤ finrank ℝ (NO V κ O) := by
  rw [kernel_split]
  exact orbit_cost hfit hκ hO hcyc hd

/-- **L8, L9 and L11 summed over the `σ`-orbits.** A pair costs `1` if `σ` fixes it and `2`
otherwise, so `2m ≤ dim (ker V ⊓ rows A) + #fixed`. With `readout_count` and `card_fixed_le` this
is `pure_width` (L12). -/
theorem kernel_count (hfit : IsExactFitP p H x y V) (hκ : ∀ j, Active V j → OnPair (x j) (κ j)) :
    2 * m ≤ finrank ℝ (LinearMap.ker (readout V) ⊓ rows (active V) : Submodule ℝ (Fin H → ℝ)) +
      (univ.filter fun b : Fin m => sigma (p := p) b = b).card := by
  classical
  -- `orb a`: the `σ`-orbit of `a`; `S`: the set of orbits; `cost b`: `1` if fixed, else `2`.
  let orb : Fin m → Finset (Fin m) := fun a => univ.filter fun b => (sigma (p := p)).SameCycle a b
  have mem_orb : ∀ a b, b ∈ orb a ↔ (sigma (p := p)).SameCycle a b := fun a b => by simp [orb]
  let S := univ.image orb
  let cost : Fin m → ℕ := fun b => if sigma (p := p) b = b then 1 else 2
  have horb_eq : ∀ a b, (sigma (p := p)).SameCycle a b → orb a = orb b := fun a b h => by
    ext c
    rw [mem_orb, mem_orb]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have hdisj : ∀ O ∈ S, ∀ O' ∈ S, O ≠ O' → Disjoint O O' := by
    intro O hO O' hO' hne
    obtain ⟨a, -, rfl⟩ := mem_image.mp hO
    obtain ⟨a', -, rfl⟩ := mem_image.mp hO'
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [mem_orb] at hc hc'
    exact hne (horb_eq a a' (hc.trans hc'.symm))
  -- Each orbit pays its cost (L11 for a fixed pair, L9 otherwise).
  have hcost : ∀ O ∈ S, ∑ b ∈ O, cost b ≤ finrank ℝ (NO V κ O) := by
    intro O hO
    obtain ⟨a, -, rfl⟩ := mem_image.mp hO
    by_cases ha : sigma (p := p) a = a
    · have hsingle : orb a = {a} := by
        ext c
        rw [mem_orb, mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha i
        · rintro rfl
          exact Equiv.Perm.SameCycle.refl _ _
      rw [hsingle, sum_singleton]
      have h := fixed_cost hfit hκ a
      have hc : cost a = 1 := ite_eq_left ha
      omega
    · have hmov : ∀ b ∈ orb a, sigma (p := p) b ≠ b := fun b hb hfix => by
        obtain ⟨i, hi⟩ := ((mem_orb a b).mp hb).symm
        rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
        exact ha (hi ▸ hfix)
      have hsum : ∑ b ∈ orb a, cost b = 2 * (orb a).card := by
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        exact sum_congr rfl fun b hb => by simp [cost, hmov b hb]
      rw [hsum]
      refine orbit_cost_NO hfit hκ (fun b hb => ?_) (fun b hb c hc => ?_) ?_
      · rw [mem_orb] at hb ⊢
        exact Equiv.Perm.sameCycle_apply_right.mpr hb
      · rw [mem_orb] at hb hc
        exact hb.symm.trans hc
      · have hsub : ({a, sigma (p := p) a} : Finset (Fin m)) ⊆ orb a := by
          intro c hc
          rw [mem_insert, mem_singleton] at hc
          rw [mem_orb]
          rcases hc with rfl | rfl
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
        have h := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm ha)] at h
        exact h
  -- The orbits partition the pairs.
  have hunion : S.biUnion id = univ := by
    ext b
    simp only [mem_biUnion, mem_univ, iff_true, id]
    exact ⟨orb b, mem_image_of_mem _ (mem_univ b), (mem_orb b b).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
  have htotal : ∑ b, cost b = ∑ O ∈ S, ∑ b ∈ O, cost b := by
    rw [← hunion, Finset.sum_biUnion (t := id) fun O hO O' hO' hne => hdisj O hO O' hO' hne]
    rfl
  have hcostsum : ∑ b, cost b + (univ.filter fun b : Fin m => sigma (p := p) b = b).card =
      2 * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun b => sigma (p := p) b = b)
    simp only [cost, Finset.sum_ite, sum_const, smul_eq_mul, mul_one, card_univ,
      Fintype.card_fin] at h1 ⊢
    omega
  have h1 := kernel_sum (V := V) (κ := κ) S hdisj
  have h2 := Finset.sum_le_sum hcost
  omega

end Cost

end O62Width.Pure
