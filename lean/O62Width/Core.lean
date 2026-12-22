import O62Width.Reduce
import O62Width.Component
import O62Width.Leak
import O62Width.Minor
import O62Width.Cycles
import O62Width.ErrorRank

/-!
# The algebraic core of Theorem A (E021, Sections 1–3)

From the reduced Fourier data of a network with `n` remaining neurons, `n ≥ 4m − ⌊(m+f)/2⌋`.

Outline (`BLUEPRINT-A.md`, Section 2f):
1. Take the row tensors on nonzero frequencies, a basis `B` of them (`exists_basis_subset`),
   and re-express each output `i` in that basis (`W'`). Reality gives `W' (−i) = conj (W' i)`.
2. Group outputs into components of the sharing graph; each is a union of pairs `{i, −i}`.
   `component_card` gives at least `4h − 1` rows for `h` pairs. Count: `r ≥ 4m − s − b`,
   `s + 2b ≤ m`, with `s` saving singletons and `b` larger saving components.
3. `acyclic_part` on the doubling permutation of pairs breaks the cycles among saving singletons.
4. `leak` gives a nonzero error at the doubled pair of each remaining singleton, and
   `rank_ge_of_triangular` turns these into `rank E ≥ |S'|`.
5. `error_rank`: `rank E + r ≤ n`. Arithmetic finishes.
-/

namespace O62Width

open Finset ComplexConjugate MAIS.O62.LowerBound

/-- The nonzero frequencies mod `p`. -/
abbrev NZ (p : ℕ) := {k : ZMod p // k ≠ 0}

/-! ### Frequency pairs -/

section Pairs

variable {p m : ℕ}

/-- Negation of a nonzero frequency. -/
def negK (k : NZ p) : NZ p := ⟨-k.1, neg_ne_zero.mpr k.2⟩

/-- In `ZMod p` with `p = 2m+1`, `2a = 0` forces `a = 0`. -/
lemma eq_zero_of_two_mul (hpm : p = 2 * m + 1) {a : ZMod p} (h : 2 * a = 0) : a = 0 := by
  have h1 : ((m + 1 : ℕ) : ZMod p) * 2 = 1 := by
    have : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpm]; exact ZMod.natCast_self p
    push_cast at this ⊢
    linear_combination this
  calc a = ((m + 1 : ℕ) : ZMod p) * 2 * a := by rw [h1, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

variable [hpm : Fact (p = 2 * m + 1)]

/-- The frequency `b + 1` of pair `b`. -/
def kp (b : Fin m) : NZ p := ⟨fr b, fr_ne_zero hpm.out b⟩

/-- The frequency `-(b + 1)` of pair `b`. -/
def kn (b : Fin m) : NZ p := negK (kp b)

/-- The frequency `2 (b + 1)`, twice the positive frequency of pair `b`. -/
def dbl (b : Fin m) : NZ p :=
  ⟨2 * fr b, fun h => fr_ne_zero hpm.out b (eq_zero_of_two_mul hpm.out h)⟩

/-- The pair of a nonzero frequency `k`: the `b` with `k = ±(b + 1)`. -/
noncomputable def pairOf (k : NZ p) : Fin m := (exists_fr hpm.out k.2).choose

lemma pairOf_spec (k : NZ p) :
    k.1 = fr (pairOf (m := m) k) ∨ k.1 = -fr (pairOf (m := m) k) :=
  (exists_fr hpm.out k.2).choose_spec

/-- A frequency is `kp` or `kn` of its pair. -/
lemma eq_kp_or_kn (k : NZ p) : k = kp (pairOf (m := m) k) ∨ k = kn (pairOf (m := m) k) := by
  rcases pairOf_spec (m := m) k with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma kp_ne_kn (b : Fin m) : (kp b : NZ p) ≠ kn b := by
  intro h
  have h' : (fr b : ZMod p) = -fr b := congrArg Subtype.val h
  exact fr_ne_neg hpm.out b b h'

lemma negK_kp (b : Fin m) : negK (kp b : NZ p) = kn b := rfl

lemma pairOf_kp (b : Fin m) : pairOf (kp b : NZ p) = b := by
  rcases pairOf_spec (m := m) (kp b : NZ p) with h | h
  · exact (fr_inj hpm.out h.symm)
  · exact absurd h (fr_ne_neg hpm.out _ _)

lemma pairOf_kn (b : Fin m) : pairOf (kn b : NZ p) = b := by
  rcases pairOf_spec (m := m) (kn b : NZ p) with h | h
  · exact absurd h.symm (fr_ne_neg hpm.out _ _)
  · exact (fr_inj hpm.out (neg_injective h).symm)

/-- `pairOf k = b` exactly for the two frequencies `±(b + 1)`. -/
lemma pairOf_eq_iff (k : NZ p) (b : Fin m) : pairOf k = b ↔ k = kp b ∨ k = kn b := by
  constructor
  · rintro rfl; exact eq_kp_or_kn k
  · rintro (rfl | rfl)
    · exact pairOf_kp b
    · exact pairOf_kn b

/-- The doubling map on pairs, `[k] ↦ [2k]`. -/
noncomputable def sigmaFun (b : Fin m) : Fin m := pairOf (dbl (p := p) b)

lemma sigmaFun_injective : Function.Injective (sigmaFun (p := p) (m := m)) := by
  intro b b' h
  have h2 := pairOf_spec (m := m) (dbl b : NZ p)
  have h3 := pairOf_spec (m := m) (dbl b' : NZ p)
  simp only [sigmaFun] at h
  rw [h] at h2
  simp only [dbl] at h2 h3
  have key : (fr b : ZMod p) = fr b' ∨ (fr b : ZMod p) = -fr b' := by
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp (eq_zero_of_two_mul hpm.out (by linear_combination h2 - h3)))
    · exact Or.inr (eq_neg_of_add_eq_zero_left
        (eq_zero_of_two_mul hpm.out (by linear_combination h2 + h3)))
    · exact Or.inr (eq_neg_of_add_eq_zero_left
        (eq_zero_of_two_mul hpm.out (by linear_combination h2 + h3)))
    · exact Or.inl (sub_eq_zero.mp (eq_zero_of_two_mul hpm.out (by linear_combination h2 - h3)))
  rcases key with k | k
  · exact fr_inj hpm.out k
  · exact absurd k (fr_ne_neg hpm.out _ _)

/-- The doubling permutation of the `m` pairs. -/
noncomputable def sigma : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (sigmaFun (p := p)) (Finite.injective_iff_bijective.mp sigmaFun_injective)

lemma sigma_apply (b : Fin m) : sigma (p := p) b = pairOf (dbl (p := p) b) := rfl

/-- `σ b = b'` means `2 (b+1) = ±(b'+1)`. -/
lemma sigma_eq_iff (b b' : Fin m) :
    sigma (p := p) b = b' ↔ (2 * fr b : ZMod p) = fr b' ∨ (2 * fr b : ZMod p) = -fr b' := by
  rw [sigma_apply, pairOf_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- A pair fixed by doubling has `3 (b+1) = p`. -/
lemma three_mul_eq_of_fixed {b : Fin m} (h : sigma (p := p) b = b) : 3 * ((b : ℕ) + 1) = p := by
  rcases (sigma_eq_iff b b).mp h with h | h
  · exact absurd (by linear_combination h : (fr b : ZMod p) = 0) (fr_ne_zero hpm.out b)
  · have h3 : (((3 * ((b : ℕ) + 1) : ℕ)) : ZMod p) = 0 := by
      simp only [fr] at h; push_cast at h ⊢; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have hb := b.2
    have hp := hpm.out
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h3 (by omega)

/-- Doubling has at most `f` fixed pairs, `f = 1` if `3 ∣ p` and `0` otherwise. -/
lemma card_fixed_le :
    (univ.filter fun v : Fin m => sigma (p := p) v = v).card ≤ if 3 ∣ p then 1 else 0 := by
  split_ifs with h3
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have := three_mul_eq_of_fixed ha
    have := three_mul_eq_of_fixed hb
    exact Fin.ext (by omega)
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ha
    exact h3 ⟨(a : ℕ) + 1, (three_mul_eq_of_fixed ha).symm⟩

end Pairs

/-! ### Re-expressing the outputs in a basis of row tensors -/

section Expansion

variable {p : ℕ} [NeZero p] {ι : Type} [Fintype ι]

/-- Row tensors on the nonzero frequencies. -/
def TK (X Y : ι → ZMod p → ℂ) : ι → NZ p × NZ p → ℂ :=
  tens (fun j (k : NZ p) => X j k.1) (fun j (k : NZ p) => Y j k.1)

/-- The basis re-expression: `B` indexes linearly independent row tensors, `c o` writes the
target `δ_(o,o)` in them (zero off `B`), and reality gives `c (−o) = conj (c o)`. -/
structure Expansion (X Y : ι → ZMod p → ℂ) (B : Finset ι) (c : NZ p → ι → ℂ) : Prop where
  ind : LinearIndependent ℂ (fun j : B => TK X Y (j : ι))
  zero : ∀ o j, j ∉ B → c o j = 0
  exp : ∀ o, ∑ j ∈ B, c o j • TK X Y j = diagT o
  real : ∀ o j, c (negK o) j = conj (c o j)

variable {X Y W : ι → ZMod p → ℂ}

/-- `bil` as an identity of tensors: the network's own readout gives `(p²/2) δ_(o,o)`. -/
lemma sum_W_TK (h : Reduced p ι X Y W) (o : NZ p) :
    ∑ j, W j o.1 • TK X Y j = ((p : ℂ) ^ 2 / 2) • diagT o := by
  funext kl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TK, tens, diagT]
  rw [h.bil o.1 kl.1.1 kl.2.1 kl.1.2 kl.2.2]
  simp only [Subtype.ext_iff]
  split_ifs <;> simp

omit [NeZero p] [Fintype ι] in
/-- Coefficients on an independent family are unique. -/
lemma coeff_unique {B : Finset ι} (hB : LinearIndependent ℂ (fun j : B => TK X Y (j : ι)))
    {a a' : ι → ℂ} (h : ∑ j ∈ B, a j • TK X Y j = ∑ j ∈ B, a' j • TK X Y j) :
    ∀ j ∈ B, a j = a' j := by
  intro j hj
  have e : ∑ i : B, (a i - a' i) • TK X Y i = ∑ i ∈ B, (a i - a' i) • TK X Y i :=
    Finset.sum_coe_sort B (fun i => (a i - a' i) • TK X Y i)
  have hz : ∑ i : B, (a i - a' i) • TK X Y i = 0 := by
    rw [e]; simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have := Fintype.linearIndependent_iff.mp hB (fun i => a i - a' i) hz ⟨j, hj⟩
  exact sub_eq_zero.mp this

/-- Conjugating an expansion of `δ_(o,o)` gives an expansion of `δ_(−o,−o)` (real tables). -/
lemma conj_expansion (h : Reduced p ι X Y W) {B : Finset ι} {a : ι → ℂ} {o : NZ p}
    (hexp : ∑ j ∈ B, a j • TK X Y j = diagT o) :
    ∑ j ∈ B, conj (a j) • TK X Y j = diagT (negK o) := by
  funext kl
  have e := congrArg conj (congrFun hexp (negK kl.1, negK kl.2))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TK, tens, diagT, negK, map_sum,
    map_mul, ← h.conjX, ← h.conjY, neg_neg] at e ⊢
  simp only [Subtype.ext_iff, neg_eq_iff_eq_neg] at e ⊢
  rw [e]
  split_ifs <;> simp

/-- Some coefficients on `B` write `δ_(o,o)`. -/
lemma exists_coeff (h : Reduced p ι X Y W) {B : Finset ι}
    (hspan : Submodule.span ℂ (Set.range (TK X Y)) = Submodule.span ℂ (TK X Y '' (B : Set ι)))
    (o : NZ p) : ∃ a : ι → ℂ, (∀ j, j ∉ B → a j = 0) ∧ ∑ j ∈ B, a j • TK X Y j = diagT o := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmem : diagT o ∈ Submodule.span ℂ (Set.range (TK X Y)) := by
    have e : diagT o = ((2 : ℂ) / (p : ℂ) ^ 2) • ∑ j, W j o.1 • TK X Y j := by
      rw [sum_W_TK h, smul_smul]
      field_simp
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  rw [hspan, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨fun j => if hj : j ∈ B then a ⟨j, hj⟩ else 0, fun j hj => dite_eq_right hj, ?_⟩
  rw [← ha, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The basis re-expression exists, and the rank of the row tensors is `card B`. -/
lemma exists_expansion (h : Reduced p ι X Y W) :
    ∃ (B : Finset ι) (c : NZ p → ι → ℂ), Expansion X Y B c ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range (TK X Y))) = B.card := by
  classical
  obtain ⟨B, hB, hspan⟩ := exists_basis_subset (TK X Y)
  choose a ha0 hexp using exists_coeff h hspan
  refine ⟨B, a, ⟨hB, fun o j hj => ha0 o j hj, hexp, ?_⟩, ?_⟩
  · intro o j
    by_cases hj : j ∈ B
    · refine coeff_unique (a := a (negK o)) (a' := fun j => conj (a o j)) hB ?_ j hj
      rw [hexp (negK o), conj_expansion h (hexp o)]
    · rw [ha0 _ _ hj, ha0 _ _ hj, map_zero]
  · rw [hspan, Set.image_eq_range]
    exact (finrank_span_eq_card hB).trans (Fintype.card_coe B)

end Expansion

/-! ### Components of the sharing graph, on pairs -/

/-- The reflexive-transitive closure of a symmetric relation is symmetric. -/
lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hr _ _ hbc)).trans ih

section Components

variable {p m : ℕ} [hpm : Fact (p = 2 * m + 1)] {ι : Type}

/-- Pairs `b`, `b'` share a row of `B`: some row has nonzero coefficient in both outputs
`b + 1` and `b' + 1`. (By reality the outputs `−(b+1)`, `−(b'+1)` have the same supports.) -/
def PR (B : Finset ι) (c : NZ p → ι → ℂ) (b b' : Fin m) : Prop :=
  ∃ j ∈ B, c (kp b) j ≠ 0 ∧ c (kp b') j ≠ 0

/-- The connected component of pair `b` in the sharing graph. -/
noncomputable def comp (B : Finset ι) (c : NZ p → ι → ℂ) (b : Fin m) : Finset (Fin m) := by
  classical exact univ.filter (fun b' => Relation.ReflTransGen (PR B c) b b')

/-- The rows of `B` used by the outputs of a set `Q` of pairs. -/
noncomputable def rows (B : Finset ι) (c : NZ p → ι → ℂ) (Q : Finset (Fin m)) : Finset ι := by
  classical exact B.filter (fun j => ∃ b ∈ Q, c (kp b) j ≠ 0)

/-- The outputs (nonzero frequencies) of a set `Q` of pairs. -/
noncomputable def outs [NeZero p] (Q : Finset (Fin m)) : Finset (NZ p) :=
  univ.filter (fun k => pairOf k ∈ Q)

/-- The set of all components. -/
noncomputable def comps (B : Finset ι) (c : NZ p → ι → ℂ) : Finset (Finset (Fin m)) :=
  univ.image (comp B c)

variable {B : Finset ι} {c : NZ p → ι → ℂ}

lemma mem_comp {b b' : Fin m} : b' ∈ comp B c b ↔ Relation.ReflTransGen (PR B c) b b' := by
  unfold comp; simp

lemma mem_rows {Q : Finset (Fin m)} {j : ι} :
    j ∈ rows B c Q ↔ j ∈ B ∧ ∃ b ∈ Q, c (kp b) j ≠ 0 := by
  unfold rows; simp

lemma mem_outs [NeZero p] {Q : Finset (Fin m)} {k : NZ p} : k ∈ outs Q ↔ pairOf k ∈ Q := by
  unfold outs; simp

lemma PR_symm : ∀ b b' : Fin m, PR B c b b' → PR B c b' b :=
  fun _ _ ⟨j, hj, h1, h2⟩ => ⟨j, hj, h2, h1⟩

lemma self_mem_comp (b : Fin m) : b ∈ comp B c b := mem_comp.mpr .refl

/-- Components through a common pair coincide. -/
lemma comp_eq_of_mem {b b' : Fin m} (h : b' ∈ comp B c b) : comp B c b' = comp B c b := by
  ext x
  rw [mem_comp, mem_comp]
  have h' := mem_comp.mp h
  exact ⟨fun hx => h'.trans hx, fun hx => (rtg_symm PR_symm h').trans hx⟩

lemma comp_eq_iff {a b : Fin m} : comp B c a = comp B c b ↔ a ∈ comp B c b :=
  ⟨fun h => h ▸ self_mem_comp a, comp_eq_of_mem⟩

lemma mem_comp_of_PR {b b' b'' : Fin m} (h : b' ∈ comp B c b) (h' : PR B c b' b'') :
    b'' ∈ comp B c b :=
  mem_comp.mpr ((mem_comp.mp h).tail h')

lemma rows_subset (Q : Finset (Fin m)) : rows B c Q ⊆ B := fun _ hj => (mem_rows.mp hj).1

variable {X Y : ι → ZMod p → ℂ}

/-- By reality, output `o` uses row `j` iff the positive output of its pair does. -/
lemma c_ne_zero_iff (hE : Expansion X Y B c) (o : NZ p) (j : ι) :
    c o j ≠ 0 ↔ c (kp (pairOf (m := m) o)) j ≠ 0 := by
  have key : ∀ b : Fin m, (o = kp b ∨ o = kn b) → (c o j ≠ 0 ↔ c (kp b) j ≠ 0) := by
    rintro b (rfl | rfl)
    · exact Iff.rfl
    · rw [← negK_kp, hE.real, map_ne_zero]
  exact key _ (eq_kp_or_kn o)

/-- Every output uses some row of `B`. -/
lemma exists_row (hE : Expansion X Y B c) (o : NZ p) : ∃ j ∈ B, c o j ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have e := congrFun (hE.exp o) (o, o)
  rw [Finset.sum_apply, Finset.sum_eq_zero fun j hj => by rw [Pi.smul_apply, hcon j hj,
    zero_smul]] at e
  simp [diagT] at e

/-- An output of `Q` has zero coefficient on rows outside `rows Q`. -/
lemma coeff_eq_zero_of_not_mem_rows (hE : Expansion X Y B c) {Q : Finset (Fin m)} {o : NZ p}
    (ho : pairOf o ∈ Q) {j : ι} (hj : j ∉ rows B c Q) : c o j = 0 := by
  by_contra hc
  by_cases hjB : j ∈ B
  · exact hj (mem_rows.mpr ⟨hjB, pairOf o, ho, (c_ne_zero_iff hE o j).mp hc⟩)
  · exact hc (hE.zero o j hjB)

/-- An output of `Q` is written using the rows of `Q` alone. -/
lemma exp_rows (hE : Expansion X Y B c) {Q : Finset (Fin m)} {o : NZ p} (ho : pairOf o ∈ Q) :
    ∑ j ∈ rows B c Q, c o j • TK X Y j = diagT o := by
  rw [← hE.exp o]
  refine Finset.sum_subset (rows_subset Q) fun j _ hj => ?_
  rw [coeff_eq_zero_of_not_mem_rows hE ho hj, zero_smul]

/-- `Q` has `2 |Q|` outputs. -/
lemma card_outs [NeZero p] (Q : Finset (Fin m)) : (outs (p := p) Q).card = 2 * Q.card := by
  rw [card_eq_sum_card_fiberwise (f := pairOf (m := m)) (t := Q) (fun k hk => mem_outs.mp hk)]
  have h2 : ∀ b ∈ Q, ((outs (p := p) Q).filter (fun k => pairOf (m := m) k = b)).card = 2 := by
    intro b hb
    have : (outs (p := p) Q).filter (fun k => pairOf (m := m) k = b) = {kp b, kn b} := by
      ext k
      simp only [mem_filter, mem_outs, mem_insert, mem_singleton]
      rw [← pairOf_eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
    rw [this, card_pair (kp_ne_kn b)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A component is connected in the sense of `component_card`. -/
lemma sharesConnected [NeZero p] (hE : Expansion X Y B c) (b₀ : Fin m) :
    SharesConnected (rows B c (comp B c b₀)) c (outs (p := p) (comp B c b₀)) := by
  set Q := comp B c b₀ with hQ
  intro S hSsub hSne hScl
  have hpair : ∀ b ∈ Q, (kp b ∈ S ∨ kn b ∈ S) → kp b ∈ S ∧ kn b ∈ S := by
    intro b hb hor
    obtain ⟨j, hjB, hj⟩ := exists_row hE (kp b)
    have hjr : j ∈ rows B c Q := mem_rows.mpr ⟨hjB, b, hb, hj⟩
    have hj' : c (kn b) j ≠ 0 := by rw [← negK_kp, hE.real]; exact (map_ne_zero _).mpr hj
    have hkp : (kp b : NZ p) ∈ outs Q := mem_outs.mpr (by rw [pairOf_kp]; exact hb)
    have hkn : (kn b : NZ p) ∈ outs Q := mem_outs.mpr (by rw [pairOf_kn]; exact hb)
    rcases hor with h | h
    · exact ⟨h, hScl _ h _ hkn ⟨j, hjr, hj, hj'⟩⟩
    · exact ⟨hScl _ h _ hkp ⟨j, hjr, hj', hj⟩, h⟩
  obtain ⟨o₁, ho₁⟩ := hSne
  have hb₁ : pairOf o₁ ∈ Q := mem_outs.mp (hSsub ho₁)
  have hkp₁ : kp (pairOf (m := m) o₁) ∈ S := by
    refine (hpair _ hb₁ ?_).1
    rcases eq_kp_or_kn (m := m) o₁ with h | h
    · left; rw [← h]; exact ho₁
    · right; rw [← h]; exact ho₁
  have hreach : ∀ b : Fin m, Relation.ReflTransGen (PR B c) (pairOf o₁) b → kp b ∈ S := by
    intro b hrt
    induction hrt with
    | refl => exact hkp₁
    | @tail x y hab hxy ih =>
      have hxQ : x ∈ Q := mem_comp.mpr ((mem_comp.mp hb₁).trans hab)
      have hyQ : y ∈ Q := mem_comp_of_PR hxQ hxy
      obtain ⟨j, hjB, hx, hy⟩ := hxy
      have hjr : j ∈ rows B c Q := mem_rows.mpr ⟨hjB, x, hxQ, hx⟩
      exact hScl _ ih _ (mem_outs.mpr (by rw [pairOf_kp]; exact hyQ)) ⟨j, hjr, hx, hy⟩
  refine Finset.Subset.antisymm hSsub fun o ho => ?_
  have hbQ : pairOf o ∈ Q := mem_outs.mp ho
  have hrt : Relation.ReflTransGen (PR B c) (pairOf o₁) (pairOf o) :=
    (rtg_symm PR_symm (mem_comp.mp hb₁)).trans (mem_comp.mp hbQ)
  have h2 := hpair _ hbQ (Or.inl (hreach _ hrt))
  rcases eq_kp_or_kn (m := m) o with h | h
  · rw [h]; exact h2.1
  · rw [h]; exact h2.2

/-- **Component bound** (from `component_card`): a component of `h` pairs uses at least
`4h − 1` rows, and with fewer than `4h` its rows vanish at every nonzero frequency outside it. -/
lemma component_bound [NeZero p] (hE : Expansion X Y B c) (b₀ : Fin m) :
    4 * (comp B c b₀).card ≤ (rows B c (comp B c b₀)).card + 1 ∧
      ((rows B c (comp B c b₀)).card < 4 * (comp B c b₀).card →
        ∀ j ∈ rows B c (comp B c b₀), ∀ k : NZ p, pairOf k ∉ comp B c b₀ →
          X j k.1 = 0 ∧ Y j k.1 = 0) := by
  classical
  have hind : LinearIndependent ℂ (fun j : rows B c (comp B c b₀) => TK X Y (j : ι)) :=
    hE.ind.comp (fun j : rows B c (comp B c b₀) => (⟨j.1, rows_subset _ j.2⟩ : B))
      (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  have hc := component_card (fun j (k : NZ p) => X j k.1) (fun j (k : NZ p) => Y j k.1)
    (rows B c (comp B c b₀)) (outs (comp B c b₀)) c hind
    (fun o ho => exp_rows hE (mem_outs.mp ho))
    (fun j hj => by
      obtain ⟨-, b, hb, hcb⟩ := mem_rows.mp hj
      exact ⟨kp b, mem_outs.mpr (by rw [pairOf_kp]; exact hb), hcb⟩)
    (sharesConnected hE b₀)
    ⟨kp b₀, mem_outs.mpr (by rw [pairOf_kp]; exact self_mem_comp b₀)⟩
  rw [card_outs] at hc
  exact ⟨by omega, fun hlt j hj k hk => hc.2 (by omega) j hj k (fun h => hk (mem_outs.mp h))⟩

end Components

/-! ### Counting rows over the components -/

section Counting

variable {p m : ℕ} [hpm : Fact (p = 2 * m + 1)] {ι : Type}
  {B : Finset ι} {c : NZ p → ι → ℂ} {X Y : ι → ZMod p → ℂ}

lemma mem_comps {Q : Finset (Fin m)} : Q ∈ comps (p := p) B c ↔ ∃ b, comp B c b = Q := by
  unfold comps; simp

/-- Rows of different components are disjoint. -/
lemma rows_disjoint {b b' : Fin m} (h : comp B c b ≠ comp B c b') :
    Disjoint (rows B c (comp B c b)) (rows B c (comp B c b')) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨hjB, x, hx, hcx⟩ := mem_rows.mp hj
  obtain ⟨-, y, hy, hcy⟩ := mem_rows.mp hj'
  apply h
  rw [← comp_eq_of_mem hx, ← comp_eq_of_mem hy]
  exact (comp_eq_of_mem (mem_comp_of_PR (self_mem_comp x) ⟨j, hjB, hcx, hcy⟩)).symm

/-- The components together use at most `card B` rows. -/
lemma sum_rows_le [DecidableEq ι] : ∑ Q ∈ comps (m := m) B c, (rows B c Q).card ≤ B.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun Q _ => rows_subset Q)
  · intro Q hQ Q' hQ' hne
    obtain ⟨b, rfl⟩ := mem_comps.mp hQ
    obtain ⟨b', rfl⟩ := mem_comps.mp hQ'
    exact rows_disjoint hne

/-- The components partition the `m` pairs. -/
lemma sum_card_comps : ∑ Q ∈ comps (p := p) (m := m) B c, Q.card = m := by
  have h := card_eq_sum_card_image (comp (p := p) (m := m) B c) (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨b, rfl⟩ := mem_comps.mp hQ
  congr 1
  ext a
  simp [comp_eq_iff]

/-- A *saving singleton*: pair `v` is a component by itself and uses fewer than `4` rows. -/
def Saving (B : Finset ι) (c : NZ p → ι → ℂ) (v : Fin m) : Prop :=
  comp B c v = {v} ∧ (rows B c {v}).card < 4

/-- **Counting.** With `s` saving singleton components and `b` saving components of at least
two pairs: `4m ≤ card B + s + b` and `s + 2b ≤ m`; and `s` is at most the number of saving
singletons. -/
lemma counting [NeZero p] [DecidableEq ι] [DecidablePred (Saving (m := m) B c)]
    (hE : Expansion X Y B c) : ∃ s b : ℕ,
      4 * m ≤ B.card + s + b ∧ s + 2 * b ≤ m ∧ s ≤ (univ.filter (Saving (m := m) B c)).card := by
  classical
  refine ⟨((comps (p := p) (m := m) B c).filter fun Q =>
      (rows B c Q).card < 4 * Q.card ∧ Q.card = 1).card,
    ((comps (p := p) (m := m) B c).filter fun Q =>
      (rows B c Q).card < 4 * Q.card ∧ 2 ≤ Q.card).card, ?_, ?_, ?_⟩
  · have hle : ∀ Q ∈ comps (p := p) (m := m) B c, 4 * Q.card ≤ (rows B c Q).card +
        (if (rows B c Q).card < 4 * Q.card ∧ Q.card = 1 then 1 else 0) +
        (if (rows B c Q).card < 4 * Q.card ∧ 2 ≤ Q.card then 1 else 0) := by
      intro Q hQ
      obtain ⟨b, rfl⟩ := mem_comps.mp hQ
      have h1 := (component_bound hE b).1
      have h0 : 0 < (comp B c b).card := card_pos.mpr ⟨b, self_mem_comp b⟩
      split_ifs <;> omega
    have := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter, ← Finset.mul_sum, sum_card_comps] at this
    have h2 := sum_rows_le (B := B) (c := c) (m := m)
    omega
  · have hle : ∀ Q ∈ comps (p := p) (m := m) B c,
        (if (rows B c Q).card < 4 * Q.card ∧ Q.card = 1 then 1 else 0) +
        2 * (if (rows B c Q).card < 4 * Q.card ∧ 2 ≤ Q.card then 1 else 0) ≤ Q.card := by
      intro Q _
      split_ifs <;> omega
    have := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter,
      sum_card_comps] at this
    exact this
  · calc _ ≤ ((univ.filter (Saving (m := m) B c)).image
          fun v => ({v} : Finset (Fin m))).card := by
          apply card_le_card
          intro Q hQ
          rw [mem_filter] at hQ
          obtain ⟨hQC, hlt, h1⟩ := hQ
          obtain ⟨b, rfl⟩ := mem_comps.mp hQC
          obtain ⟨a, ha⟩ := card_eq_one.mp h1
          have hab : comp B c a = comp B c b :=
            comp_eq_of_mem (by rw [ha]; exact mem_singleton_self a)
          rw [mem_image]
          refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ha.symm⟩
          · rw [hab, ha]
          · rw [← ha]; omega
      _ ≤ _ := card_image_le

end Counting

/-! ### The single-input error matrix -/

section ErrorMatrix

variable {p : ℕ} [NeZero p] {ι : Type}

/-- For a row vanishing at nonzero frequencies outside `±a`, and `k ∉ {0, ±a}`, the left
single-input term at `k` comes from the two offsets `a` and `−a`. -/
lemma Lrow_eq (X Y : ι → ZMod p → ℂ) (j : ι) {a : ZMod p} (ha : a ≠ 0) (ha2 : a ≠ -a)
    (hX : ∀ t, t ≠ 0 → t ≠ a → t ≠ -a → X j t = 0) {k : ZMod p} (hk0 : k ≠ 0) (hka : k ≠ a)
    (hkna : k ≠ -a) :
    Lrow X Y j k = X j a * X j (k - a) + X j (-a) * X j (k + a) := by
  have hXk : X j k = 0 := hX k hk0 hka hkna
  unfold Lrow
  rw [hXk, mul_zero, add_zero, ← Finset.sum_subset (Finset.subset_univ {0, a, -a})]
  · have h0a : (0 : ZMod p) ∉ ({a, -a} : Finset (ZMod p)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm ha, fun h => ha (neg_eq_zero.mp h.symm)⟩
    have haa : a ∉ ({-a} : Finset (ZMod p)) := by simpa using ha2
    rw [Finset.sum_insert h0a, Finset.sum_insert haa, Finset.sum_singleton]
    simp [hXk, sub_neg_eq_add]
  · intro t _ ht
    simp only [mem_insert, mem_singleton, not_or] at ht
    rw [hX t ht.1 ht.2.1 ht.2.2, zero_mul]

/-- For such a row and `3a ≠ 0`, the single-input term at `2a` is `(X a)²`. -/
lemma Lrow_double (X Y : ι → ZMod p → ℂ) (j : ι) {a : ZMod p}
    (hodd : ∀ z : ZMod p, 2 * z = 0 → z = 0) (ha : a ≠ 0) (h3 : 3 * a ≠ 0)
    (hX : ∀ t, t ≠ 0 → t ≠ a → t ≠ -a → X j t = 0) : Lrow X Y j (2 * a) = X j a ^ 2 := by
  have ha2 : a ≠ -a := fun h => ha (hodd a (by linear_combination h))
  rw [Lrow_eq X Y j ha ha2 hX (fun h => ha (hodd a h)) (fun h => ha (by linear_combination h))
    (fun h => h3 (by linear_combination h))]
  have h3a : X j (2 * a + a) = 0 := hX _ (fun h => h3 (by linear_combination h))
    (fun h => ha (hodd a (by linear_combination h)))
    (fun h => ha (hodd a (hodd (2 * a) (by linear_combination h))))
  rw [h3a, show 2 * a - a = a by ring]
  ring

/-- For such a row, the single-input term vanishes at every `k ∉ {0, ±a, ±2a}`. -/
lemma Lrow_off (X Y : ι → ZMod p → ℂ) (j : ι) {a : ZMod p} (ha : a ≠ 0) (ha2 : a ≠ -a)
    (hX : ∀ t, t ≠ 0 → t ≠ a → t ≠ -a → X j t = 0) {k : ZMod p} (hk0 : k ≠ 0) (hka : k ≠ a)
    (hkna : k ≠ -a) (hk2 : k ≠ 2 * a) (hkn2 : k ≠ -(2 * a)) : Lrow X Y j k = 0 := by
  rw [Lrow_eq X Y j ha ha2 hX hk0 hka hkna,
    hX (k - a) (fun h => hka (by linear_combination h)) (fun h => hk2 (by linear_combination h))
      (fun h => hk0 (by linear_combination h)),
    hX (k + a) (fun h => hkna (by linear_combination h)) (fun h => hk0 (by linear_combination h))
      (fun h => hkn2 (by linear_combination h))]
  ring

/-- The single-input error of the basis readout, `E o k = ∑ j, c o j · Lrow j k`. -/
noncomputable def Emat [Fintype ι] (X Y : ι → ZMod p → ℂ) (c : NZ p → ι → ℂ) :
    Matrix (NZ p) (NZ p) ℂ :=
  Matrix.of fun o k => ∑ j, c o j * Lrow X Y j k.1

end ErrorMatrix

section Leakage

variable {p m : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)] {ι : Type} [Fintype ι]
  {B : Finset ι} {c : NZ p → ι → ℂ} {X Y W : ι → ZMod p → ℂ}

/-- Row `o` of `E` only involves the rows of a set of pairs containing `o`'s pair. -/
lemma Emat_eq_rows (hE : Expansion X Y B c) {Q : Finset (Fin m)} {o : NZ p} (ho : pairOf o ∈ Q)
    (k : NZ p) : Emat X Y c o k = ∑ j ∈ rows B c Q, c o j * Lrow X Y j k.1 := by
  simp only [Emat, Matrix.of_apply]
  symm
  refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
  rw [coeff_eq_zero_of_not_mem_rows hE ho hj, zero_mul]

omit [Fintype ι] in
/-- The rows of a saving singleton `v` vanish at nonzero frequencies other than `±(v+1)`. -/
lemma saving_support (hE : Expansion X Y B c) {v : Fin m} (hv : Saving B c v) :
    ∀ j ∈ rows B c {v}, ∀ t : ZMod p, t ≠ 0 → t ≠ fr v → t ≠ -fr v → X j t = 0 ∧ Y j t = 0 := by
  intro j hj t ht0 ht1 ht2
  have hb := component_bound hE v
  rw [hv.1, card_singleton] at hb
  refine hb.2 (by have := hv.2; omega) j hj ⟨t, ht0⟩ ?_
  rw [mem_singleton]
  intro hpv
  rcases (pairOf_eq_iff _ _).mp hpv with h | h
  · exact ht1 (congrArg Subtype.val h)
  · exact ht2 (congrArg Subtype.val h)

omit [Fintype ι] in
/-- A saving singleton uses exactly three rows. -/
lemma card_rows_saving (hE : Expansion X Y B c) {v : Fin m} (hv : Saving B c v) :
    (rows B c {v}).card = 3 := by
  have hb := (component_bound hE v).1
  rw [hv.1, card_singleton] at hb
  have := hv.2
  omega

/-- Row `±(v+1)` of `E`, for a saving singleton `v`, vanishes outside columns `±(v+1)`,
`±2(v+1)`. -/
lemma Emat_off (hE : Expansion X Y B c) {v : Fin m} (hv : Saving B c v) {o : NZ p}
    (ho : pairOf o = v) (k : NZ p) (hka : k.1 ≠ fr v) (hkna : k.1 ≠ -fr v)
    (hk2 : k.1 ≠ 2 * fr v) (hkn2 : k.1 ≠ -(2 * fr v)) : Emat X Y c o k = 0 := by
  rw [Emat_eq_rows hE (Q := {v}) (by rw [ho]; exact mem_singleton_self v)]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Lrow_off X Y j (fr_ne_zero hpm.out v) (fr_ne_neg hpm.out v v)
    (fun t h0 h1 h2 => (saving_support hE hv j hj t h0 h1 h2).1) k.2 hka hkna hk2 hkn2, mul_zero]

omit [NeZero p] in
lemma diagT_apply (o k l : NZ p) : diagT o (k, l) = if k = o ∧ l = o then 1 else 0 := rfl

/-- **Leak.** For a saving singleton `v` not fixed by doubling, `E` is nonzero in row `v+1`
or row `−(v+1)`, at column `2(v+1)`. -/
lemma Emat_diag (h : Reduced p ι X Y W) (hE : Expansion X Y B c) {v : Fin m}
    (hv : Saving B c v) (hfix : sigma (p := p) v ≠ v) :
    Emat X Y c (kp v) (dbl v) ≠ 0 ∨ Emat X Y c (kn v) (dbl v) ≠ 0 := by
  have hI := card_rows_saving hE hv
  have h3 : (3 : ZMod p) * fr v ≠ 0 := fun h3 =>
    hfix ((sigma_eq_iff v v).mpr (Or.inr (by linear_combination h3)))
  have hL : ∀ j ∈ rows B c {v}, Lrow X Y j (2 * fr v) = X j (fr v) ^ 2 := fun j hj =>
    Lrow_double X Y j (fun z hz => eq_zero_of_two_mul hpm.out hz) (fr_ne_zero hpm.out v) h3
      (fun t h0 h1 h2 => (saving_support hE hv j hj t h0 h1 h2).1)
  have hpv : pairOf (kp v : NZ p) ∈ ({v} : Finset (Fin m)) := by
    rw [pairOf_kp]; exact mem_singleton_self v
  have hnv : pairOf (kn v : NZ p) ∈ ({v} : Finset (Fin m)) := by
    rw [pairOf_kn]; exact mem_singleton_self v
  have hexp := exp_rows hE hpv
  have entry : ∀ k l : NZ p,
      ∑ j ∈ rows B c {v}, c (kp v) j * (X j k.1 * Y j l.1) = diagT (kp v) (k, l) := by
    intro k l
    rw [← hexp, Finset.sum_apply]
    rfl
  have hne : (kn v : NZ p) ≠ kp v := (kp_ne_kn v).symm
  have hleak := leak hI (fun j => X j (fr v)) (fun j => Y j (fr v)) (fun j => c (kp v) j)
    (by have e := entry (kp v) (kp v); rw [diagT_apply, ite_eq_left ⟨rfl, rfl⟩] at e; exact e)
    (by
      have e := entry (kp v) (kn v)
      rw [diagT_apply, ite_eq_right (fun h => hne h.2)] at e
      simp only [← h.conjY]
      exact e)
    (by
      have e := entry (kn v) (kp v)
      rw [diagT_apply, ite_eq_right (fun h => hne h.1)] at e
      simp only [← h.conjX]
      exact e)
    (by
      have e := entry (kn v) (kn v)
      rw [diagT_apply, ite_eq_right (fun h => hne h.1)] at e
      simp only [← h.conjX, ← h.conjY]
      exact e)
  rcases hleak with hl | hl
  · left
    rw [Emat_eq_rows hE hpv]
    rwa [Finset.sum_congr rfl fun j hj => by
      rw [show (dbl v : NZ p).1 = 2 * fr v from rfl, hL j hj]]
  · right
    rw [Emat_eq_rows hE hnv]
    rwa [Finset.sum_congr rfl fun j hj => by
      rw [show (dbl v : NZ p).1 = 2 * fr v from rfl, hL j hj, ← negK_kp, hE.real]]

end Leakage

/-! ### Assembly -/

section Assembly

variable {p m : ℕ} [NeZero p] [hpm : Fact (p = 2 * m + 1)] {ι : Type} [Fintype ι]
  {B : Finset ι} {c : NZ p → ι → ℂ} {X Y W : ι → ZMod p → ℂ}

/-- **Triangular selection.** Saving singletons listed so that each comes after its doubling
preimage give a triangular minor of `E`: `|S'| ≤ rank E`. Row `±(v+1)` and column `2(v+1)` for
each listed `v`; row `±(e t+1)` vanishes at column `2(e t'+1)` for `t < t'`, because
`2(e t'+1) ∉ {±(e t+1), ±2(e t+1)}`. -/
lemma card_le_rank (h : Reduced p ι X Y W) (hE : Expansion X Y B c) {S' : Finset (Fin m)}
    (hsav : ∀ v ∈ S', Saving B c v) (hfix : ∀ v ∈ S', sigma (p := p) v ≠ v)
    (e : Fin S'.card → Fin m) (he_inj : Function.Injective e) (he_mem : ∀ t, e t ∈ S')
    (he_ord : ∀ t t', sigma (p := p) (e t') = e t → t' < t) :
    S'.card ≤ (Emat X Y c).rank := by
  classical
  let r : Fin S'.card → NZ p := fun t =>
    if Emat X Y c (kp (e t)) (dbl (e t)) ≠ 0 then kp (e t) else kn (e t)
  have hr : ∀ t, pairOf (r t) = e t := by
    intro t
    simp only [r]
    split_ifs
    · exact pairOf_kp _
    · exact pairOf_kn _
  refine rank_ge_of_triangular (Emat X Y c) r (fun t => dbl (e t)) ?_ ?_
  · intro t
    simp only [r]
    split_ifs with hne
    · exact hne
    · exact (Emat_diag h hE (hsav _ (he_mem t)) (hfix _ (he_mem t))).resolve_left hne
  · intro t t' htt'
    have hnot : ¬ t' < t := not_lt.mpr htt'.le
    have hval : (dbl (e t') : NZ p).1 = 2 * fr (e t') := rfl
    apply Emat_off hE (hsav _ (he_mem t)) (hr t) <;> rw [hval] <;> intro heq
    · exact hnot (he_ord t t' ((sigma_eq_iff _ _).mpr (Or.inl heq)))
    · exact hnot (he_ord t t' ((sigma_eq_iff _ _).mpr (Or.inr heq)))
    · have hfr : (fr (e t') : ZMod p) = fr (e t) :=
        sub_eq_zero.mp (eq_zero_of_two_mul hpm.out (by linear_combination heq))
      exact absurd (he_inj (fr_inj hpm.out hfr)) (ne_of_gt htt')
    · exact fr_ne_neg hpm.out (e t') (e t) (eq_neg_of_add_eq_zero_left
        (eq_zero_of_two_mul hpm.out (by linear_combination heq)))

/-- **Error bound** (from `error_rank`): `rank E + card B ≤ card ι`, since the basis readout
gives the same outputs as the network's own readout, which kills the single-input terms. -/
lemma error_bound (h : Reduced p ι X Y W) (hE : Expansion X Y B c)
    (hr : Module.finrank ℂ (Submodule.span ℂ (Set.range (TK X Y))) = B.card) :
    (Emat X Y c).rank + B.card ≤ Fintype.card ι := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have := error_rank (TK X Y) (fun j (k : NZ p) => Lrow X Y j k.1)
    (fun o j => (2 / (p : ℂ) ^ 2) * W j o.1) c ?_ ?_
  · rw [hr] at this
    exact this
  · intro o
    have e1 : ∑ j, c o j • TK X Y j = diagT o := by
      rw [← hE.exp o]
      symm
      exact Finset.sum_subset (subset_univ B) (fun j _ hj => by rw [hE.zero o j hj, zero_smul])
    have e2 : ∑ j, (2 / (p : ℂ) ^ 2 * W j o.1) • TK X Y j = diagT o := by
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, sum_W_TK h, smul_smul]
      have : (2 : ℂ) / (p : ℂ) ^ 2 * ((p : ℂ) ^ 2 / 2) = 1 := by field_simp
      rw [this, one_smul]
    rw [e1, e2]
  · intro o k
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h.margL o.1 k.1 k.2, mul_zero]

end Assembly

/-- **Theorem (core).** From the reduced Fourier data of `n = card ι` neurons for `p = 2m+1`,
`4m ≤ n + ⌊(m+f)/2⌋` with `f = 1` if `3 ∣ p` and `0` otherwise.

Proof: `r = card B ≥ 4m − s − b` and `s + 2b ≤ m` (`counting`); the saving singletons `S`
satisfy `s ≤ |S| ≤ 2|S'| + f` (`acyclic_part`, `card_fixed_le`); `|S'| ≤ rank E`
(`card_le_rank`); and `rank E + r ≤ n` (`error_bound`). -/
theorem core {p m : ℕ} [NeZero p] (hpm : p = 2 * m + 1) (hm : 1 ≤ m) {ι : Type} [Fintype ι]
    {X Y W : ι → ZMod p → ℂ} (h : Reduced p ι X Y W) :
    4 * m ≤ Fintype.card ι + (m + if 3 ∣ p then 1 else 0) / 2 := by
  classical
  have : Fact (p = 2 * m + 1) := ⟨hpm⟩
  obtain ⟨B, c, hE, hr⟩ := exists_expansion h
  obtain ⟨s, b, h1, h2, h3⟩ := counting (m := m) hE
  obtain ⟨S', hS'S, hfix, hcard, e, he_inj, he_mem, he_ord⟩ :=
    acyclic_part (sigma (p := p) (m := m)) (univ.filter (Saving (m := m) B c))
  have hsav : ∀ v ∈ S', Saving B c v := fun v hv => (mem_filter.mp (hS'S hv)).2
  have hrank := card_le_rank h hE hsav hfix e he_inj he_mem he_ord
  have herr := error_bound h hE hr
  have hf := card_fixed_le (p := p) (m := m)
  split_ifs at hf ⊢ <;> omega

end O62Width
