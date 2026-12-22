import Mathlib

/-!
# Breaking the cycles of a permutation inside a set (E021, Section 3)

For a permutation `σ` and a finite set `S`, remove one element from every `σ`-cycle contained
in `S`. What remains, `S'`, has no fixed point and can be listed as `e 0, e 1, …` so that
`σ (e t') = e t` implies `t' < t`: each element comes after its `σ`-preimage. Every cycle of
length at least two keeps an element in `S'`, so `|S| ≤ 2·|S'| + (number of fixed points of σ)`.
Blueprint: `BLUEPRINT-A.md`, Section 2e.

Construction: in each `σ`-cycle contained in `S`, remove its least element in the order of
`Fintype.equivFin` (`Acyclic.acyclicSet`). Each remaining element is listed by its `depth`, the
number of steps one can go back along `σ` while staying in `S'`, with ties broken by
`Fintype.equivFin`.
-/

namespace O62Width

open Equiv

namespace Acyclic

/-- A finite set can be listed by `Fin s.card` injectively, in increasing order of a key `κ`
that is injective on it. -/
lemma exists_enum_of_key {P : Type*} (s : Finset P) (κ : P → ℕ) (hκ : Set.InjOn κ s) :
    ∃ e : Fin s.card → P, Function.Injective e ∧ (∀ t, e t ∈ s) ∧
      ∀ t t', κ (e t') < κ (e t) → t' < t := by
  have hc : (s.image κ).card = s.card := Finset.card_image_of_injOn hκ
  let f := (s.image κ).orderEmbOfFin hc
  have hmem : ∀ t, ∃ v ∈ s, κ v = f t := fun t =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hc t)
  choose e he hke using hmem
  refine ⟨e, fun t t' h => f.injective ?_, he, fun t t' h => ?_⟩
  · rw [← hke, ← hke, h]
  · rw [hke, hke] at h
    exact f.lt_iff_lt.mp h

variable {P : Type*} [Fintype P]

/-- `v` is the least element of its `σ`-cycle, in the order of `Fintype.equivFin`. -/
def IsCycleMin (σ : Perm P) (v : P) : Prop :=
  ∀ w, σ.SameCycle v w → Fintype.equivFin P v ≤ Fintype.equivFin P w

/-- The whole `σ`-cycle of `v` lies in `S`. -/
def CycleIn (σ : Perm P) (S : Finset P) (v : P) : Prop :=
  ∀ w, σ.SameCycle v w → w ∈ S

/-- `S` with the least element of every `σ`-cycle contained in `S` removed. -/
noncomputable def acyclicSet (σ : Perm P) (S : Finset P) : Finset P := by
  classical exact S.filter fun v => ¬ (IsCycleMin σ v ∧ CycleIn σ S v)

lemma mem_acyclicSet {σ : Perm P} {S : Finset P} {v : P} :
    v ∈ acyclicSet σ S ↔ v ∈ S ∧ ¬ (IsCycleMin σ v ∧ CycleIn σ S v) := by
  classical
  unfold acyclicSet
  rw [Finset.mem_filter]

lemma acyclicSet_subset (σ : Perm P) (S : Finset P) : acyclicSet σ S ⊆ S :=
  fun _ hv => (mem_acyclicSet.mp hv).1

/-- Every `σ`-cycle has a least element. -/
lemma exists_cycleMin (σ : Perm P) (v : P) : ∃ m, σ.SameCycle v m ∧ IsCycleMin σ m := by
  classical
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter (σ.SameCycle v)).exists_min_image
    (fun w => Fintype.equivFin P w)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩⟩
  rw [Finset.mem_filter] at hm
  exact ⟨m, hm.2, fun w hw => hmin w (by simpa using hm.2.trans hw)⟩

/-- A fixed point of `σ` is removed. -/
lemma not_mem_acyclicSet_of_fixed {σ : Perm P} {S : Finset P} {v : P} (hv : σ v = v) :
    v ∉ acyclicSet σ S := by
  intro h
  rw [mem_acyclicSet] at h
  apply h.2
  refine ⟨fun w hw => (hw.eq_of_left hv) ▸ le_rfl, fun w hw => (hw.eq_of_left hv) ▸ h.1⟩

/-- Going backwards along `σ` from an element of `acyclicSet σ S`, one leaves the set. -/
lemma exists_exit {σ : Perm P} {S : Finset P} {v : P} (hv : v ∈ acyclicSet σ S) :
    ∃ n : ℕ, (σ⁻¹ ^ (n + 1)) v ∉ acyclicSet σ S := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ w, σ.SameCycle v w → w ∈ acyclicSet σ S := by
    intro w hw
    obtain ⟨i, hi⟩ := (Perm.sameCycle_inv.mpr hw).exists_nat_pow_eq
    rcases i with _ | n
    · simpa [← hi] using hv
    · exact hi ▸ hcon n
  obtain ⟨m, hvm, hm⟩ := exists_cycleMin σ v
  have hmS := mem_acyclicSet.mp (hall m hvm)
  exact hmS.2 ⟨hm, fun w hw => acyclicSet_subset σ S (hall w (hvm.trans hw))⟩

/-- Removing one element per cycle: `|S| ≤ 2 |S'| + #(fixed points)`. -/
lemma card_le_acyclicSet [DecidableEq P] (σ : Perm P) (S : Finset P) :
    S.card ≤ 2 * (acyclicSet σ S).card + (Finset.univ.filter fun v => σ v = v).card := by
  classical
  set R := S.filter fun v => IsCycleMin σ v ∧ CycleIn σ S v with hR
  have hS : R.card + (acyclicSet σ S).card = S.card := by
    rw [hR, ← Finset.card_filter_add_card_filter_not (s := S)
      (fun v => IsCycleMin σ v ∧ CycleIn σ S v)]
    -- both sides filter `S` by the same predicate; `acyclicSet` unfolds to it
    congr 2
  have hR0 : (R.filter fun v => σ v = v).card ≤ (Finset.univ.filter fun v => σ v = v).card :=
    Finset.card_le_card fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨by simp, hv.2⟩
  have hR1 : (R.filter fun v => ¬ σ v = v).card ≤ (acyclicSet σ S).card := by
    refine Finset.card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro v hv
    rw [Finset.mem_coe, Finset.mem_filter, hR, Finset.mem_filter] at hv
    obtain ⟨⟨_, hmin, hin⟩, hfix⟩ := hv
    have hsv : σ.SameCycle v (σ v) := Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    rw [Finset.mem_coe, mem_acyclicSet]
    refine ⟨hin _ hsv, fun h => hfix ?_⟩
    exact (Fintype.equivFin P).injective (le_antisymm (h.1 v hsv.symm) (hmin _ hsv))
  have := Finset.card_filter_add_card_filter_not (s := R) (fun v => σ v = v)
  omega

/-- Number of steps one can go back along `σ` from `v` while staying in `acyclicSet σ S`. -/
noncomputable def depth (σ : Perm P) (S : Finset P) (v : P) : ℕ := by
  classical exact
    if hv : ∃ n : ℕ, (σ⁻¹ ^ (n + 1)) v ∉ acyclicSet σ S then Nat.find hv else 0

/-- Along a `σ`-edge inside `acyclicSet σ S`, the depth goes up. -/
lemma depth_lt {σ : Perm P} {S : Finset P} {u : P} (hu : u ∈ acyclicSet σ S)
    (hσu : σ u ∈ acyclicSet σ S) : depth σ S u < depth σ S (σ u) := by
  classical
  have h1 := exists_exit hu
  have h2 := exists_exit hσu
  unfold depth
  rw [dite_eq_left h1, dite_eq_left h2, Nat.lt_iff_add_one_le, Nat.le_find_iff]
  intro n hn
  rcases n with _ | k
  · simpa using hu
  · have hk : k < Nat.find h1 := by omega
    have := Nat.find_min h1 hk
    simp only [not_not] at this ⊢
    simpa [pow_succ, Perm.mul_apply] using this

end Acyclic

open Acyclic in
theorem acyclic_part {P : Type*} [Fintype P] [DecidableEq P] (σ : Equiv.Perm P)
    (S : Finset P) :
    ∃ S' ⊆ S, (∀ v ∈ S', σ v ≠ v) ∧
      S.card ≤ 2 * S'.card + (Finset.univ.filter fun v => σ v = v).card ∧
      ∃ e : Fin S'.card → P, Function.Injective e ∧ (∀ t, e t ∈ S') ∧
        ∀ t t', σ (e t') = e t → t' < t := by
  refine ⟨acyclicSet σ S, acyclicSet_subset σ S,
    fun v hv hfix => not_mem_acyclicSet_of_fixed hfix hv, card_le_acyclicSet σ S, ?_⟩
  set N := Fintype.card P
  have hlt : ∀ v, (Fintype.equivFin P v : ℕ) < N := fun v => (Fintype.equivFin P v).isLt
  let κ : P → ℕ := fun v => depth σ S v * N + Fintype.equivFin P v
  have hκ : Set.InjOn κ (acyclicSet σ S) := by
    intro a _ b _ hab
    have h : κ a % N = κ b % N := by rw [hab]
    simp only [κ] at h
    rw [Nat.mul_add_mod_of_lt (hlt a), Nat.mul_add_mod_of_lt (hlt b)] at h
    exact (Fintype.equivFin P).injective (Fin.ext h)
  obtain ⟨e, he_inj, he_mem, he_lt⟩ := exists_enum_of_key (acyclicSet σ S) κ hκ
  refine ⟨e, he_inj, he_mem, fun t t' h => he_lt t t' ?_⟩
  have hd := depth_lt (he_mem t') (h ▸ he_mem t)
  rw [h] at hd
  calc κ (e t') < depth σ S (e t') * N + N := by have := hlt (e t'); simp only [κ]; omega
    _ = (depth σ S (e t') + 1) * N := by ring
    _ ≤ depth σ S (e t) * N := Nat.mul_le_mul_right _ hd
    _ ≤ κ (e t) := Nat.le_add_right _ _

end O62Width
