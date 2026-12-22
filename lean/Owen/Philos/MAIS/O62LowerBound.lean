import Mathlib

/-!
# Exact fits and Fourier identities for O62

From Mitchell Owen and Claude Opus, MAIS #2, `Philos.MAIS.O62LowerBound`.
https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6281260096
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/

This excerpt keeps the definitions and lemmas needed by the O62Width proofs.
It uses the namespace from mais-lean at a06426c to preserve the theorem statements.
The later lower-bound argument, including fit_P_real, is independent of these uses.
The names of the conditional rewrite lemmas are updated for Lean 4.37.1.
-/

open Finset ComplexConjugate

namespace MAIS.O62.LowerBound

/-- An exact fit of addition mod `p` by a width-`H` quadratic network. -/
def IsExactFitP (p H : ℕ) (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) : Prop :=
  ∀ a b c : ZMod p, ∑ j, V c j * (x j a + y j b) ^ 2 = if a + b = c then 1 else 0


section Fourier
variable {p : ℕ} [NeZero p]

/-- The standard additive character `k ↦ exp(2πik/p)` of `ZMod p`, as a plain function. -/
noncomputable def ch (k : ZMod p) : ℂ := ZMod.stdAddChar k

lemma ch_add (a b : ZMod p) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _

lemma ch_zero : ch (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _

lemma ch_neg (a : ZMod p) : ch (-a) = conj (ch a) := AddChar.map_neg_eq_conj _ _

lemma ch_injective : Function.Injective (ch : ZMod p → ℂ) := ZMod.injective_stdAddChar

/-- Orthogonality. -/
lemma sum_ch_mul (k : ZMod p) : ∑ a : ZMod p, ch (k * a) = if k = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) k
    (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at this
  simpa [ch, mul_comm] using this

lemma sum_ch_neg_mul (k : ZMod p) :
    ∑ a : ZMod p, ch (-(k * a)) = if k = 0 then (p : ℂ) else 0 := by
  simp_rw [← neg_mul]; rw [sum_ch_mul]; simp

/-- Fourier transform of a real function, `F f k = ∑ₐ f(a) e(-ka)`. -/
noncomputable def F (f : ZMod p → ℝ) (k : ZMod p) : ℂ := ∑ a, (f a : ℂ) * ch (-(k * a))

lemma F_neg (f : ZMod p → ℝ) (k : ZMod p) : F f (-k) = conj (F f k) := by
  simp only [F, map_sum, map_mul, Complex.conj_ofReal, ← ch_neg, neg_mul, neg_neg]

/-- Fourier coefficient `(k, l)` of one unit `(f a + g b)²`. -/
lemma unit_coeff (f g : ZMod p → ℝ) (k l : ZMod p) :
    ∑ a, ∑ b, (((f a + g b) ^ 2 : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(l * b))) =
      (∑ a, (f a : ℂ) ^ 2 * ch (-(k * a))) * (∑ b, ch (-(l * b))) + 2 * (F f k * F g l) +
      (∑ a, ch (-(k * a))) * (∑ b, (g b : ℂ) ^ 2 * ch (-(l * b))) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, F, F, Finset.sum_mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

end Fourier


section Freq
variable {p : ℕ}

lemma natCast_ne_zero_of_lt {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hm

/-- Block `b : Fin n` is the frequency `b + 1`. -/
def fr {n : ℕ} (b : Fin n) : ZMod p := (((b : ℕ) + 1 : ℕ) : ZMod p)

variable {n : ℕ} (hpn : p = 2 * n + 1)
include hpn

lemma fr_ne_zero (b : Fin n) : (fr b : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt (by omega) (by have := b.2; omega)

lemma fr_inj {b b' : Fin n} (h : (fr b : ZMod p) = fr b') : b = b' := by
  unfold fr at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by have := b.2; omega),
    Nat.mod_eq_of_lt (by have := b'.2; omega)] at h
  exact Fin.ext (by omega)

lemma fr_add_ne_zero (b b' : Fin n) : (fr b : ZMod p) + fr b' ≠ 0 := by
  unfold fr
  rw [← Nat.cast_add]
  exact natCast_ne_zero_of_lt (by omega) (by have := b.2; have := b'.2; omega)

lemma fr_ne_neg (b b' : Fin n) : (fr b : ZMod p) ≠ -fr b' := by
  intro h
  exact fr_add_ne_zero hpn b b' (by rw [h, neg_add_cancel])

lemma exists_fr {k : ZMod p} (hk : k ≠ 0) : ∃ b : Fin n, k = fr b ∨ k = -fr b := by
  have : NeZero p := ⟨by omega⟩
  have hv : k.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hlt := ZMod.val_lt k
  rcases le_or_gt k.val n with h | h
  · refine ⟨⟨k.val - 1, by omega⟩, Or.inl ?_⟩
    simp only [fr]
    rw [show k.val - 1 + 1 = k.val by omega, ZMod.natCast_zmod_val]
  · refine ⟨⟨p - k.val - 1, by omega⟩, Or.inr ?_⟩
    simp only [fr]
    rw [show p - k.val - 1 + 1 = p - k.val by omega, Nat.cast_sub hlt.le, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring

end Freq

section Bridge
variable {p : ℕ} [NeZero p] {n : ℕ} {ι : Type*} [Fintype ι]

/-- The `z`-weighted units carry the bilinear data of the addition table: for nonzero
frequencies `k, l`, `∑ᵢ zᵢ(c) Xᵢ(k) Yᵢ(l) = (p/2) e(-kc) [k = l]`. -/
def DecData (X Y : ι → ZMod p → ℂ) (z : ι → ZMod p → ℝ) : Prop :=
  ∀ c k l : ZMod p, k ≠ 0 → l ≠ 0 →
    ∑ i, (z i c : ℂ) * (X i k * Y i l) = if k = l then (p : ℂ) / 2 * ch (-(k * c)) else 0

end Bridge

section Subtype

lemma sum_subtype_of_zero {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) (h : ∀ a, ¬ P a → f a = 0) :
    ∑ a : {a // P a}, f a = ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a // ¬ P a} => f a)
    (fun a _ => h a.1 a.2), add_zero]

lemma decData_restrict {p : ℕ} [NeZero p] {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] {X Y : α → ZMod p → ℂ} {z : α → ZMod p → ℝ} (hz : DecData X Y z)
    (h0 : ∀ j c, ¬ P j → z j c = 0) :
    DecData (ι := {j // P j}) (fun j => X j.1) (fun j => Y j.1) (fun j => z j.1) := by
  intro c k l hk hl
  rw [← hz c k l hk hl]
  exact sum_subtype_of_zero P (fun j => (z j c : ℂ) * (X j k * Y j l))
    (fun j hj => by rw [h0 j c hj, Complex.ofReal_zero, zero_mul])

lemma card_ne {H : ℕ} (j0 : Fin H) : Fintype.card {j : Fin H // j ≠ j0} = H - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]


end Subtype

section Fit
variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- Fourier side of the addition table. -/
lemma table_coeff (c k l : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, (((if a + b = c then 1 else 0 : ℝ)) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = if k = l then (p : ℂ) * ch (-(k * c)) else 0 := by
  have h1 : ∀ a : ZMod p, ∑ b : ZMod p, (((if a + b = c then 1 else 0 : ℝ)) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = ch (-(l * c)) * ch ((l - k) * a) := by
    intro a
    rw [Finset.sum_eq_single (c - a)]
    · rw [ite_eq_left (by ring), Complex.ofReal_one, one_mul, ← ch_add, ← ch_add]; ring_nf
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (by rw [← h]; ring)), Complex.ofReal_zero, zero_mul]
    · simp
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_ch_mul]
  by_cases hkl : k = l
  · subst hkl; simp [mul_comm]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hkl)), ite_eq_right hkl, mul_zero]

/-- **(F1)** The bilinear Fourier data of an exact fit. -/
lemma fit_F1 (h : IsExactFitP p H x y V) (c : ZMod p) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∑ j, (V c j : ℂ) * (F (x j) k * F (y j) l) =
      if k = l then (p : ℂ) / 2 * ch (-(k * c)) else 0 := by
  have key : ∑ a : ZMod p, ∑ b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = if k = l then (p : ℂ) * ch (-(k * c)) else 0 := by
    simp_rw [h _ _ c]; exact table_coeff c k l
  have hs : ∀ a b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) =
      ∑ j, (V c j : ℂ) * ((((x j a + y j b) ^ 2 : ℝ)) : ℂ) * (ch (-(k * a)) * ch (-(l * b))) := by
    intro a b; push_cast; rw [Finset.sum_mul]
  simp_rw [hs] at key
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm] at key
  simp_rw [mul_assoc, ← Finset.mul_sum, unit_coeff, sum_ch_neg_mul, ite_eq_right hk, ite_eq_right hl,
    mul_zero, zero_mul, zero_add, add_zero] at key
  rw [show ∑ j, (V c j : ℂ) * (F (x j) k * F (y j) l) =
      (∑ j, (V c j : ℂ) * (2 * (F (x j) k * F (y j) l))) / 2 by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring, key]
  split_ifs <;> ring

/-- Column sums of the read-out: `w_j = ∑_c V c j`. -/
def wv (V : ZMod p → Fin H → ℝ) (j : Fin H) : ℝ := ∑ c, V c j

lemma fit_w_one (h : IsExactFitP p H x y V) (a b : ZMod p) :
    ∑ j, wv V j * (x j a + y j b) ^ 2 = 1 := by
  simp only [wv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [h a b]
  simp

lemma fit_w_data (h : IsExactFitP p H x y V) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∑ j, (wv V j : ℂ) * (F (x j) k * F (y j) l) = 0 := by
  simp only [wv, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fit_F1 h _ hk hl]
  split_ifs
  · rw [← Finset.mul_sum, sum_ch_neg_mul, ite_eq_right hk, mul_zero]
  · simp

lemma fit_exists_j0 (h : IsExactFitP p H x y V) : ∃ j0, wv V j0 ≠ 0 := by
  by_contra hc
  push Not at hc
  have := fit_w_one h 0 0
  simp [hc] at this

/-- The step-3 weights: `z_j(c) = V c j − (w_j / w_{j0}) V c j0`. -/
noncomputable def zv (V : ZMod p → Fin H → ℝ) (j0 j : Fin H) (c : ZMod p) : ℝ :=
  V c j - wv V j / wv V j0 * V c j0

lemma zv_self {j0 : Fin H} (hj0 : wv V j0 ≠ 0) (c : ZMod p) : zv V j0 j0 c = 0 := by
  simp [zv, div_self hj0]

lemma fit_z_data (h : IsExactFitP p H x y V) {j0 : Fin H} :
    DecData (fun j => F (x j)) (fun j => F (y j)) (zv V j0) := by
  intro c k l hk hl
  simp only [zv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
    Finset.sum_sub_distrib]
  rw [fit_F1 h c hk hl]
  have : ∑ j, (wv V j : ℂ) / (wv V j0) * (V c j0) * (F (x j) k * F (y j) l) =
      (V c j0 : ℂ) / (wv V j0) * ∑ j, (wv V j : ℂ) * (F (x j) k * F (y j) l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, fit_w_data h hk hl, mul_zero, sub_zero]

end Fit

section Conv
variable {p : ℕ} [NeZero p]

/-- Convolution identity: `p ∑ₐ f(a)² e(−ma) = ∑ₖ F f k · F f (m − k)`. -/
lemma conv_sq (f : ZMod p → ℝ) (m : ZMod p) :
    (p : ℂ) * ∑ a, (f a : ℂ) ^ 2 * ch (-(m * a)) = ∑ k, F f k * F f (m - k) := by
  simp only [F, Finset.sum_mul_sum]
  have : ∀ k a b : ZMod p, (f a : ℂ) * ch (-(k * a)) * ((f b : ℂ) * ch (-((m - k) * b))) =
      (f a : ℂ) * (f b) * ch (-(m * b)) * ch ((b - a) * k) := by
    intro k a b
    have e : -(k * a) + -((m - k) * b) = -(m * b) + (b - a) * k := by ring
    calc (f a : ℂ) * ch (-(k * a)) * ((f b : ℂ) * ch (-((m - k) * b)))
        = (f a : ℂ) * (f b) * (ch (-(k * a)) * ch (-((m - k) * b))) := by ring
      _ = (f a : ℂ) * (f b) * (ch (-(m * b)) * ch ((b - a) * k)) := by rw [← ch_add, ← ch_add, e]
      _ = _ := by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · rw [← Finset.mul_sum, sum_ch_mul, ite_eq_left (sub_self a)]; ring
  · intro b _ hb
    rw [← Finset.mul_sum, sum_ch_mul, ite_eq_right (sub_ne_zero.mpr hb), mul_zero]
  · simp

end Conv

end MAIS.O62.LowerBound
