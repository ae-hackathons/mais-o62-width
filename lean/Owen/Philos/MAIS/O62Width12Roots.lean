/-
# MAIS-O62 at `p = 7`: the real embedding

`exists_roots` produces real numbers `g₀`, `k₀` with `mG(g₀) = 0` and `pK(k₀) = 0`, and five distinct real roots
`τ₀ < ⋯ < τ₄` of the quintic `t⁵ + q₄ t⁴ + ⋯ + q₀`, whose coefficients are the certificate's `qᵢ` evaluated at
`(g₀, k₀)`. Every root comes from the intermediate value theorem on a rational interval
(`Philos.MAIS.O62Width12Intervals`). The sign conditions are checked by kernel reduction (`rootsOK_true`) in exact
rational interval arithmetic. For the quintic they hold uniformly over the whole box `[GLO, GHI] × [KLO, KHI]`
that contains `(g₀, k₀)` (`InI_irv`, `InI_ihorner`).
-/
import Mathlib
import Philos.MAIS.O62.PackedPoly
import Philos.MAIS.O62Width12Data
import Philos.MAIS.O62Width12Sound
import Philos.MAIS.O62Width12Intervals

namespace Philos.MAIS.O62Width12Roots

open Philos.MAIS.O62.PackedPoly Philos.MAIS.O62Width12Data Philos.MAIS.O62Width12Sound
open Philos.MAIS.O62Width12Intervals

/-! ## Rational interval arithmetic -/

/-- Product of intervals `[a₁, a₂] · [b₁, b₂]` (four corners). -/
def imul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))

/-- Sum of intervals. -/
def iadd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)

/-- Interval Horner evaluation of an integer polynomial. -/
def ipeval (x : ℚ × ℚ) : List ℤ → ℚ × ℚ
  | [] => (0, 0)
  | c :: p => iadd (c, c) (imul x (ipeval x p))

/-- Interval evaluation of a two-variable integer polynomial. -/
def iqeval (x y : ℚ × ℚ) : Q2 → ℚ × ℚ
  | [] => (0, 0)
  | b :: c => iadd (ipeval x b) (imul y (iqeval x y c))

/-- Interval enclosure of a data entry `c(g, k) / d`. -/
def irv (x y : ℚ × ℚ) (d : Q2 × ℕ) : ℚ × ℚ :=
  ((iqeval x y d.1).1 / (max d.2 1 : ℕ), (iqeval x y d.1).2 / (max d.2 1 : ℕ))

/-- Interval Horner evaluation with interval coefficients. -/
def ihorner (t : ℚ × ℚ) : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (0, 0)
  | c :: cs => iadd c (imul t (ihorner t cs))

/-- `v` lies in the interval `I`. -/
def InI (I : ℚ × ℚ) (v : ℝ) : Prop := (I.1 : ℝ) ≤ v ∧ v ≤ (I.2 : ℝ)

lemma le_mul_of_mem {a1 a2 b1 b2 u v : ℝ} (hu : a1 ≤ u ∧ u ≤ a2) (hv : b1 ≤ v ∧ v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
      u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  -- `u ↦ u v` is monotone or antitone, and so is `v ↦ a v` for each corner `a`
  have hmid : min (a1 * v) (a2 * v) ≤ u * v ∧ u * v ≤ max (a1 * v) (a2 * v) := by
    rcases le_total 0 v with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have hc : ∀ a : ℝ, min (a * b1) (a * b2) ≤ a * v ∧ a * v ≤ max (a * b1) (a * b2) := by
    intro a
    rcases le_total 0 a with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  refine ⟨le_trans (min_le_min (hc a1).1 (hc a2).1) hmid.1,
    le_trans hmid.2 (max_le_max (hc a1).2 (hc a2).2)⟩

lemma InI_mul {a b : ℚ × ℚ} {u v : ℝ} (hu : InI a u) (hv : InI b v) : InI (imul a b) (u * v) := by
  unfold InI imul
  push_cast
  exact le_mul_of_mem hu hv

lemma InI_add {a b : ℚ × ℚ} {u v : ℝ} (hu : InI a u) (hv : InI b v) : InI (iadd a b) (u + v) := by
  unfold InI iadd at *
  push_cast
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

lemma InI_const (q : ℚ) : InI (q, q) (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma InI_ipeval {x : ℚ × ℚ} {u : ℝ} (hu : InI x u) (p : List ℤ) : InI (ipeval x p) (peval u p) := by
  induction p with
  | nil => exact ⟨by simp [ipeval], by simp [ipeval]⟩
  | cons c p ih =>
    simp only [ipeval, peval_cons]
    have := InI_add (InI_const (c : ℚ)) (InI_mul hu ih)
    simpa using this

lemma InI_iqeval {x y : ℚ × ℚ} {u v : ℝ} (hu : InI x u) (hv : InI y v) (c : Q2) :
    InI (iqeval x y c) (qeval u v c) := by
  induction c with
  | nil => exact ⟨by simp [iqeval], by simp [iqeval]⟩
  | cons b c ih =>
    simp only [iqeval, qeval_cons]
    exact InI_add (InI_ipeval hu b) (InI_mul hv ih)

lemma InI_irv {x y : ℚ × ℚ} {u v : ℝ} (hu : InI x u) (hv : InI y v) (d : Q2 × ℕ) :
    InI (irv x y d) (rv u v d) := by
  have h := InI_iqeval hu hv d.1
  unfold InI irv rv realVal at *
  push_cast at h ⊢
  have hm : (0 : ℝ) < max (d.2 : ℝ) 1 := lt_max_of_lt_right one_pos
  exact ⟨div_le_div_of_nonneg_right h.1 hm.le, div_le_div_of_nonneg_right h.2 hm.le⟩

/-- Real Horner evaluation. -/
def hornerR (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + t * hornerR t cs

lemma InI_ihorner {t : ℚ × ℚ} {s : ℝ} (hs : InI t s) :
    ∀ (Is : List (ℚ × ℚ)) (cs : List ℝ), List.Forall₂ InI Is cs → InI (ihorner t Is) (hornerR s cs)
  | [], [], _ => ⟨by simp [ihorner, hornerR], by simp [ihorner, hornerR]⟩
  | I :: Is, c :: cs, h => by
    rcases List.forall₂_cons.mp h with ⟨hc, h'⟩
    exact InI_add hc (InI_mul hs (InI_ihorner hs Is cs h'))

lemma continuous_hornerR (cs : List ℝ) : Continuous (fun t => hornerR t cs) := by
  induction cs with
  | nil => simpa [hornerR] using continuous_const
  | cons c cs ih =>
    show Continuous fun t => c + t * hornerR t cs
    exact continuous_const.add (continuous_id.mul ih)

lemma continuous_peval (p : List ℤ) : Continuous (fun t : ℝ => peval t p) := by
  induction p with
  | nil => simpa using continuous_const
  | cons c p ih =>
    show Continuous fun t : ℝ => (c : ℝ) + t * peval t p
    exact continuous_const.add (continuous_id.mul ih)

/-- Exact evaluation over `ℚ`. -/
def pevalQ (x : ℚ) : List ℤ → ℚ
  | [] => 0
  | c :: p => c + x * pevalQ x p

lemma pevalQ_cast (x : ℚ) (p : List ℤ) : ((pevalQ x p : ℚ) : ℝ) = peval (x : ℝ) p := by
  induction p with
  | nil => simp [pevalQ]
  | cons c p ih => simp [pevalQ, ih]

/-! ## The checked sign conditions -/

/-- The quintic's coefficients `q₀, …, q₄, 1` at `(g₀, k₀)`. -/
noncomputable def qcoefs (g0 k0 : ℝ) : List ℝ :=
  (List.range 5).map (fun i => rv g0 k0 (ent1 qq i)) ++ [1]

/-- Interval enclosures of the quintic's coefficients over the box. -/
def qints : List (ℚ × ℚ) :=
  (List.range 5).map (fun i => irv (GLO, GHI) (KLO, KHI) (ent1 qq i)) ++ [(1, 1)]

/-- The quintic changes sign on `[l, r]`, for every point of the box. -/
def sgnOK (l r : ℚ) : Bool :=
  (decide ((ihorner (l, l) qints).2 < 0) && decide (0 < (ihorner (r, r) qints).1)) ||
    (decide (0 < (ihorner (l, l) qints).1) && decide ((ihorner (r, r) qints).2 < 0))

/-- All sign conditions and orderings. -/
def rootsOK : Bool :=
  decide (pevalQ GLO mG * pevalQ GHI mG < 0) && decide (GLO ≤ GHI) &&
    decide (pevalQ KLO pK * pevalQ KHI pK < 0) && decide (KLO ≤ KHI) &&
    (List.range 5).all (fun j => decide (RLs.getD j 0 ≤ RRs.getD j 0) &&
      sgnOK (RLs.getD j 0) (RRs.getD j 0)) &&
    (List.range 4).all (fun j => decide (RRs.getD j 0 < RLs.getD (j + 1) 0))

theorem rootsOK_true : rootsOK = true := by decide +kernel

/-! ## Roots by the intermediate value theorem -/

lemma exists_root_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (hlr : l ≤ r)
    (h : f l * f r < 0) : ∃ t ∈ Set.Icc l r, f t = 0 := by
  rcases lt_or_gt_of_ne (show f l ≠ 0 by rintro h0; simp [h0] at h) with hl | hl
  · have hr : 0 < f r := by
      by_contra hr; have hr' := not_lt.mp hr; nlinarith
    exact intermediate_value_Icc hlr hf.continuousOn ⟨hl.le, hr.le⟩
  · have hr : f r < 0 := by
      by_contra hr; have hr' := not_lt.mp hr; nlinarith
    exact intermediate_value_Icc' hlr hf.continuousOn ⟨hr.le, hl.le⟩

lemma forall2_qints {g0 k0 : ℝ} (hg : InI (GLO, GHI) g0) (hk : InI (KLO, KHI) k0) :
    List.Forall₂ InI qints (qcoefs g0 k0) := by
  have e1 : qints = [irv (GLO, GHI) (KLO, KHI) (ent1 qq 0), irv (GLO, GHI) (KLO, KHI) (ent1 qq 1),
      irv (GLO, GHI) (KLO, KHI) (ent1 qq 2), irv (GLO, GHI) (KLO, KHI) (ent1 qq 3),
      irv (GLO, GHI) (KLO, KHI) (ent1 qq 4), (1, 1)] := rfl
  have e2 : qcoefs g0 k0 = [rv g0 k0 (ent1 qq 0), rv g0 k0 (ent1 qq 1), rv g0 k0 (ent1 qq 2),
      rv g0 k0 (ent1 qq 3), rv g0 k0 (ent1 qq 4), 1] := rfl
  rw [e1, e2]
  refine .cons (InI_irv hg hk _) (.cons (InI_irv hg hk _) (.cons (InI_irv hg hk _)
    (.cons (InI_irv hg hk _) (.cons (InI_irv hg hk _) (.cons ?_ .nil)))))
  exact ⟨by norm_num, by norm_num⟩

lemma exists_root_of_sgnOK {g0 k0 : ℝ} (hg : InI (GLO, GHI) g0) (hk : InI (KLO, KHI) k0) {l r : ℚ}
    (hlr : l ≤ r) (h : sgnOK l r = true) :
    ∃ t ∈ Set.Icc (l : ℝ) r, hornerR t (qcoefs g0 k0) = 0 := by
  have hA := InI_ihorner (InI_const l) qints (qcoefs g0 k0) (forall2_qints hg hk)
  have hB := InI_ihorner (InI_const r) qints (qcoefs g0 k0) (forall2_qints hg hk)
  refine exists_root_of_mul_neg (continuous_hornerR _) (by exact_mod_cast hlr) ?_
  unfold sgnOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : ((ihorner (l, l) qints).2 : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < (ihorner (r, r) qints).1 := by exact_mod_cast h2
    exact mul_neg_of_neg_of_pos (lt_of_le_of_lt hA.2 h1') (lt_of_lt_of_le h2' hB.1)
  · have h1' : (0 : ℝ) < (ihorner (l, l) qints).1 := by exact_mod_cast h1
    have h2' : ((ihorner (r, r) qints).2 : ℝ) < 0 := by exact_mod_cast h2
    exact mul_neg_of_pos_of_neg (lt_of_lt_of_le h1' hA.1) (lt_of_le_of_lt hB.2 h2')

lemma rootsOK_spec :
    pevalQ GLO mG * pevalQ GHI mG < 0 ∧ GLO ≤ GHI ∧ pevalQ KLO pK * pevalQ KHI pK < 0 ∧ KLO ≤ KHI ∧
      (∀ j < 5, RLs.getD j 0 ≤ RRs.getD j 0 ∧ sgnOK (RLs.getD j 0) (RRs.getD j 0) = true) ∧
      ∀ j < 4, RRs.getD j 0 < RLs.getD (j + 1) 0 := by
  have h := rootsOK_true
  simp only [rootsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun j hj => h5 j hj, h6⟩

/-- **The real embedding.** Roots `g₀` of `mG` and `k₀` of `pK`, and five distinct real roots of the quintic
with coefficients evaluated at `(g₀, k₀)`. -/
theorem exists_roots : ∃ g0 k0 : ℝ, peval g0 mG = 0 ∧ peval k0 pK = 0 ∧
    ∃ τ : Fin 5 → ℝ, StrictMono τ ∧ ∀ i, hornerR (τ i) (qcoefs g0 k0) = 0 := by
  obtain ⟨hgs, hgle, hks, hkle, hroots, hord⟩ := rootsOK_spec
  obtain ⟨g0, hg0, hg⟩ := exists_root_of_mul_neg (continuous_peval mG)
    (show (GLO : ℝ) ≤ GHI by exact_mod_cast hgle) (by
      rw [← pevalQ_cast, ← pevalQ_cast]; exact_mod_cast hgs)
  obtain ⟨k0, hk0, hk⟩ := exists_root_of_mul_neg (continuous_peval pK)
    (show (KLO : ℝ) ≤ KHI by exact_mod_cast hkle) (by
      rw [← pevalQ_cast, ← pevalQ_cast]; exact_mod_cast hks)
  have hgI : InI (GLO, GHI) g0 := hg0
  have hkI : InI (KLO, KHI) k0 := hk0
  have hex : ∀ j : Fin 5, ∃ t ∈ Set.Icc ((RLs.getD j 0 : ℚ) : ℝ) (RRs.getD j 0),
      hornerR t (qcoefs g0 k0) = 0 := fun j =>
    exists_root_of_sgnOK hgI hkI (hroots j j.2).1 (hroots j j.2).2
  choose τ hτI hτ using hex
  refine ⟨g0, k0, hg, hk, τ, ?_, hτ⟩
  refine Fin.strictMono_iff_lt_succ.mpr (fun i => ?_)
  have h1 := (hτI i.castSucc).2
  have h2 := (hτI i.succ).1
  have h3 : ((RRs.getD i 0 : ℚ) : ℝ) < RLs.getD (i + 1) 0 := by exact_mod_cast hord i i.2
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  linarith

end Philos.MAIS.O62Width12Roots
