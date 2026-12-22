/-
# Packed exact arithmetic in `ℤ[g, k] / (m_I(g), m_O(k))`, checked by kernel reduction

This module is the reusable engine behind `Philos.MAIS.O62Width12`. It proves identities in a two-step
number-field tower `K = ℚ(g₀, k₀)`, where `g₀` is a root of a monic integer polynomial `m_I` and `k₀` is a
root of a monic integer polynomial `m_O`, by a computation that the Lean kernel can run quickly.

**Why packing.** The kernel reduces a few hundred thousand elementary steps per second, but one step can
multiply two GMP integers of any size. So an element `c(g, k)/d` of `K` (with `c` an integer polynomial) is
run as the single integer `P = c(X, Y)`, `Y = X ^ S`, for a large `X` (Kronecker substitution). Sums and
products of elements are then sums and products of integers: the polynomial `c` is never built. It exists
only in the proofs, as a *ghost* (`Rep`), together with an `ℓ¹` bound `nb` and length bounds `lg` (degree in
`g`, plus one) and `lk` (degree in `k`, plus one) that the run does carry.

**The zero test** (`check`). At the end of a computation the ghost `c` has to vanish modulo `(m_I, m_O)`.
The run takes the balanced remainder of `P` modulo the integer `m_O(Y)`, splits it into its balanced base-`Y`
digits, and takes each digit's balanced remainder modulo `m_I(X)`. `check_sound` shows that if all of these
are `0`, and the bounds certify that nothing overflowed, then `c(g₀, k₀) = 0` for every pair of roots. The
proof goes through two explicit ghost reductions (`kred`, `gred`), which replace `kᶨ` and `gⁱ` by their
reductions modulo `m_O` and `m_I` read off a table (`genTab`). These reductions are what make the integer
remainders equal to packed polynomials with small coefficients, so that a zero integer means a zero
polynomial.

Nothing here is specific to `p = 7`: the moduli, `X`, `S` and the table sizes are parameters.
-/
import Mathlib

namespace Philos.MAIS.O62.PackedPoly

/-! ## Integer coefficient lists (low → high) -/

/-- Coefficientwise sum of two coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def psmul (s : ℤ) (p : List ℤ) : List ℤ := p.map (s * ·)

/-- Product of two coefficient lists (the empty list is the zero polynomial). -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => padd (psmul a (b :: q)) (0 :: pmul p (b :: q))

/-- Evaluation of an integer coefficient list at `x` in any commutative ring (Horner). -/
def peval {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + x * peval x p

/-- The `ℓ¹` norm of a coefficient list. -/
def pl1 (p : List ℤ) : ℕ := (p.map Int.natAbs).sum

section PList

variable {R : Type*} [CommRing R] (x : R)

@[simp] lemma peval_nil : peval x [] = 0 := rfl

@[simp] lemma peval_cons (a : ℤ) (p : List ℤ) : peval x (a :: p) = a + x * peval x p := rfl

lemma peval_padd (p q : List ℤ) : peval x (padd p q) = peval x p + peval x q := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, peval_cons, ih]; push_cast; ring

lemma peval_psmul (s : ℤ) (p : List ℤ) : peval x (psmul s p) = s * peval x p := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    simp only [psmul, List.map_cons, peval_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma peval_pmul (p q : List ℤ) : peval x (pmul p q) = peval x p * peval x q := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul]
    | cons b q =>
      simp only [pmul]
      rw [peval_padd, peval_psmul, peval_cons x 0, ih]
      simp only [peval_cons]; push_cast; ring

lemma peval_append (p q : List ℤ) : peval x (p ++ q) = peval x p + x ^ p.length * peval x q := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, peval_cons, ih, List.length_cons]; ring

lemma peval_eq_zero_of_forall {p : List ℤ} (h : ∀ a ∈ p, a = 0) : peval x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [peval_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    simp

lemma map_peval {S : Type*} [CommRing S] (f : R →+* S) (p : List ℤ) :
    f (peval x p) = peval (f x) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

@[simp] lemma pl1_nil : pl1 [] = 0 := rfl

@[simp] lemma pl1_cons (a : ℤ) (p : List ℤ) : pl1 (a :: p) = a.natAbs + pl1 p := by simp [pl1]

lemma pl1_padd (p q : List ℤ) : pl1 (padd p q) ≤ pl1 p + pl1 q := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q =>
      simp only [padd, pl1_cons]
      have := Int.natAbs_add_le a b
      have := ih q
      omega

lemma pl1_psmul (s : ℤ) (p : List ℤ) : pl1 (psmul s p) = s.natAbs * pl1 p := by
  induction p with
  | nil => simp [psmul]
  | cons a p ih =>
    simp only [psmul, List.map_cons, pl1_cons] at ih ⊢
    rw [ih, Int.natAbs_mul]; ring

lemma pl1_pmul (p q : List ℤ) : pl1 (pmul p q) ≤ pl1 p * pl1 q := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul]
    | cons b q =>
      simp only [pmul]
      calc pl1 (padd (psmul a (b :: q)) (0 :: pmul p (b :: q)))
          ≤ pl1 (psmul a (b :: q)) + pl1 (0 :: pmul p (b :: q)) := pl1_padd _ _
        _ ≤ a.natAbs * pl1 (b :: q) + pl1 p * pl1 (b :: q) := by
            rw [pl1_psmul, pl1_cons]; simpa using ih
        _ = pl1 (a :: p) * pl1 (b :: q) := by simp only [pl1_cons]; ring

lemma natAbs_le_pl1 {p : List ℤ} {a : ℤ} (h : a ∈ p) : a.natAbs ≤ pl1 p := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    simp only [List.mem_cons] at h
    rw [pl1_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

lemma length_padd (p q : List ℤ) : (padd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp [padd, ih]

@[simp] lemma length_psmul (s : ℤ) (p : List ℤ) : (psmul s p).length = p.length := by
  simp [psmul]

lemma length_pmul_le (p q : List ℤ) : (pmul p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul]
    | cons b q =>
      simp only [pmul, length_padd, length_psmul, List.length_cons] at ih ⊢
      omega

/-- `|p(X)| ≤ ‖p‖₁ Xⁿ` when `p` has at most `n + 1` coefficients and `X ≥ 1`. -/
lemma abs_peval_le {X : ℤ} (hX : 1 ≤ X) (p : List ℤ) (n : ℕ) (hn : p.length ≤ n + 1) :
    |peval X p| ≤ (pl1 p : ℤ) * X ^ n := by
  induction p generalizing n with
  | nil => simp
  | cons a p ih =>
    simp only [peval_cons, pl1_cons, Int.cast_id]
    have hXn : (1 : ℤ) ≤ X ^ n := one_le_pow₀ hX
    have ha : |a| * 1 ≤ |a| * X ^ n := mul_le_mul_of_nonneg_left hXn (abs_nonneg a)
    have hnat : ((a.natAbs : ℕ) : ℤ) = |a| := Int.natCast_natAbs a
    rcases p with _ | ⟨b, p⟩
    · simp only [peval_nil, mul_zero, add_zero, pl1_nil]
      push_cast; linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      have h1 := ih m (by simp at hn ⊢; omega)
      have hX0 : (0 : ℤ) ≤ X := by linarith
      calc |a + X * peval X (b :: p)| ≤ |a| + X * |peval X (b :: p)| := by
            calc |a + X * peval X (b :: p)| ≤ |a| + |X * peval X (b :: p)| := abs_add_le _ _
              _ = |a| + X * |peval X (b :: p)| := by rw [abs_mul, abs_of_nonneg hX0]
        _ ≤ |a| * X ^ (m + 1) + X * ((pl1 (b :: p) : ℤ) * X ^ m) := by
            gcongr; linarith
        _ = ((a.natAbs + pl1 (b :: p) : ℕ) : ℤ) * X ^ (m + 1) := by
            push_cast; ring

/-- A small polynomial vanishing at a large integer has all coefficients zero. -/
lemma eq_zero_of_peval_eq_zero {X : ℤ} (hX : 0 < X) (p : List ℤ) (h0 : peval X p = 0)
    (hb : 2 * (pl1 p : ℤ) < X) : ∀ a ∈ p, a = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [peval_cons, Int.cast_id, pl1_cons] at h0 hb
    push_cast at hb
    have hpe : peval X p = 0 := by
      by_contra hne
      have h1 : 1 ≤ |peval X p| := Int.one_le_abs hne
      have h2 : |a| = X * |peval X p| := by
        have : a = -(X * peval X p) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos hX]
      have h3 : X ≤ |a| := by rw [h2]; nlinarith
      have h4 : ((a.natAbs : ℕ) : ℤ) = |a| := Int.natCast_natAbs a
      have h5 : (0 : ℤ) ≤ pl1 p := by positivity
      linarith
    have ha : a = 0 := by rw [hpe, mul_zero, add_zero] at h0; exact h0
    intro b hb'
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ha
    · exact ih hpe (by have := abs_nonneg a; linarith) b hb'

end PList

/-! ## Balanced remainders and balanced digits -/

/-- Balanced remainder of `v` modulo `m > 0`, in `[-(m/2), m - m/2)`. -/
def bmodI (v m : ℤ) : ℤ := (v + m / 2) % m - m / 2

lemma bmodI_eq {v m q : ℤ} (hm : 0 < m) (hvq : v ≡ q [ZMOD m]) (hq : 2 * |q| < m) :
    bmodI v m = q := by
  unfold bmodI
  have h1 : (v + m / 2) % m = (q + m / 2) % m := Int.ModEq.add_right _ hvq
  have hq' := abs_lt.mp (show |q| < m by linarith [abs_nonneg q])
  have h2 : 0 ≤ q + m / 2 := by
    have : -q ≤ |q| := neg_le_abs q
    omega
  have h3 : q + m / 2 < m := by
    have : q ≤ |q| := le_abs_self q
    omega
  rw [h1, Int.emod_eq_of_lt h2 h3]; ring

/-- The first `n` balanced base-`Y` digits of `v`. -/
def digits (Y : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, v => bmodI v Y :: digits Y n ((v - bmodI v Y) / Y)

lemma digits_peval {Y : ℤ} (hY : 0 < Y) (n : ℕ) (bs : List ℤ) (hlen : bs.length ≤ n)
    (hb : ∀ b ∈ bs, 2 * |b| < Y) :
    digits Y n (peval Y bs) = bs ++ List.replicate (n - bs.length) 0 := by
  induction n generalizing bs with
  | zero => simp at hlen; subst hlen; rfl
  | succ n ih =>
    rcases bs with _ | ⟨b, bs⟩
    · have h0 : bmodI 0 Y = 0 := bmodI_eq hY (Int.ModEq.refl 0) (by simpa using hY)
      simp only [digits, peval_nil, h0, sub_zero, Int.zero_ediv, List.nil_append,
        List.length_nil, Nat.sub_zero]
      rw [show (0 : ℤ) = peval Y [] from rfl, ih [] (by simp) (by simp)]
      simp [List.replicate_succ]
    · simp only [peval_cons, Int.cast_id]
      have hb0 : bmodI (b + Y * peval Y bs) Y = b :=
        bmodI_eq hY (by simp [Int.ModEq, Int.add_mul_emod_self_left]) (hb b (by simp))
      simp only [digits, hb0, add_sub_cancel_left]
      rw [Int.mul_ediv_cancel_left _ hY.ne', ih bs (by simp at hlen; omega)
        (fun c hc => hb c (by simp [hc]))]
      simp [List.length_cons]

/-! ## Two-variable integer polynomials: lists over `k` of lists over `g` -/

/-- A polynomial in `g, k`: the `j`-th entry is the coefficient list (in `g`) of `kᶨ`. -/
abbrev Q2 := List (List ℤ)

/-- Sum of two-variable polynomials. -/
def qadd : Q2 → Q2 → Q2
  | [], c => c
  | b :: c, [] => b :: c
  | b :: c, b' :: c' => padd b b' :: qadd c c'

/-- Scalar multiple. -/
def qsmul (s : ℤ) (c : Q2) : Q2 := c.map (psmul s)

/-- Product with a polynomial in `g` alone. -/
def qmulc (b : List ℤ) (c : Q2) : Q2 := c.map (pmul b)

/-- Product of two-variable polynomials. -/
def qmul : Q2 → Q2 → Q2
  | [], _ => []
  | _ :: _, [] => []
  | b :: c, b' :: c' => qadd (qmulc b (b' :: c')) ([] :: qmul c (b' :: c'))

/-- Evaluation at `(x, y)` (Horner in `y`). -/
def qeval {R : Type*} [CommRing R] (x y : R) : Q2 → R
  | [] => 0
  | b :: c => peval x b + y * qeval x y c

/-- `ℓ¹` norm. -/
def ql1 (c : Q2) : ℕ := (c.map pl1).sum

/-- Every block has at most `n` coefficients (degree in `g` below `n`). -/
def ILen (c : Q2) (n : ℕ) : Prop := ∀ b ∈ c, b.length ≤ n

section QList

variable {R : Type*} [CommRing R] (x y : R)

@[simp] lemma qeval_nil : qeval x y [] = 0 := rfl

@[simp] lemma qeval_cons (b : List ℤ) (c : Q2) :
    qeval x y (b :: c) = peval x b + y * qeval x y c := rfl

lemma qeval_qadd (c c' : Q2) : qeval x y (qadd c c') = qeval x y c + qeval x y c' := by
  induction c generalizing c' with
  | nil => simp [qadd]
  | cons b c ih =>
    cases c' with
    | nil => simp [qadd]
    | cons b' c' => simp only [qadd, qeval_cons, ih, peval_padd]; ring

lemma qeval_qsmul (s : ℤ) (c : Q2) : qeval x y (qsmul s c) = s * qeval x y c := by
  induction c with
  | nil => simp [qsmul]
  | cons b c ih =>
    simp only [qsmul, List.map_cons, qeval_cons] at ih ⊢
    rw [ih, peval_psmul]; ring

lemma qeval_qmulc (b : List ℤ) (c : Q2) : qeval x y (qmulc b c) = peval x b * qeval x y c := by
  induction c with
  | nil => simp [qmulc]
  | cons b' c ih =>
    simp only [qmulc, List.map_cons, qeval_cons] at ih ⊢
    rw [ih, peval_pmul]; ring

lemma qeval_qmul (c c' : Q2) : qeval x y (qmul c c') = qeval x y c * qeval x y c' := by
  induction c with
  | nil => simp [qmul]
  | cons b c ih =>
    cases c' with
    | nil => simp [qmul]
    | cons b' c' =>
      simp only [qmul]
      rw [qeval_qadd, qeval_qmulc, qeval_cons x y [], ih]
      simp only [qeval_cons, peval_nil]; ring

lemma qeval_eq_peval_map (X Y : ℤ) (c : Q2) : qeval X Y c = peval Y (c.map (peval X)) := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [ih]

@[simp] lemma ql1_nil : ql1 [] = 0 := rfl

@[simp] lemma ql1_cons (b : List ℤ) (c : Q2) : ql1 (b :: c) = pl1 b + ql1 c := by simp [ql1]

lemma ql1_qadd (c c' : Q2) : ql1 (qadd c c') ≤ ql1 c + ql1 c' := by
  induction c generalizing c' with
  | nil => simp [qadd]
  | cons b c ih =>
    cases c' with
    | nil => simp [qadd]
    | cons b' c' =>
      simp only [qadd, ql1_cons]
      have := pl1_padd b b'
      have := ih c'
      omega

lemma ql1_qsmul (s : ℤ) (c : Q2) : ql1 (qsmul s c) = s.natAbs * ql1 c := by
  induction c with
  | nil => simp [qsmul]
  | cons b c ih =>
    simp only [qsmul, List.map_cons, ql1_cons] at ih ⊢
    rw [ih, pl1_psmul]; ring

lemma ql1_qmulc (b : List ℤ) (c : Q2) : ql1 (qmulc b c) ≤ pl1 b * ql1 c := by
  induction c with
  | nil => simp [qmulc]
  | cons b' c ih =>
    simp only [qmulc, List.map_cons, ql1_cons] at ih ⊢
    have := pl1_pmul b b'
    nlinarith

lemma ql1_qmul (c c' : Q2) : ql1 (qmul c c') ≤ ql1 c * ql1 c' := by
  induction c with
  | nil => simp [qmul]
  | cons b c ih =>
    cases c' with
    | nil => simp [qmul]
    | cons b' c' =>
      simp only [qmul]
      calc ql1 (qadd (qmulc b (b' :: c')) ([] :: qmul c (b' :: c')))
          ≤ ql1 (qmulc b (b' :: c')) + ql1 ([] :: qmul c (b' :: c')) := ql1_qadd _ _
        _ ≤ pl1 b * ql1 (b' :: c') + ql1 c * ql1 (b' :: c') := by
            have h1 := ql1_qmulc b (b' :: c')
            have h2 : ql1 ([] :: qmul c (b' :: c')) = ql1 (qmul c (b' :: c')) := by simp
            rw [h2]; exact Nat.add_le_add h1 ih
        _ = ql1 (b :: c) * ql1 (b' :: c') := by simp only [ql1_cons]; ring

lemma pl1_le_ql1 {c : Q2} {b : List ℤ} (h : b ∈ c) : pl1 b ≤ ql1 c := by
  induction c with
  | nil => simp at h
  | cons b' c ih =>
    simp only [List.mem_cons] at h
    rw [ql1_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

lemma length_qadd (c c' : Q2) : (qadd c c').length = max c.length c'.length := by
  induction c generalizing c' with
  | nil => simp [qadd]
  | cons b c ih =>
    cases c' with
    | nil => simp [qadd]
    | cons b' c' => simp [qadd, ih]

lemma length_qmul_le (c c' : Q2) : (qmul c c').length ≤ c.length + c'.length - 1 := by
  induction c with
  | nil => simp [qmul]
  | cons b c ih =>
    cases c' with
    | nil => simp [qmul]
    | cons b' c' =>
      simp only [qmul, length_qadd, qmulc, List.length_map, List.length_cons] at ih ⊢
      omega

lemma ILen_mono {c : Q2} {n m : ℕ} (h : ILen c n) (hnm : n ≤ m) : ILen c m :=
  fun b hb => (h b hb).trans hnm

lemma ILen_qadd {c c' : Q2} {n n' : ℕ} (h : ILen c n) (h' : ILen c' n') :
    ILen (qadd c c') (max n n') := by
  induction c generalizing c' with
  | nil => simp only [qadd]; exact ILen_mono h' (le_max_right _ _)
  | cons b c ih =>
    cases c' with
    | nil => simp only [qadd]; exact ILen_mono h (le_max_left _ _)
    | cons b' c' =>
      intro d hd
      simp only [qadd, List.mem_cons] at hd
      rcases hd with rfl | hd
      · rw [length_padd]
        exact max_le_max (h b (by simp)) (h' b' (by simp))
      · exact ih (fun e he => h e (by simp [he])) (fun e he => h' e (by simp [he])) d hd

lemma ILen_qsmul {c : Q2} {n : ℕ} (s : ℤ) (h : ILen c n) : ILen (qsmul s c) n := by
  intro d hd
  simp only [qsmul, List.mem_map] at hd
  obtain ⟨b, hb, rfl⟩ := hd
  rw [length_psmul]; exact h b hb

lemma ILen_qmul {c c' : Q2} {n n' : ℕ} (h : ILen c n) (h' : ILen c' n') :
    ILen (qmul c c') (n + n' - 1) := by
  induction c with
  | nil => simp [qmul, ILen]
  | cons b c ih =>
    cases c' with
    | nil => simp [qmul, ILen]
    | cons b' c' =>
      simp only [qmul]
      have h1 : ILen (qmulc b (b' :: c')) (n + n' - 1) := by
        intro d hd
        simp only [qmulc, List.mem_map] at hd
        obtain ⟨e, he, rfl⟩ := hd
        have := length_pmul_le b e
        have := h b (by simp)
        have := h' e he
        omega
      have h2 : ILen ([] :: qmul c (b' :: c')) (n + n' - 1) := by
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · simp
        · exact ih (fun e he => h e (by simp [he])) d hd
      simpa using ILen_qadd h1 h2

end QList

/-! ## Reduction tables `xʲ mod m` -/

/-- Last entry of a list (`0` for the empty list). -/
def lastI : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | _ :: b :: v => lastI (b :: v)

/-- A list without its last entry. -/
def initI : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | a :: b :: v => a :: initI (b :: v)

lemma initI_append_lastI : ∀ v : List ℤ, v ≠ [] → initI v ++ [lastI v] = v
  | [a], _ => rfl
  | a :: b :: v, _ => by
    simp only [initI, lastI, List.cons_append]
    rw [initI_append_lastI (b :: v) (by simp)]

lemma length_initI : ∀ v : List ℤ, (initI v).length = v.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: v => by simp only [initI, List.length_cons, length_initI (b :: v)]; omega

lemma lastI_mem : ∀ v : List ℤ, v ≠ [] → lastI v ∈ v
  | [a], _ => by simp [lastI]
  | a :: b :: v, _ => by
    simp only [lastI]
    exact List.mem_cons_of_mem _ (lastI_mem (b :: v) (by simp))

/-- One step `v ↦ x · v mod m` on a length-`deg m` vector; `mlow` is `m` without its leading `1`. -/
def tstep (mlow v : List ℤ) : List ℤ := padd (0 :: initI v) (psmul (-lastI v) mlow)

/-- `n` consecutive table rows starting from `v`. -/
def genTabAux (mlow : List ℤ) : List ℤ → ℕ → List (List ℤ)
  | _, 0 => []
  | v, n + 1 => v :: genTabAux mlow (tstep mlow v) n

/-- The table of `xʲ mod m` for `j < n`, each row a length-`deg m` coefficient list. Here `m` is monic,
low → high, so `m = m.dropLast ++ [1]`. -/
def genTab (m : List ℤ) (n : ℕ) : List (List ℤ) :=
  genTabAux m.dropLast (1 :: List.replicate (m.length - 2) 0) n

/-- The table rows from index `j` on represent `xʲ, xʲ⁺¹, …` modulo `M`. -/
def TabOK {R : Type*} [CommRing R] (x M : R) : List (List ℤ) → ℕ → Prop
  | [], _ => True
  | t :: T, j => (∃ s : R, peval x t = x ^ j + s * M) ∧ TabOK x M T (j + 1)

/-- The largest `ℓ¹` norm of a table row. -/
def maxL1 (T : List (List ℤ)) : ℕ := T.foldr (fun t acc => max (pl1 t) acc) 0

lemma pl1_le_maxL1 {T : List (List ℤ)} {t : List ℤ} (h : t ∈ T) : pl1 t ≤ maxL1 T := by
  induction T with
  | nil => simp at h
  | cons t' T ih =>
    simp only [List.mem_cons] at h
    simp only [maxL1, List.foldr_cons] at ih ⊢
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

section Tables

variable {R : Type*} [CommRing R] (x : R)

lemma peval_tstep (mlow v : List ℤ) (hd : v.length = mlow.length) (hpos : 0 < mlow.length) :
    peval x (tstep mlow v) = x * peval x v - lastI v * peval x (mlow ++ [1]) := by
  have hv : v ≠ [] := by rintro rfl; simp at hd; omega
  have hsplit := initI_append_lastI v hv
  have hlen : (initI v).length + 1 = mlow.length := by rw [length_initI]; omega
  have hv' : peval x v = peval x (initI v) + x ^ (initI v).length * (lastI v : R) := by
    have := congrArg (peval x) hsplit
    rw [peval_append] at this
    rw [← this]; simp
  unfold tstep
  rw [peval_padd, peval_psmul, peval_append, hv']
  simp only [peval_cons, Int.cast_zero, zero_add, peval_nil, mul_zero, add_zero,
    Int.cast_one, mul_one, Int.cast_neg]
  rw [← hlen, pow_succ]; ring

lemma length_tstep (mlow v : List ℤ) (hd : v.length = mlow.length) (hpos : 0 < mlow.length) :
    (tstep mlow v).length = mlow.length := by
  unfold tstep
  rw [length_padd, length_psmul, List.length_cons, length_initI]; omega

lemma genTabAux_spec (mlow : List ℤ) (hpos : 0 < mlow.length) :
    ∀ (n : ℕ) (v : List ℤ) (j : ℕ), v.length = mlow.length →
      (∃ s : R, peval x v = x ^ j + s * peval x (mlow ++ [1])) →
      TabOK x (peval x (mlow ++ [1])) (genTabAux mlow v n) j ∧
        ∀ t ∈ genTabAux mlow v n, t.length = mlow.length
  | 0, _, _, _, _ => ⟨trivial, by simp [genTabAux]⟩
  | n + 1, v, j, hd, ⟨s, hs⟩ => by
    have hnext : ∃ s' : R, peval x (tstep mlow v) = x ^ (j + 1) + s' * peval x (mlow ++ [1]) :=
      ⟨x * s - lastI v, by rw [peval_tstep x mlow v hd hpos, hs]; ring⟩
    obtain ⟨h1, h2⟩ := genTabAux_spec mlow hpos n (tstep mlow v) (j + 1)
      (length_tstep mlow v hd hpos) hnext
    refine ⟨⟨⟨s, hs⟩, h1⟩, ?_⟩
    intro t ht
    simp only [genTabAux, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hd
    · exact h2 t ht

lemma genTab_spec (m : List ℤ) (hm : m = m.dropLast ++ [1]) (hlen : 2 ≤ m.length) (n : ℕ) :
    TabOK x (peval x m) (genTab m n) 0 ∧ ∀ t ∈ genTab m n, t.length = m.length - 1 := by
  have hdl : m.dropLast.length = m.length - 1 := List.length_dropLast
  have hpos : 0 < m.dropLast.length := by omega
  have h0 : (1 :: List.replicate (m.length - 2) (0 : ℤ)).length = m.dropLast.length := by
    simp; omega
  have hst : ∃ s : R, peval x (1 :: List.replicate (m.length - 2) (0 : ℤ)) =
      x ^ 0 + s * peval x (m.dropLast ++ [1]) := by
    refine ⟨0, ?_⟩
    rw [peval_cons, peval_eq_zero_of_forall x (fun a ha => (List.eq_of_mem_replicate ha))]
    simp
  have := genTabAux_spec x m.dropLast hpos n _ 0 h0 hst
  rw [← hm] at this
  refine ⟨this.1, fun t ht => ?_⟩
  rw [this.2 t ht, hdl]

lemma genTab_length (m : List ℤ) (n : ℕ) : (genTab m n).length = n := by
  unfold genTab
  generalize (1 :: List.replicate (m.length - 2) (0 : ℤ)) = v
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [genTabAux, ih]

lemma one_le_maxL1_genTab (m : List ℤ) (n : ℕ) (hn : 0 < n) : 1 ≤ maxL1 (genTab m n) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmem : (1 :: List.replicate (m.length - 2) (0 : ℤ)) ∈ genTab m (n + 1) := by
    simp [genTab, genTabAux]
  have := pl1_le_maxL1 hmem
  simp at this
  omega

end Tables

/-! ## The two ghost reductions -/

/-- `t ⊗ b`: the polynomial `b(g) · t(k)`. -/
def outer (t b : List ℤ) : Q2 := t.map (fun s => psmul s b)

/-- Reduction in `k`: replace `kᶨ` by the table row `T_j` (a polynomial in `k` of low degree). -/
def kred : Q2 → List (List ℤ) → Q2
  | [], _ => []
  | _ :: _, [] => []
  | b :: c, t :: T => qadd (outer t b) (kred c T)

/-- Reduction in `g`: replace `gⁱ` by the table row `U_i`. -/
def gred : List ℤ → List (List ℤ) → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | a :: b, u :: U => padd (psmul a u) (gred b U)

section Reductions

variable {R : Type*} [CommRing R] (x y : R)

lemma qeval_outer (t b : List ℤ) : qeval x y (outer t b) = peval x b * peval y t := by
  induction t with
  | nil => simp [outer]
  | cons s t ih =>
    simp only [outer, List.map_cons, qeval_cons] at ih ⊢
    rw [ih, peval_psmul, peval_cons]; ring

lemma ql1_outer (t b : List ℤ) : ql1 (outer t b) = pl1 t * pl1 b := by
  induction t with
  | nil => simp [outer]
  | cons s t ih =>
    simp only [outer, List.map_cons, ql1_cons] at ih ⊢
    rw [ih, pl1_psmul, pl1_cons]; ring

lemma kred_spec {M : R} :
    ∀ (c : Q2) (T : List (List ℤ)) (j : ℕ), TabOK y M T j → c.length ≤ T.length →
      ∃ s : R, qeval x y (kred c T) = y ^ j * qeval x y c + s * M
  | [], _, _, _, _ => ⟨0, by simp [kred]⟩
  | _ :: _, [], _, _, h => by simp at h
  | b :: c, t :: T, j, ⟨⟨s, hs⟩, hT⟩, h => by
    obtain ⟨s', hs'⟩ := kred_spec c T (j + 1) hT (by simpa using h)
    refine ⟨peval x b * s + s', ?_⟩
    simp only [kred, qeval_qadd, qeval_outer, hs, hs', qeval_cons]; ring

lemma ql1_kred {tK : ℕ} : ∀ (c : Q2) (T : List (List ℤ)), (∀ t ∈ T, pl1 t ≤ tK) →
    ql1 (kred c T) ≤ tK * ql1 c
  | [], _, _ => by simp [kred]
  | _ :: _, [], _ => by simp [kred]
  | b :: c, t :: T, h => by
    simp only [kred]
    have h1 := ql1_qadd (outer t b) (kred c T)
    have h2 := ql1_kred c T (fun t' ht' => h t' (by simp [ht']))
    rw [ql1_outer] at h1
    have h3 : pl1 t * pl1 b ≤ tK * pl1 b := Nat.mul_le_mul_right _ (h t (by simp))
    simp only [ql1_cons]
    nlinarith

lemma length_kred {d : ℕ} : ∀ (c : Q2) (T : List (List ℤ)), (∀ t ∈ T, t.length ≤ d) →
    (kred c T).length ≤ d
  | [], _, _ => by simp [kred]
  | _ :: _, [], _ => by simp [kred]
  | b :: c, t :: T, h => by
    simp only [kred, length_qadd, outer, List.length_map]
    exact max_le (h t (by simp)) (length_kred c T (fun t' ht' => h t' (by simp [ht'])))

lemma ILen_kred {n : ℕ} : ∀ (c : Q2) (T : List (List ℤ)), ILen c n → ILen (kred c T) n
  | [], _, _ => by simp [kred, ILen]
  | _ :: _, [], _ => by simp [kred, ILen]
  | b :: c, t :: T, h => by
    simp only [kred]
    have h1 : ILen (outer t b) n := by
      intro d hd
      simp only [outer, List.mem_map] at hd
      obtain ⟨s, _, rfl⟩ := hd
      rw [length_psmul]; exact h b (by simp)
    have := ILen_qadd h1 (ILen_kred c T (fun e he => h e (by simp [he])))
    simpa using this

lemma gred_spec {M : R} :
    ∀ (b : List ℤ) (U : List (List ℤ)) (j : ℕ), TabOK x M U j → b.length ≤ U.length →
      ∃ s : R, peval x (gred b U) = x ^ j * peval x b + s * M
  | [], _, _, _, _ => ⟨0, by simp [gred]⟩
  | _ :: _, [], _, _, h => by simp at h
  | a :: b, u :: U, j, ⟨⟨s, hs⟩, hU⟩, h => by
    obtain ⟨s', hs'⟩ := gred_spec b U (j + 1) hU (by simpa using h)
    refine ⟨a * s + s', ?_⟩
    simp only [gred, peval_padd, peval_psmul, hs, hs', peval_cons]; ring

lemma pl1_gred {tG : ℕ} : ∀ (b : List ℤ) (U : List (List ℤ)), (∀ u ∈ U, pl1 u ≤ tG) →
    pl1 (gred b U) ≤ tG * pl1 b
  | [], _, _ => by simp [gred]
  | _ :: _, [], _ => by simp [gred]
  | a :: b, u :: U, h => by
    simp only [gred]
    have h1 := pl1_padd (psmul a u) (gred b U)
    have h2 := pl1_gred b U (fun u' hu' => h u' (by simp [hu']))
    rw [pl1_psmul] at h1
    have h3 : a.natAbs * pl1 u ≤ a.natAbs * tG := Nat.mul_le_mul_left _ (h u (by simp))
    simp only [pl1_cons]
    nlinarith

lemma length_gred {d : ℕ} : ∀ (b : List ℤ) (U : List (List ℤ)), (∀ u ∈ U, u.length ≤ d) →
    (gred b U).length ≤ d
  | [], _, _ => by simp [gred]
  | _ :: _, [], _ => by simp [gred]
  | a :: b, u :: U, h => by
    simp only [gred, length_padd, length_psmul]
    exact max_le (h u (by simp)) (length_gred b U (fun u' hu' => h u' (by simp [hu'])))

end Reductions

/-! ## Runtime elements -/

/-- Kernel-friendly evaluation over `ℤ` (core `Int` operations only). -/
def pevalZ (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + x * pevalZ x p

/-- Kernel-friendly two-variable evaluation over `ℤ`. -/
def qevalZ (x y : ℤ) : Q2 → ℤ
  | [] => 0
  | b :: c => pevalZ x b + y * qevalZ x y c

/-- The largest block length. -/
def maxLen (c : Q2) : ℕ := c.foldr (fun b acc => max b.length acc) 0

lemma pevalZ_eq (x : ℤ) (p : List ℤ) : pevalZ x p = peval x p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [pevalZ, ih]

lemma qevalZ_eq (x y : ℤ) (c : Q2) : qevalZ x y c = qeval x y c := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [qevalZ, ih, pevalZ_eq]

lemma ILen_maxLen (c : Q2) : ILen c (maxLen c) := by
  induction c with
  | nil => simp [ILen]
  | cons b c ih =>
    intro d hd
    simp only [maxLen, List.foldr_cons, List.mem_cons] at hd ih ⊢
    rcases hd with rfl | hd
    · exact le_max_left _ _
    · exact (ih d hd).trans (le_max_right _ _)

/-- A runtime element: the packed numerator `P = c(X, Y)` of a ghost polynomial `c`, a denominator, an
`ℓ¹` bound for `c`, and bounds on its numbers of coefficients in `g` (`lg`) and in `k` (`lk`). -/
structure El where
  P : ℤ
  den : ℕ
  nb : ℕ
  lg : ℕ
  lk : ℕ

/-- `e` represents the real number `r`: there is a ghost `c` packed as `e.P` at `(X, Y)`, within the
bounds, with `r = c(g₀, k₀) / e.den`. -/
def Rep (X Y : ℤ) (g0 k0 : ℝ) (e : El) (r : ℝ) : Prop :=
  0 < e.den ∧ ∃ c : Q2, e.P = qeval X Y c ∧ ql1 c ≤ e.nb ∧ c.length ≤ e.lk ∧ ILen c e.lg ∧
    r * e.den = qeval g0 k0 c

namespace El

/-- Sum, over the lcm of the denominators. -/
def add (x y : El) : El :=
  let g := Nat.gcd x.den y.den
  let a := y.den / g
  let b := x.den / g
  ⟨x.P * a + y.P * b, b * y.den, x.nb * a + y.nb * b, max x.lg y.lg, max x.lk y.lk⟩

/-- Product. -/
def mul (x y : El) : El :=
  ⟨x.P * y.P, x.den * y.den, x.nb * y.nb, x.lg + y.lg - 1, x.lk + y.lk - 1⟩

/-- An integer constant. -/
def ofInt (n : ℤ) : El := ⟨n, 1, n.natAbs, 1, 1⟩

/-- A data element `c / d` (a zero denominator is read as `1`). -/
def ofData (X Y : ℤ) (c : Q2) (d : ℕ) : El := ⟨qevalZ X Y c, max d 1, ql1 c, maxLen c, c.length⟩

end El

/-- The real number a data element `c / d` stands for. -/
noncomputable def realVal (g0 k0 : ℝ) (c : Q2) (d : ℕ) : ℝ := qeval g0 k0 c / (max d 1 : ℕ)

/-- Finite sums `f 0 + ⋯ + f (n-1)` over an abstract addition. -/
def sumF {α : Type*} (add : α → α → α) (z : α) (f : ℕ → α) : ℕ → α
  | 0 => z
  | n + 1 => add (sumF add z f n) (f n)

section RepLemmas

variable {X Y : ℤ} {g0 k0 : ℝ}

lemma rep_ofData (c : Q2) (d : ℕ) : Rep X Y g0 k0 (El.ofData X Y c d) (realVal g0 k0 c d) := by
  refine ⟨by simp [El.ofData], c, qevalZ_eq X Y c, le_rfl, le_rfl, ILen_maxLen c, ?_⟩
  have : ((max d 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [El.ofData, realVal]
  field_simp

lemma rep_ofInt (n : ℤ) : Rep X Y g0 k0 (El.ofInt n) n := by
  refine ⟨by simp [El.ofInt], [[n]], by simp [El.ofInt], by simp [El.ofInt, ql1, pl1],
    by simp [El.ofInt], by simp [El.ofInt, ILen], by simp [El.ofInt]⟩

lemma rep_add {x y : El} {r s : ℝ} (hx : Rep X Y g0 k0 x r) (hy : Rep X Y g0 k0 y s) :
    Rep X Y g0 k0 (x.add y) (r + s) := by
  obtain ⟨hxd, cx, hxP, hxn, hxl, hxi, hxr⟩ := hx
  obtain ⟨hyd, cy, hyP, hyn, hyl, hyi, hyr⟩ := hy
  set g := Nat.gcd x.den y.den with hg
  have hgx : g ∣ x.den := Nat.gcd_dvd_left _ _
  have hgy : g ∣ y.den := Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hxd
  obtain ⟨b, hb⟩ := hgx
  obtain ⟨a, ha⟩ := hgy
  have hbdiv : x.den / g = b := by rw [hb, Nat.mul_div_cancel_left _ hg0]
  have hadiv : y.den / g = a := by rw [ha, Nat.mul_div_cancel_left _ hg0]
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; rw [hb, mul_zero] at hxd; exact lt_irrefl 0 hxd)
  refine ⟨?_, qadd (qsmul (a : ℤ) cx) (qsmul (b : ℤ) cy), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [El.add, ← hg, hbdiv]; exact Nat.mul_pos hb0 hyd
  · simp only [El.add, ← hg, hadiv, hbdiv, qeval_qadd, qeval_qsmul, hxP, hyP, Int.cast_id]
    ring
  · simp only [El.add, ← hg, hadiv, hbdiv]
    calc ql1 (qadd (qsmul (a : ℤ) cx) (qsmul (b : ℤ) cy))
        ≤ ql1 (qsmul (a : ℤ) cx) + ql1 (qsmul (b : ℤ) cy) := ql1_qadd _ _
      _ = a * ql1 cx + b * ql1 cy := by rw [ql1_qsmul, ql1_qsmul]; simp
      _ ≤ x.nb * a + y.nb * b := by nlinarith
  · simp only [El.add, length_qadd, qsmul, List.length_map]
    exact max_le_max hxl hyl
  · exact ILen_qadd (ILen_qsmul _ hxi) (ILen_qsmul _ hyi)
  · simp only [El.add, ← hg, hbdiv, qeval_qadd, qeval_qsmul]
    have hxd' : (x.den : ℝ) = g * b := by rw [hb]; push_cast; ring
    have hyd' : (y.den : ℝ) = g * a := by rw [ha]; push_cast; ring
    rw [hxd'] at hxr; rw [hyd'] at hyr
    push_cast
    rw [hyd', ← hxr, ← hyr]; ring

lemma rep_mul {x y : El} {r s : ℝ} (hx : Rep X Y g0 k0 x r) (hy : Rep X Y g0 k0 y s) :
    Rep X Y g0 k0 (x.mul y) (r * s) := by
  obtain ⟨hxd, cx, hxP, hxn, hxl, hxi, hxr⟩ := hx
  obtain ⟨hyd, cy, hyP, hyn, hyl, hyi, hyr⟩ := hy
  refine ⟨Nat.mul_pos hxd hyd, qmul cx cy, ?_, ?_, ?_, ILen_qmul hxi hyi, ?_⟩
  · simp [El.mul, qeval_qmul, hxP, hyP]
  · exact (ql1_qmul cx cy).trans (Nat.mul_le_mul hxn hyn)
  · have := length_qmul_le cx cy
    simp only [El.mul]; omega
  · simp only [El.mul, qeval_qmul]; push_cast
    rw [← hxr, ← hyr]; ring

lemma rep_sumF {f : ℕ → El} {v : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Rep X Y g0 k0 (f i) (v i)) :
    Rep X Y g0 k0 (sumF El.add (El.ofInt 0) f n) (∑ i ∈ Finset.range n, v i) := by
  induction n with
  | zero => simpa [sumF] using (rep_ofInt (X := X) (Y := Y) (g0 := g0) (k0 := k0) 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact rep_add (ih fun i hi => h i (by omega)) (h n (by omega))

end RepLemmas

/-! ## The zero test -/

/-- The zero test for a runtime element (see the module docstring). `mI`, `mO` are the monic moduli in
`g` and in `k`, low → high; `NT`, `NU` are the sizes of the reduction tables in `k` and in `g`. -/
def check (X : ℤ) (S : ℕ) (mI mO : List ℤ) (NT NU : ℕ) (e : El) : Bool :=
  let Y := X ^ S
  let tK := maxL1 (genTab mO NT)
  let tG := maxL1 (genTab mI NU)
  decide (0 < NT) && decide (0 < NU) && decide (e.lk ≤ NT) && decide (e.lg ≤ NU) &&
    decide (e.lg ≤ S) &&
    decide (2 * ((tK * tG * e.nb : ℕ) : ℤ) + ((pl1 mO.dropLast + pl1 mI.dropLast : ℕ) : ℤ) < X) &&
    (digits Y (mO.length - 1) (bmodI e.P (pevalZ Y mO))).all (fun B => bmodI B (pevalZ X mI) == 0)

/-- `check` with its constants passed in (so that a kernel run can supply them as literals). -/
def checkWith (X Y MO MI : ℤ) (dO tK tG l1 NT NU S : ℕ) (e : El) : Bool :=
  decide (e.lk ≤ NT) && decide (e.lg ≤ NU) && decide (e.lg ≤ S) &&
    decide (2 * ((tK * tG * e.nb : ℕ) : ℤ) + (l1 : ℤ) < X) &&
    (digits Y dO (bmodI e.P MO)).all (fun B => bmodI B MI == 0)

lemma check_eq_checkWith (X : ℤ) (S : ℕ) (mI mO : List ℤ) {NT NU : ℕ} (hNT : 0 < NT)
    (hNU : 0 < NU) (e : El) :
    check X S mI mO NT NU e =
      checkWith X (X ^ S) (pevalZ (X ^ S) mO) (pevalZ X mI) (mO.length - 1)
        (maxL1 (genTab mO NT)) (maxL1 (genTab mI NU)) (pl1 mO.dropLast + pl1 mI.dropLast) NT NU S e := by
  simp [check, checkWith, hNT, hNU, Bool.and_assoc]

section Soundness

lemma qeval_eq_zero_of_blocks {R : Type*} [CommRing R] (x y : R) {c : Q2}
    (h : ∀ b ∈ c, peval x b = 0) : qeval x y c = 0 := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    simp only [qeval_cons, h b (by simp), ih (fun b' hb' => h b' (by simp [hb']))]; ring

lemma pl1_map_peval_le {X : ℤ} (hX : 1 ≤ X) (c : Q2) (n : ℕ) (h : ILen c (n + 1)) :
    (pl1 (c.map (peval X)) : ℤ) ≤ ql1 c * X ^ n := by
  induction c with
  | nil => simp
  | cons b c ih =>
    simp only [List.map_cons, pl1_cons, ql1_cons]
    have h1 := abs_peval_le hX b n (h b (by simp))
    have h2 := ih (fun b' hb' => h b' (by simp [hb']))
    push_cast
    linarith

lemma two_abs_lt_peval_monic {Y : ℤ} (hY : 1 ≤ Y) (mlow : List ℤ) (hd : 1 ≤ mlow.length)
    {v Bd : ℤ} (hv : |v| ≤ Bd * Y ^ (mlow.length - 1)) (hB : 2 * Bd + pl1 mlow < Y) :
    2 * |v| < peval Y (mlow ++ [1]) := by
  rw [peval_append]
  have h1 := abs_peval_le hY mlow (mlow.length - 1) (by omega)
  have hZ : 0 < Y ^ (mlow.length - 1) := by positivity
  have hpow : Y ^ mlow.length = Y * Y ^ (mlow.length - 1) := by
    rw [← pow_succ']; congr 1; omega
  simp only [peval_cons, Int.cast_one, peval_nil, mul_zero, add_zero, mul_one, hpow]
  have h2 := (abs_le.mp h1).1
  have h3 := mul_pos (show (0 : ℤ) < Y - pl1 mlow - 2 * Bd by linarith) hZ
  linarith [h3, h2, hv]

lemma modEq_add_mul_self (a s M : ℤ) : a ≡ a + s * M [ZMOD M] := by
  unfold Int.ModEq; rw [Int.add_mul_emod_self_right]

/-- The inner step: a block `b` whose balanced remainder modulo `m_I(X)` is `0`, and which is small,
vanishes at every root `g₀` of `m_I`. -/
lemma inner_step {X : ℤ} (hX1 : 1 ≤ X) {mI : List ℤ} (hmI : mI = mI.dropLast ++ [1])
    (hmI2 : 2 ≤ mI.length) {NU : ℕ} {g0 : ℝ} (hg : peval g0 mI = 0) {b : List ℤ}
    (hbU : b.length ≤ NU) {A : ℕ} (hp : maxL1 (genTab mI NU) * pl1 b ≤ A)
    (hA : 2 * (A : ℤ) + pl1 mI.dropLast < X) (hz : bmodI (peval X b) (pevalZ X mI) = 0) :
    peval g0 b = 0 := by
  have hUZ := genTab_spec (R := ℤ) X mI hmI hmI2 NU
  have hUR := genTab_spec (R := ℝ) g0 mI hmI hmI2 NU
  have hUlen : b.length ≤ (genTab mI NU).length := by rw [genTab_length]; exact hbU
  obtain ⟨tZ, htZ⟩ := gred_spec (R := ℤ) X b (genTab mI NU) 0 hUZ.1 hUlen
  obtain ⟨tR, htR⟩ := gred_spec (R := ℝ) g0 b (genTab mI NU) 0 hUR.1 hUlen
  rw [hg, mul_zero, add_zero, pow_zero, one_mul] at htR
  rw [pow_zero, one_mul] at htZ
  have hp2 : pl1 (gred b (genTab mI NU)) ≤ A :=
    (pl1_gred b _ (fun u hu => pl1_le_maxL1 hu)).trans hp
  have hp2' : (pl1 (gred b (genTab mI NU)) : ℤ) ≤ A := by exact_mod_cast hp2
  have hr2len : (gred b (genTab mI NU)).length ≤ mI.length - 1 :=
    length_gred b _ (fun u hu => (hUZ.2 u hu).le)
  have hdl : mI.dropLast.length = mI.length - 1 := List.length_dropLast
  have hMI : 2 * |peval X (gred b (genTab mI NU))| < peval X mI := by
    have hm' : peval X mI = peval X (mI.dropLast ++ [1]) := congrArg (peval X) hmI
    rw [hm']
    refine two_abs_lt_peval_monic hX1 mI.dropLast (by omega) (Bd := (A : ℤ)) ?_ hA
    have h1 := abs_peval_le hX1 (gred b (genTab mI NU)) (mI.dropLast.length - 1) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hp2' (by positivity))
  have hMIpos : 0 < peval X mI := lt_of_le_of_lt (by positivity) hMI
  have hbm2 : bmodI (peval X b) (pevalZ X mI) = peval X (gred b (genTab mI NU)) := by
    rw [pevalZ_eq]
    refine bmodI_eq hMIpos ?_ hMI
    rw [htZ]; exact modEq_add_mul_self _ _ _
  rw [hbm2] at hz
  have hall := eq_zero_of_peval_eq_zero (by omega) _ hz (by
    have : (0 : ℤ) ≤ pl1 mI.dropLast := by positivity
    linarith)
  rw [← htR]
  exact peval_eq_zero_of_forall g0 hall

/-- The outer step: the balanced remainder of `P = c(X, Y)` modulo `m_O(Y)` is the packed value of the
`k`-reduction of `c`, and its balanced base-`Y` digits are the packed blocks of that reduction. -/
lemma outer_step {X : ℤ} (hX1 : 1 ≤ X) {S : ℕ} {mO : List ℤ} (hmO : mO = mO.dropLast ++ [1])
    (hmO2 : 2 ≤ mO.length) {NT : ℕ} {c : Q2} {nb n : ℕ} (hnb : ql1 c ≤ nb)
    (hlen : c.length ≤ NT) (hIL : ILen c (n + 1)) (hS : n + 1 ≤ S)
    (hA : 2 * ((maxL1 (genTab mO NT) * nb : ℕ) : ℤ) + pl1 mO.dropLast < X) :
    bmodI (qeval X (X ^ S) c) (pevalZ (X ^ S) mO) = qeval X (X ^ S) (kred c (genTab mO NT)) ∧
      digits (X ^ S) (mO.length - 1) (qeval X (X ^ S) (kred c (genTab mO NT))) =
        (kred c (genTab mO NT)).map (peval X) ++
          List.replicate (mO.length - 1 - ((kred c (genTab mO NT)).map (peval X)).length) 0 := by
  set T := genTab mO NT
  set tK := maxL1 T
  set Y := X ^ S with hYdef
  set r1 := kred c T
  have hTZ := genTab_spec (R := ℤ) Y mO hmO hmO2 NT
  have hTlen : c.length ≤ T.length := by rw [genTab_length]; exact hlen
  obtain ⟨sZ, hsZ⟩ := kred_spec (R := ℤ) X Y c T 0 hTZ.1 hTlen
  rw [pow_zero, one_mul] at hsZ
  have hq1 : ql1 r1 ≤ tK * nb :=
    (ql1_kred c T (fun t ht => pl1_le_maxL1 ht)).trans (Nat.mul_le_mul_left _ hnb)
  have hq1' : (ql1 r1 : ℤ) ≤ tK * nb := by exact_mod_cast hq1
  have hr1len : r1.length ≤ mO.length - 1 := length_kred c T (fun t ht => (hTZ.2 t ht).le)
  have hr1IL : ILen r1 (n + 1) := ILen_kred c T hIL
  have hXn : (1 : ℤ) ≤ X ^ n := one_le_pow₀ hX1
  have hYge : X * X ^ n ≤ Y := by
    rw [hYdef, ← pow_succ']; exact pow_le_pow_right₀ hX1 hS
  have hY1 : 1 ≤ Y := le_trans (by nlinarith) hYge
  have hl0 : (0 : ℤ) ≤ pl1 mO.dropLast := by positivity
  have h2K : 2 * ((tK * nb : ℕ) : ℤ) < X := by linarith
  -- each block is small
  have hblk : ∀ b ∈ r1, 2 * |peval X b| < Y := by
    intro b hb
    have h1 := abs_peval_le hX1 b n (hr1IL b hb)
    have h2 : (pl1 b : ℤ) ≤ tK * nb := by exact_mod_cast (pl1_le_ql1 hb).trans hq1
    have h3 : 2 * |peval X b| ≤ 2 * ((tK * nb : ℕ) : ℤ) * X ^ n := by
      push_cast; nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℤ) ≤ X ^ n)]
    have h4 : 2 * ((tK * nb : ℕ) : ℤ) * X ^ n < X * X ^ n :=
      mul_lt_mul_of_pos_right h2K (by positivity)
    linarith
  -- the outer remainder
  have hdl : mO.dropLast.length = mO.length - 1 := List.length_dropLast
  have hMO : 2 * |qeval X Y r1| < peval Y mO := by
    have hm' : peval Y mO = peval Y (mO.dropLast ++ [1]) := congrArg (peval Y) hmO
    rw [hm']
    refine two_abs_lt_peval_monic hY1 mO.dropLast (by omega) (Bd := (tK * nb : ℤ) * X ^ n) ?_ ?_
    · rw [qeval_eq_peval_map, hdl]
      have h1 := abs_peval_le hY1 (r1.map (peval X)) (mO.length - 1 - 1) (by simp; omega)
      have h2 := pl1_map_peval_le hX1 r1 n hr1IL
      have hY0 : (0 : ℤ) ≤ Y ^ (mO.length - 1 - 1) := by positivity
      calc |peval Y (r1.map (peval X))|
          ≤ (pl1 (r1.map (peval X)) : ℤ) * Y ^ (mO.length - 1 - 1) := h1
        _ ≤ (ql1 r1 * X ^ n) * Y ^ (mO.length - 1 - 1) := mul_le_mul_of_nonneg_right h2 hY0
        _ ≤ ((tK * nb : ℤ) * X ^ n) * Y ^ (mO.length - 1 - 1) := by
            apply mul_le_mul_of_nonneg_right _ hY0
            exact mul_le_mul_of_nonneg_right hq1' (by positivity)
    · have h5 : (2 * ((tK * nb : ℕ) : ℤ) + pl1 mO.dropLast) * X ^ n < X * X ^ n :=
        mul_lt_mul_of_pos_right hA (by positivity)
      have h6 : (pl1 mO.dropLast : ℤ) ≤ pl1 mO.dropLast * X ^ n := le_mul_of_one_le_right hl0 hXn
      push_cast at h5 ⊢
      nlinarith
  have hMOpos : 0 < peval Y mO := lt_of_le_of_lt (by positivity) hMO
  refine ⟨?_, ?_⟩
  · rw [pevalZ_eq]
    refine bmodI_eq hMOpos ?_ hMO
    rw [hsZ]; exact modEq_add_mul_self _ _ _
  · rw [qeval_eq_peval_map]
    refine digits_peval (by linarith) _ _ (by simpa using hr1len) ?_
    intro B hB
    simp only [List.mem_map] at hB
    obtain ⟨b, hb, rfl⟩ := hB
    exact hblk b hb

theorem check_sound {X : ℤ} {S : ℕ} {mI mO : List ℤ} {NT NU : ℕ}
    (hmI : mI = mI.dropLast ++ [1]) (hmI2 : 2 ≤ mI.length)
    (hmO : mO = mO.dropLast ++ [1]) (hmO2 : 2 ≤ mO.length)
    {g0 k0 : ℝ} (hg : peval g0 mI = 0) (hk : peval k0 mO = 0)
    {e : El} {r : ℝ} (hrep : Rep X (X ^ S) g0 k0 e r) (hc : check X S mI mO NT NU e = true) :
    r = 0 := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hNT, hNU⟩, hlk⟩, hlgU⟩, hlgS⟩, hbound⟩, hdig⟩ := hc
  obtain ⟨hden, c, hP, hnb, hlen, hIL, hr⟩ := hrep
  have htK : 1 ≤ maxL1 (genTab mO NT) := one_le_maxL1_genTab mO NT hNT
  have htG : 1 ≤ maxL1 (genTab mI NU) := one_le_maxL1_genTab mI NU hNU
  have hl0 : (0 : ℤ) ≤ pl1 mO.dropLast := by positivity
  have hl1 : (0 : ℤ) ≤ pl1 mI.dropLast := by positivity
  have hX1 : 1 ≤ X := by
    have : (0 : ℤ) ≤ 2 * ((maxL1 (genTab mO NT) * maxL1 (genTab mI NU) * e.nb : ℕ) : ℤ) := by
      positivity
    push_cast at hbound this; linarith
  have hden' : (e.den : ℝ) ≠ 0 := by positivity
  suffices hcz : qeval g0 k0 c = 0 by
    rw [hcz] at hr
    exact (mul_eq_zero.mp hr).resolve_right hden'
  rcases Nat.eq_zero_or_pos e.lg with hlg0 | hlg
  · refine qeval_eq_zero_of_blocks g0 k0 (fun b hb => ?_)
    have := hIL b hb
    rw [hlg0, Nat.le_zero, List.length_eq_zero_iff] at this
    simp [this]
  obtain ⟨n, hn⟩ : ∃ n, e.lg = n + 1 := ⟨e.lg - 1, by omega⟩
  rw [hn] at hIL hlgS hlgU
  -- numeric consequences of the bound
  set tK := maxL1 (genTab mO NT)
  set tG := maxL1 (genTab mI NU)
  have hKA : tK * e.nb ≤ tK * tG * e.nb :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right tK htG)
  have hKA' : ((tK * e.nb : ℕ) : ℤ) ≤ ((tK * tG * e.nb : ℕ) : ℤ) := by exact_mod_cast hKA
  have hAO : 2 * ((tK * e.nb : ℕ) : ℤ) + pl1 mO.dropLast < X := by push_cast at hbound hKA' ⊢; linarith
  have hAI : 2 * ((tK * tG * e.nb : ℕ) : ℤ) + pl1 mI.dropLast < X := by
    push_cast at hbound ⊢; linarith
  obtain ⟨hbm, hdigits⟩ := outer_step hX1 hmO hmO2 hnb (hlen.trans hlk) hIL hlgS hAO
  rw [hP, hbm, hdigits] at hdig
  have hTR := genTab_spec (R := ℝ) k0 mO hmO hmO2 NT
  have hTlen : c.length ≤ (genTab mO NT).length := by rw [genTab_length]; exact hlen.trans hlk
  obtain ⟨sR, hsR⟩ := kred_spec (R := ℝ) g0 k0 c (genTab mO NT) 0 hTR.1 hTlen
  rw [hk, mul_zero, add_zero, pow_zero, one_mul] at hsR
  rw [← hsR]
  refine qeval_eq_zero_of_blocks g0 k0 (fun b hb => ?_)
  have hq1 : ql1 (kred c (genTab mO NT)) ≤ tK * e.nb :=
    (ql1_kred c _ (fun t ht => pl1_le_maxL1 ht)).trans (Nat.mul_le_mul_left _ hnb)
  have hbl := ILen_kred c (genTab mO NT) hIL b hb
  refine inner_step hX1 hmI hmI2 hg (NU := NU) (by omega) (A := tK * tG * e.nb) ?_ hAI
    (hdig _ (List.mem_append_left _ (List.mem_map_of_mem hb)))
  have := (pl1_le_ql1 hb).trans hq1
  calc tG * pl1 b ≤ tG * (tK * e.nb) := Nat.mul_le_mul_left _ this
    _ = tK * tG * e.nb := by ring

end Soundness

end Philos.MAIS.O62.PackedPoly
