/-
# MAIS-O62 at `p = 7`: the 343 + 8 identities as kernel computations

Each equation `(a, b, c)` of the width-12 fit becomes one runtime element of
`Philos.MAIS.O62.PackedPoly`, built from the certificate data of `Philos.MAIS.O62Width12Data` by sums and
products. With `Lᵣ = Xᵣ(a) + Yᵣ(b)`, it represents

  `∑ⱼ Vⱼ(c) (xⱼ(a) + yⱼ(b))²  +  ∑ᵢ Wᵢ(c) Mᵢ  −  [a + b ≡ c]`,
  `Mᵢ = ∑ᵣ Lᵣ I_(i+r)`,  `I_m = ∑ₛ Lₛ E_(m+s)`.

The middle sum is the quintet's contribution once `E_k` is known to be `∑ⱼ tⱼᵏ / ∏_(i≠j) (tⱼ - tᵢ)` over the
five roots `tⱼ` of the quintic. The elements `eqE k` encode the recurrence `E_k + ∑ᵢ qᵢ E_(k-5+i) = 0`
(`5 ≤ k ≤ 12`) that pins this down.

**Evaluation order.** The kernel reduces lazily, and it caches a reduced subterm only while the very same
term object comes back; a term rebuilt by substitution is reduced again. So the data tables and the lists
shared by the seven equations of one `(a, b)` are bound once with `have` (`checkA`, `checkB`): every use is
then the same object, and each data element is packed only once per kernel check.
-/
import Mathlib
import Philos.MAIS.O62.PackedPoly
import Philos.MAIS.O62Width12Data

namespace Philos.MAIS.O62Width12Formula

open Philos.MAIS.O62.PackedPoly Philos.MAIS.O62Width12Data

/-! ## Data as runtime elements -/

/-- The packed runtime element of a data entry. -/
def el (d : Q2 × ℕ) : El := El.ofData XP YP d.1 d.2

/-- Entry `i` of a list of runtime elements (`0` out of range). -/
def gE (l : List El) (i : ℕ) : El := l.getD i (El.ofInt 0)

/-- Entry `[i][j]` of a table of runtime elements. -/
def gEE (l : List (List El)) (i j : ℕ) : El := gE (l.getD i []) j

/-- A data table as runtime elements. -/
def elT (T : List (List (Q2 × ℕ))) : List (List El) := T.map (fun r => r.map el)

/-! ## The equations -/

/-- `[a + b ≡ c (mod 7)]`. -/
def delta (a b c : ℕ) : ℤ := if (a + b) % 7 = c then 1 else 0

/-- `Lᵣ = Xᵣ(a) + Yᵣ(b)`, `r < 5`. -/
def Llist (X Y : List (List El)) (a b : ℕ) : List El :=
  (List.range 5).map (fun r => (gEE X a r).add (gEE Y b r))

/-- `I_m = ∑ₛ Lₛ E_(m+s)`, `m < 9`. -/
def Ilist (L E : List El) : List El :=
  (List.range 9).map (fun m => sumF El.add (El.ofInt 0) (fun s => (gE L s).mul (gE E (m + s))) 5)

/-- `Mᵢ = ∑ᵣ Lᵣ I_(i+r)`, `i < 5`. -/
def Mlist (L I : List El) : List El :=
  (List.range 5).map (fun i => sumF El.add (El.ofInt 0) (fun r => (gE L r).mul (gE I (i + r))) 5)

/-- The explicit units' squares `(xⱼ(a) + yⱼ(b))²`, `j < 7`. -/
def Sqlist (x y : List (List El)) (a b : ℕ) : List El :=
  (List.range 7).map (fun j => ((gEE x j a).add (gEE y j b)).mul ((gEE x j a).add (gEE y j b)))

/-- Equation `(a, b, c)` from the shared lists. -/
def eqC (V W : List (List El)) (Sq M : List El) (a b c : ℕ) : El :=
  ((sumF El.add (El.ofInt 0) (fun j => (gEE V j c).mul (gE Sq j)) 7).add
    (sumF El.add (El.ofInt 0) (fun i => (gEE W c i).mul (gE M i)) 5)).add (El.ofInt (-delta a b c))

/-- The zero test with this certificate's parameters, constants as literals (`chk_eq`). -/
def chk (e : El) : Bool := checkWith XP YP (pevalZ YP pK) (pevalZ XP mG) 7 TK TG L1 NT NU SP e

lemma YP_eq : YP = XP ^ SP := by decide +kernel

lemma TK_eq : TK = maxL1 (genTab pK NT) := by decide +kernel

lemma TG_eq : TG = maxL1 (genTab mG NU) := by decide +kernel

lemma L1_eq : L1 = pl1 pK.dropLast + pl1 mG.dropLast := by decide +kernel

lemma chk_eq (e : El) : chk e = check XP SP mG pK NT NU e := by
  rw [check_eq_checkWith XP SP mG pK (by decide) (by decide) e, chk, ← YP_eq, ← TK_eq, ← TG_eq,
    ← L1_eq]
  rfl

/-- All seven equations `(a, b, c)`, `c < 7`, from the shared lists for `(a, b)`. -/
def checkB (V W x y X Y : List (List El)) (E : List El) (a b : ℕ) : Bool :=
  have L := Llist X Y a b
  have I := Ilist L E
  have M := Mlist L I
  have Sq := Sqlist x y a b
  (List.range 7).all fun c => chk (eqC V W Sq M a b c)

/-- All 49 equations with first input `a`. -/
def checkA (a : ℕ) : Bool :=
  have V := elT exV
  have W := elT qW
  have x := elT exx
  have y := elT exy
  have X := elT qX
  have Y := elT qY
  have E := qE.map el
  (List.range 7).all fun b => checkB V W x y X Y E a b

/-- The recurrence for `E_k`, `5 ≤ k ≤ 12`, as a runtime element that must vanish. -/
def eqE (q E : List El) (k : ℕ) : El :=
  (gE E k).add (sumF El.add (El.ofInt 0) (fun i => (gE q i).mul (gE E (k - 5 + i))) 5)

/-- All eight recurrence checks. -/
def checkE : Bool :=
  have q := qq.map el
  have E := qE.map el
  (List.range 8).all fun i => chk (eqE q E (i + 5))

end Philos.MAIS.O62Width12Formula
