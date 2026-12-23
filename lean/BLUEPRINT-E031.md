# E031 blueprint: the pure-left width bound in Lean, and forced mixing when 5 or 7 divides p

Step 0's paper work for lab experiment E031, written on 2026-12-22 before any proof and kept as it was used, apart from this note and one path. The proving agents of step 1 worked from this file and [AGENTS.md](AGENTS.md). The statements below were frozen before proving; the proved versions are in `O62Width/Pure/` and say the same. Paths under `.proof-cache/ext/` are the lab's read-only copies of others' repositories and are not in this release.

## Route

**Route 1: formalize E006 `PROOF.md` directly.** Every lemma below has a paper proof; the runner re-derived each step on 2026-12-22, composite p included (notes marked *check*). Route 2 (Theorem A's `core` with a cycle-rank lemma) is not taken: its one new lemma, one extra unit of rank E for each doubling cycle of saving singletons, has no paper proof, and critic note P3 shows E006 does not imply it. Step 0's rule then says route 1.

## Statements (new module `O62Width/Pure.lean`)

Fixed now; unchanged once proving starts (`AGENTS.md`). `F`, `IsExactFitP` and `savings` are the published ones (see *Reuse* below for their files).

```lean
/-- A table is pure: a constant plus one cosine-sine pair. -/
def PureTable (p : ℕ) (f : ZMod p → ℝ) : Prop :=
  ∃ k : ZMod p, ∀ t : ZMod p, t ≠ 0 → t ≠ k → t ≠ -k → F f t = 0

/-- A unit is active: its readout column is not zero. `V` has `IsExactFitP`'s type
(`ZMod p`, not `Fin p`: for a variable `p` they differ; critic note P15). -/
def Active {p H : ℕ} (V : ZMod p → Fin H → ℝ) (j : Fin H) : Prop := ∃ c, V c j ≠ 0

/-- H1. -/
theorem pure_width (hp : 3 ≤ p) (hodd : Odd p) (hfit : IsExactFitP p H x y V)
    (hpure : ∀ j, Active V j → PureTable p (x j)) :
    2 * p - 1 - (if 3 ∣ p then 1 else 0) ≤ H

/-- H2b. Witnesses may be different units. -/
theorem mixed_both_sides (hp : 3 ≤ p) (hodd : Odd p) (h57 : 5 ∣ p ∨ 7 ∣ p)
    (hfit : IsExactFitP p H x y V) (hH : H ≤ 2 * p - 1 - savings p) :
    (∃ j, Active V j ∧ ¬ PureTable p (x j)) ∧ (∃ j, Active V j ∧ ¬ PureTable p (y j))

theorem mixed_of_minimal (hp : 3 ≤ p) (hodd : Odd p) (h57 : 5 ∣ p ∨ 7 ∣ p)
    (hfit : IsExactFitP p H x y V)
    (hmin : ∀ H' (x' y' : Fin H' → ZMod p → ℝ) V', IsExactFitP p H' x' y' V' → H ≤ H') :
    (∃ j, Active V j ∧ ¬ PureTable p (x j)) ∧ (∃ j, Active V j ∧ ¬ PureTable p (y j))

/-- H4. The pure-left units alone fit under no readout; likewise on the right.
A unit is removed by zeroing its readout column, which leaves the network's output unchanged
term by term, so no reindexing lemma is needed. -/
theorem mixed_indispensable (hp : 3 ≤ p) (hodd : Odd p) (h57 : 5 ∣ p ∨ 7 ∣ p)
    (hH : H ≤ 2 * p - 1 - savings p) (x y : Fin H → ZMod p → ℝ) :
    (∀ W : ZMod p → Fin H → ℝ, (∀ c j, ¬ PureTable p (x j) → W c j = 0) → ¬ IsExactFitP p H x y W) ∧
    (∀ W : ZMod p → Fin H → ℝ, (∀ c j, ¬ PureTable p (y j) → W c j = 0) → ¬ IsExactFitP p H x y W)

/-- Audit: the predicate is satisfiable on a real fit. -/
theorem pure_satisfiable : ∃ H x y V, IsExactFitP 5 H x y V ∧ ∀ j, PureTable 5 (x j) ∧ PureTable 5 (y j)
```

`IsExactFitP p H x y V` is Owen's (`Owen/Philos/MAIS/O62LowerBound.lean:21`): `x y : Fin H → ZMod p → ℝ`, `V : ZMod p → Fin H → ℝ`, and `∀ a b c, ∑ j, V c j * (x j a + y j b)^2 = if a + b = c then 1 else 0`. `F` is Owen's Fourier transform (same file, line 51), so `PureTable` says the same as Seinari's `FitTools.PureAt` does for one table. H4 no longer needs the fit `(x, y, V)` at all: it is a statement about every readout on the given tables. It is still read only for p with 5 or 7 dividing it, and it applies in particular to the tables of any exact fit of that width. Have a second reader restate all five statements in words before any proof (`extra:statement_audit`). The audit also checks that the `V` in `hpure`'s `Active` is the `V` of `hfit` (P15), and that `Active` typechecks against `IsExactFitP`'s `V : ZMod p → Fin H → ℝ`.

## The corollaries (paper)

- **C1 (savings).** If 5 ∣ p or 7 ∣ p then savings(p) ≥ [3∣p] + 1. This is immediate from `O62Width.savings` (`Upper.lean:29`), which is `[3∣p] + [5∣p] + [7∣p]`. It is the only arithmetic fact about `savings` that the corollaries use.
- **H2b from H1.** H ≤ 2p−1−savings(p) < 2p−1−[3∣p], so by H1's contrapositive some active unit has an impure left table. Swap x and y: `IsExactFitP` is preserved because a+b = b+a, and `Active` does not mention the tables, so the same argument gives the right side.
- **`mixed_of_minimal`.** `width_upper` gives a fit of width 2p−1−savings(p); minimality gives H ≤ that; apply H2b.
- **H4 from H1.** Let W vanish on the column of every unit whose left table is mixed. Then every unit active for W has a pure left table, and H < 2p−1−[3∣p]. If (x, y, W) were exact, H1 would be contradicted. The right side follows by the swap. Zeroing a column is the same as deleting the unit, since that unit's term is then 0 for every input.
- **O6 reading (no hypothesis; director, 2026-12-22).** O6-single-frequency ⇒ left-pure; an O6-inactive unit with a nonzero readout column has x_j + y_j ≡ 0 on all pairs, so x_j is constant, hence pure. So H1 also bounds every exact fit whose O6-active units are all single-frequency.

## H1: lemma plan (route 1)

**Notation.** p = 2m+1. Pairs are `b : Fin m`, with frequency `fr b = b+1` (Owen, `O62LowerBound.lean:79`); σ is Theorem A's doubling permutation `O62Width.sigma` (`Core.lean:123`). A is the set of active units. All vectors live in `Fin H → ℝ` or `Fin H → ℂ`, and a block is a `Finset`, as in E007's `Block.rows` design (`SideRank.lean:32`), so no subtype or reindexing is ever needed. V acts as a real linear map `(Fin H → ℝ) → (ZMod p → ℝ)`, and on complex vectors through their real and imaginary parts. For a block B_b and j ∈ B_b, write Z_j = F(x j)(fr b), W_j = F(y j)(fr b) and T_j = F(x j)(0) + F(y j)(0) (real). Then K_b = ker V ⊓ rows B_b, c_b = finrank K_b, L_b = V(rows B_b), S_b = span_ℝ{Re Z², Im Z²} ⊆ rows B_b, D_b = V(S_b), and P_b = span{Re, Im of c ↦ ch(−fr b·c)}.

Each lemma comes with its source and what it reuses. *Check* marks a step the runner re-derived on 2026-12-22 for composite p.

| # | Lemma | Paper proof | Reuse |
|---|---|---|---|
| L1 | `fit_swap`: `IsExactFitP p H x y V → IsExactFitP p H y x V` | a+b = b+a | **Copy** Seinari's 4-line proof (`.proof-cache/ext/seinari/MAIS/O62/LowerBound.lean:974`). It can't be imported, because of a namespace clash and the build graph. |
| L2 | `pure_assign`: there is a κ : A → Fin m with F(x j) t = 0 for t ∉ {0, ±fr(κ j)}. A constant table, PureTable's k = 0, goes to any pair. | `exists_fr` | `exists_fr`, `fr_inj`, `fr_ne_neg`, `fr_add_ne_zero` (Owen :102, :87, :98, :93) |
| L3 | `readout_onto`: V is onto, so #A = p + finrank (ker V ⊓ rows A). | For each output s, the input pair (s, 0) gives the basis vector e_s. Inactive columns are zero, so V = V ∘ (projection onto rows A). **This replaces deleting the inactive units** (step 0's go rule, P3): nothing is deleted. | Mathlib rank-nullity (`LinearMap.finrank_range_add_finrank_ker`) |
| L4 | `block_eq1` (E006 eq. 1): Σ_{B_b} V c j·Z_j W_j = (p/2)·ch(−fr b·c) and Σ_{B_b} V c j·Z_j·conj W_j = 0. Hence the real and imaginary parts of V(ZW) span P_b (dim 2), ZW̄ ≠ 0, c_b ≥ 1, and every block is nonempty. | Apply `fit_F1` at (fr b, fr b) and (fr b, −fr b), using `F_neg`. Other blocks' terms vanish by L2 (`fr_inj`, `fr_ne_neg`); inactive units' terms vanish because V c j = 0. ZW̄ ≠ 0 because \|Z_jW̄_j\| = \|Z_jW_j\|. *Check:* the target coefficient is nonzero at (k,k) for every k ≠ 0, including gcd(k,p) > 1. | **`fit_F1`** (Owen :176) is eq. 1 at every p; P_b independence from `sum_ch_mul` (:40) |
| L5 | `fit_F0` (new): for k ≠ 0 and every c, Σ_j V c j·(Σ_r F(x j) r·F(x j)(k−r) + 2·F(x j) k·F(y j) 0) = 0. | The (k, 0) coefficient: `unit_coeff` with l = 0, `sum_ch_neg_mul` kills the third term, `conv_sq` rewrites the first, and `table_coeff` gives 0 on the right. | Same pattern as `fit_F1`; `unit_coeff` :57, `conv_sq` :244, `table_coeff` :158 |
| L6 | `edge_eq2` (E006 eq. 2): b not fixed, h = σ b, 2·fr b = ε·fr h. Then Σ_{B_b} V c j·Z_j² + 2·Σ_{B_h} V c j·T_j·Z_j^ε = 0, where Z^+ = Z and Z^− = conj Z. So D_b = V(span{Re TZ, Im TZ} in block h) ⊆ L_b ∩ L_h. | L5 at k = 2·fr b. In block b only r = fr b survives: this needs 3·fr b ≠ 0 (b not fixed) and 4·fr b ≠ 0 (p odd). In block h only r ∈ {0, k} survives (h is not fixed, because σ is a bijection). Every other block contributes nothing. *Check:* done for both signs ε. | L5, `sigma_eq_iff` (Core :129), `three_mul_eq_of_fixed` (:141) |
| L7 | `one_kernel`: c_b = 1 ⇒ finrank S_b = 2 and D_b ≠ 0. | E006 §1, last paragraph. If Re Z² and Im Z² were dependent, every Z_j² would lie on one real line. Then Z_jW_j = (Z_j²/\|Z_j\|²)·conj(Z_jW̄_j) puts all of ZW on one real line (using ZW̄ = δ·r with K_b = ℝr), so V(ZW) spans at most one dimension, contradicting L4. *Check.* | — |
| L8 | `kernel_split`: for a σ-invariant set O of pairs, with N_O = ker V ⊓ rows(∪_{b∈O} B_b), finrank N_O = Σ_{b∈O} c_b + finrank R_O, where R_O = ker(Π_{b∈O} L_b → ℝ^p, sum). The N_O over the σ-orbits are independent (disjoint rows), so finrank (ker V ⊓ rows A) ≥ Σ_O finrank N_O. | E006 eq. 3, restricted to O. | E007 `budget`, `row_disjoint`, `localKer` (`SideRank.lean:111/52/44`) do this at p=5 for one 2-cycle; generalize them. ErrorRank's linear algebra (`exists_basis_subset`). |
| L9 | `orbit_cost`: a σ-orbit O of size d ≥ 2 has Σ_{b∈O} c_b + finrank R_O ≥ 2d. | E006 "Counting the cost". The map ⊕_{b∈O, c_b=1} D_b → R_O sends v_b to (v_b at b, −v_b at σ b). An element of its kernel is σ-invariant on O, hence constant on the orbit (induct on powers of σ; no explicit cycle enumeration needed), and it is zero if some c_b ≥ 2. If g < d: the map is injective, so the cost is ≥ (2d − g) + g. If g = d: the rank is Σ dim D_b − dim ∩D_b ≥ d unless every D_b is the same line, which L10 excludes. *Check.* | Mathlib `Equiv.Perm.SameCycle` for orbits |
| L10 | `no_common_line`: on an orbit with every c_b = 1 and every D_b equal to one line D: contradiction. | E006 "Why a common line cannot save a dimension". V_b⁻¹(D) = S_b contains K_b and Re/Im of TZ, so T_jZ_j = 𝒯(Z_j²) and Z_jW̄_j = 𝒰(Z_j²) for real-linear 𝒯, 𝒰 fixed in the block. **Four or more directions:** the cubic Im(𝒯(z²)·z̄) vanishes on four lines, so 𝒯 = 0, so TZ = 0, contradicting L6 and L7 at the incoming edge. **At most three directions:** W_j scales with Z_j inside each direction, so Z², ZW̄ and ZW lie in a ≤3-dim space containing a kernel vector, so D ⊆ P_b. That holds at ≥ 2 distinct pairs, and P_b ∩ P_h = 0. *Check:* the case split is per block, and both cases close. | **`Mixing.four_lines`** (`E004-mixing/Cubic.lean:30`), with (a b c d) the matrix of 𝒯. Its `Q` is det(𝒯(z²), z) = −Im(𝒯(z²)·z̄), so the zero sets agree. |
| L11 | `fixed_cost`: a fixed pair b has finrank N_{b} ≥ c_b ≥ 1. | L4 | — |
| L12 | `pure_width` (H1) | H ≥ #A = p + finrank(ker V ⊓ rows A) ≥ p + 2(m − #fixed) + #fixed ≥ p + 2m − [3∣p] = 2p − 1 − [3∣p]. | `card_fixed_le` (Core :152): #fixed ≤ [3∣p] is all that is needed |

**Audit lemma `pure_satisfiable`.** At p=5, from E007's `Sides.nine` (`Nine.lean:38`), which is pure on both sides at width 9. E007 is a separate Lean project (`import SideDefs`), so its tables and readout are copied into `Pure/Main.lean` and both `IsExactFitP` and F-support purity are proved there. A cosine or sine table's transform is supported on one pair ±k (`sum_ch_mul`), and `Scope.lean` shows how E007's `Fits` maps to an exactness predicate. The statement is fixed at p=5. (The p=3 fallback of the draft is dropped: every table is pure at three, so it would show nothing, and it would change a frozen statement.) `pure_nontrivial` (`¬ PureTable 5 (indicator of 0)`; F of that indicator is 1 at every frequency) shows the predicate restricts. The p=9 control adds a minimal fit at a modulus where purity really restricts.

**The frozen statements are Lean files**: `lean/O62Width/Pure/Defs.lean` (`PureTable`, `Active`, L1 `fit_swap` with Seinari's proof) and `lean/O62Width/Pure/Main.lean` (H1 `pure_width`, H2b `mixed_both_sides` and `mixed_of_minimal`, H4 `mixed_indispensable`, `pure_satisfiable`, `pure_nontrivial`, each `sorry` with its proof sketch). They have not been typechecked yet: step 1 begins with `lake env lean` on both, and a fix there may touch syntax only, not meaning.

**Files and order for step 1.** Use one file per prover (`AGENTS.md` rule 1): `O62Width/Pure/Defs.lean` (statements, L1, L2), `Pure/Fourier.lean` (L4–L6), `Pure/Block.lean` (L7, L10), `Pure/Count.lean` (L3, L8, L9, L11) and `Pure/Main.lean` (L12, the corollaries, the audit). The operator builds between rounds, because provers never run `lake build`. Fourier and Block can be proved in parallel once Defs builds. Size estimate: about 1,200 lines. L9 and L10 carry the risk. The stop rule is six proving sessions, then split the open lemma out.

**Reuse summary (director's ask, 2026-12-22).** Reused as is: `IsExactFitP`, `F`, `F_neg`, `ch`, `sum_ch_mul`, `fit_F1`, `unit_coeff`, `conv_sq`, `table_coeff`, `fr` and its lemmas (Owen's vendored `O62LowerBound`), `savings`, `width_upper`, `sigma`, `sigma_eq_iff`, `three_mul_eq_of_fixed` and `card_fixed_le` (O62Width), and `Mixing.four_lines` (E004). Copied: `fit_swap` (Seinari). Generalized from p=5: E007's `budget`, `localKer` and `row_disjoint`. New: `PureTable`, `Active`, L2–L12, the corollaries. Not used: Theorem A's `core`, `counting`, `error_bound`, `card_le_rank` and `saving_support` (route 2), and `reduce`, which deletes a unit whose column sum is nonzero, not an inactive one. **Correction (2026-12-23):** the #102 Lean sources were read (public at [saiarung27/modular-addition-width-9](https://github.com/saiarung27/modular-addition-width-9), `formal/MaisO62` at f4f74d9). Every Fourier, block and pure lemma there is stated for `ZMod 9` and proved with `decide` on ZMod 9 facts, so none imports for general p. They are templates: `OneInput.one_input` (:46) is L5 at p=9 (the (k,0) coefficient with the 2·(Σf+Σg)·F f k term); `Fifteen.sq_double` (:72), `Fifteen.sq_far` (:85) and `Block.sq_self` (:315) are L6's "only r = fr b survives in block b" step at p=9, with `freq_facts`' `decide` to be replaced by 3·fr b ≠ 0, 4·fr b ≠ 0; `TwoPairs.Exact.swap` (:55) is L1 for #102's own `Exact`; `Block.Block` (:120) is a both-sides-pure block, stronger than L2's left-only one. Generic over the field and index (no ZMod 9): `Connected.lean`'s `sp`/`rk` with `rk_union_le` (:64), `rk_biUnion_le` (:74), `rk_map_add` (:83), and `Support.exists_functional` (:17); usable for L8's sums of kernel dimensions if copied with credit, but the plan uses Mathlib's `finrank` directly. **Owen's follow-up tree** (`.proof-cache/ext/owen/mais-o62-followup`, critic note P16b): `CMulRank.Pure` (:485), `TriStruct.pure_of_comp_sgl` (:39) and `exists_pure_of_not_mixed` (:48) are purity of a real functional on ℂⁿ, not of a table's F-support; `O62LowerBound.pure_freq` (:329) translates that functional purity into F-support, the converse of what L2 needs; `Hmin7CaseA.caseA_pureAt` (:171) derives both-sides purity only in Case A at H ≤ 3n+2. Since `PureTable` is stated on F-support, L2 needs only `exists_fr`; none of these replaces it. For L7, `FitTools.pair_real` (:305; rA² = sA'², rB² = sB'² ⇒ AB ∈ ℝ·A'B') is a candidate helper; the L7 argument itself (Z² on one real line and ZW̄ ∈ δ·ℝⁿ ⇒ ZW on one real line) is not in any tree. So the plan is unchanged: nothing found proves a pure-width bound or any of L2–L12 for general p. Missing everywhere: a general-p link between cos/sin tables and F-support (not needed, since `PureTable` is stated on F-support) and an `IsExactFitP` reindexing lemma (not needed, since H4 zeroes columns).
