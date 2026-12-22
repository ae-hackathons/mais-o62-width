# Blueprint for Theorem A (E021) in Lean

Target, stated with Owen's definition `MAIS.O62.LowerBound.IsExactFitP` (also used in #94):

```lean
theorem width_lower (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (H : ℕ)
    (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) (h : IsExactFitP p H x y V) :
    1 + 4 * ((p - 1) / 2) ≤ H + ((p - 1) / 2 + (if 3 ∣ p then 1 else 0)) / 2
```

Write `p = 2m+1`, `f = 1` if `3 ∣ p` else `0`. The claim is `H ≥ 1 + 4m − ⌊(m+f)/2⌋`.
Everything below is over `ℂ`. Frequencies are `ZMod p`; `K = {k : ZMod p // k ≠ 0}`.
A *pair* is `[k] = {k, −k}`; there are `m` pairs.

## Layer 1. Fourier reduction (file `Reduce.lean`)

From an exact fit produce a finite row type `ι` with `card ι + 1 = H` and complex data
`X Y : ι → ZMod p → ℂ`, `W : ι → ZMod p → ℂ` such that

1. `conjX : X j (−k) = conj (X j k)`, `conjY` likewise (real tables).
2. `bil : ∀ i k l, k ≠ 0 → l ≠ 0 → ∑ j, W j i * (X j k * Y j l) = if k = i ∧ l = i then (p:ℂ)^2/2 else 0`.
3. `margL : ∀ i k, k ≠ 0 → ∑ j, W j i * Lrow X Y j k = 0`, where
   `Lrow X Y j k = ∑ t, X j t * X j (k − t) + 2 * Y j 0 * X j k`.

Construction (all pieces exist in `MAIS.O62.LowerBound` except the marginal identity):
`j0` with `wv V j0 ≠ 0` (`fit_exists_j0`); `ι = {j // j ≠ j0}`; `X j = F (x j)`, `Y j = F (y j)`;
`z = zv V j0` (`fit_z_data`, `zv_self`); `W j i = ∑ c, (z j c : ℂ) * ch (i * c)`.
`bil` follows from `DecData` and `sum_ch_mul`.
`margL`: the `(k,0)` Fourier coefficient of the target `[a+b=c]` is `0` for `k ≠ 0` (`table_coeff` with `l = 0`),
and the `(k,0)` coefficient of `(x a + y b)^2` is `p·∑ₐ x(a)² ch(−ka) + 2·F y 0·F x k = Lrow` by `conv_sq`.
The same holds for the constant-1 combination `∑ wv·unit` (`fit_w_one`), hence for `z`, hence for `W`.

## Layer 2. The algebraic core (file `Core.lean`)

**Theorem (core).** Given `ι` finite, `X Y W` with `conjX`, `conjY`, `bil`, `margL`, and `p = 2m+1 ≥ 3`:
`4m ≤ card ι + (m+f)/2` (natural-number division).

### 2a. Basis re-expression and the error bound (`ErrorRank.lean`)

`T j : K × K → ℂ`, `T j (k,l) = X j k * Y j l`. Let `r = finrank (span (range T))`.
Choose `B : Finset ι` with `T` restricted to `B` linearly independent and spanning `span (range T)`.
For each output `i : K` the target `τ i = (p²/2)·δ_{(i,i)}` lies in the span (`bil`), so it has unique coefficients
`W' i : ι → ℂ` supported on `B`.

*Error bound.* Let `E i k = ∑ j, W' i j * Lrow j k` for `i k : K`. Then `rank E ≤ card ι − r`.
Proof: `E i k = ∑ j, (W' i j − W j i) * Lrow j k` by `margL`, and every vector `j ↦ W' i j − W j i` lies in
`{w : ∑ j, w j • T j = 0}`, which has dimension `card ι − r`.

*Reality.* The involution `R(S)(k,l) = conj (S(−k,−l))` fixes every `T j` (by `conjX`, `conjY`) and sends `τ i` to
`τ (−i)`. By uniqueness, `W' (−i) j = conj (W' i j)`. So `supp (W' i) = supp (W' (−i))`.

### 2b. Component lemma (`Component.lean`, pure linear algebra)

Abstract setting: a finite coordinate type `K`, rows `I : Finset ι`, `x y : ι → K → ℂ`, outputs `O : Finset K`,
coefficients `c : K → ι → ℂ`, with

* `T` restricted to `I` linearly independent (`T j (k,l) = x j k * y j l`);
* `∀ o ∈ O, ∑ j ∈ I, c o j • T j = δ_{(o,o)}`;
* `I = ⋃_{o ∈ O} {j ∈ I | c o j ≠ 0}`;
* the graph on `O` joining `o, o'` when their supports meet is connected, and `O` is nonempty.

**Lemma.** `2·card O − 1 ≤ card I`. If `card I < 2·card O`, then also `x j k = 0` and `y j k = 0` for every
`j ∈ I` and `k ∉ O`.

Proof (E021 §2, over `ℂ`). Suppose `card I < 2·card O`. Let `Ω = {u : K → ℂ | supp u ⊆ O}`.
A row `j` *survives* on subspaces `U, V ≤ Ω` if `⟪x j, ·⟫` is nonzero on `U` or `⟪y j, ·⟫` is nonzero on `V`.
Among pairs with `0 < dim U + dim V` and fewer survivors than `dim U + dim V`, pick one minimizing `k = dim U + dim V`
(the pair `(Ω, Ω)` qualifies). Let `A` be the survivors and `ρx(J)`, `ρy(J)` the ranks of the restricted forms.

1. For nonempty `J ⊆ A`: `card J ≤ ρx(J) + ρy(J) − 1` (annihilate `J` inside `U, V` and use minimality).
2. Fix `o ∈ O` with `J = supp(c o) ∩ A` nonempty. Restricting the right argument to `V` kills every row outside `A`,
   so `∑_{j∈J} c o j · x j ⊗ (y j|V) = δ_o ⊗ (δ_o|V)`. Sylvester: `rank ≥ rx(J) + ρy(J) − card J ≥ 1`, and the right
   side has rank `≤ 1`. Hence equality in step 1 and `ρx(J) = rx(J)`; symmetrically `ρy(J) = ry(J)`.
   *Why `δ_o` lies in `span{y j : j ∈ J}`:* restrict the **left** argument to `U` instead. Only rows of `J` with
   `x j|U ≠ 0` remain, so `∑ c o j · (x j|U) ⊗ y j = (δ_o|U) ⊗ δ_o`. If `δ_o|U = 0` the left side is `0`, but its rank
   is at least `ρx(J) + ry(J) − card J ≥ 1` by Sylvester and step 1; so `δ_o|U ≠ 0`, and evaluating at a `u ∈ U` with
   `δ_o u ≠ 0` puts `δ_o` in `span{y j}`. Symmetrically `δ_o ∈ span{x j : j ∈ J}`.
   Since `ρy(J) = ry(J)`, restriction to `V` is injective on `span{y j : j ∈ J}`. For each `u`, the slice
   `∑ c o j · x j(u) · y j − δ_o(u) δ_o` lies in that span and vanishes on `V`, so it is `0`: the identity holds
   unrestricted. Independence then forces `c o j = 0` for `j ∉ A`: each support lies in `A` or misses it.
3. Some output meets `A` (else `δ_o|U = 0` for all `o`, but `U ≠ 0` or `V ≠ 0` inside `Ω`). Connectivity gives `A = I`.
4. Intersecting tight sets have a tight union with preserved ranks (submodularity), so along a spanning tree
   `card I = ρx(I) + ρy(I) − 1 = rx(I) + ry(I) − 1`.
5. `rx(I) ≥ card O` because every `δ_o` is in the row span; `ρx(I) ≤ dim U ≤ card O`. Same for `y`. So
   `card I = 2·card O − 1` and the row spans are exactly `span{δ_o}`, which is the support statement.

#### 2b′. The same proof, step by step, as it should go in Lean

Notation. `Ω = {u : K → ℂ | ∀ k ∉ O, u k = 0}`, a submodule of dimension `card O` spanned by the `δ_o`.
Pair `⟪a, u⟫ = ∑ k, a k * u k` (no conjugation). For a submodule `U`, the restriction map
`R_U : (K → ℂ) →ₗ Module.Dual ℂ U`, `R_U a u = ⟪a, u⟫`. For `J : Finset ι`:

* `rx J = finrank (span (x '' J))`, `ry J` likewise (full ranks);
* `ρx U J = finrank (span (R_U ∘ x '' J))` (restricted rank), `ρy V J` likewise.
* Row `j` *survives* on `(U, V)` if `R_U (x j) ≠ 0 ∨ R_V (y j) ≠ 0`. `surv U V = I.filter survives`.
* `(U, V)` is *violating* if `U ≤ Ω`, `V ≤ Ω`, `0 < dim U + dim V`, `card (surv U V) < dim U + dim V`.

Steps (assume `card I < 2·card O`; the first conclusion then follows from the last step).

1. `(Ω, Ω)` is violating. Pick a violating `(U, V)` with least `k = dim U + dim V` (`Nat.find` on `k`). Let `A = surv U V`.
2. **(4)** For nonempty `J ⊆ A`: `card J ≤ ρx U J + ρy V J − 1`. Take `U' = U ⊓ (ker of all ⟪x j, ·⟫, j ∈ J)`,
   `V'` likewise. Then `dim U' = dim U − ρx U J` (the forms `R_U (x j)` span a space of that dimension and `U'` is
   their common kernel), same for `V'`, and `surv U' V' ⊆ A \ J`. Since every `j ∈ J` survives, `ρx + ρy ≥ 1`.
   If `dim U' + dim V' > 0`, minimality says `(U', V')` is not violating, so `card (A \ J) ≥ k − ρx − ρy`; with
   `card A < k` this gives (4). If it is `0`, then `ρx + ρy = k > card A ≥ card J`.
3. **Sylvester.** For `J` and coefficients `d j ≠ 0`, the map `v ↦ ∑ j ∈ J, d j * ⟪y j, v⟫ • x j` on `V` factors as
   `V → (J → ℂ) → (K → ℂ)`. The first map has rank `ρy V J`, the second has kernel of dimension `card J − rx J`.
   So its range has dimension `≥ ρy V J + rx J − card J`. (Only the dimension formula for a composite is needed.)
4. Fix `o ∈ O` and `J = (I.filter (c o · ≠ 0)) ∩ A`, assumed nonempty. Pair the identity for `o` with `v ∈ V` on the
   right: rows outside `A` have `R_V (y j) = 0` and drop out, so `v ↦ ∑ j ∈ J, c o j * ⟪y j, v⟫ • x j` equals
   `v ↦ ⟪δ_o, v⟫ • δ_o`, whose range has dimension `≤ 1`. By 3 and (4): `rx J = ρx U J` and `card J = ρx + ρy − 1`.
   Pairing on the left with `u ∈ U` gives `ry J = ρy V J` the same way.
5. Still for that `o`: the left pairing has range of dimension `≥ 1`, so some `u ∈ U` has `⟪δ_o, u⟫ ≠ 0`, and then
   `δ_o = (1/⟪δ_o,u⟫) ∑ j ∈ J, c o j ⟪x j, u⟫ • y j ∈ span (y '' J)`. For any `u : K → ℂ` the vector
   `w u = ∑ j ∈ J, c o j ⟪x j, u⟫ • y j − ⟪δ_o, u⟫ • δ_o` lies in `span (y '' J)` and `R_V (w u) = 0` (step 4's identity).
   `R_V` is injective on `span (y '' J)` because it preserves its dimension (`ry J = ρy V J`). So `w u = 0` for all
   `u`, which is `∑ j ∈ J, c o j • T j = δ_{(o,o)}`. Subtracting from `hexp`, independence gives `c o j = 0` for
   `j ∈ I \ A`. **Each output's support lies inside `A` or misses it.**
6. Some output meets `A`: otherwise pairing every identity on the left with `u ∈ U` gives `⟪δ_o, u⟫ = 0` for all
   `o ∈ O`, so `U = 0` (as `U ≤ Ω`), and on the right `V = 0`, contradicting `k > 0`. The set of outputs meeting `A`
   is closed under `Shares` (by 5), so by `hconn` it is all of `O`; with `hcov`, `A = I`.
7. **Uncrossing.** Call `J` *good* if `card J = ρx + ρy − 1`, `ρx = rx`, `ρy = ry`. Each support `J_o` is good (4).
   If `J₁, J₂ ⊆ A` are good and meet, `J₁ ∪ J₂` is good: apply (4) to `J₁ ∩ J₂` and `J₁ ∪ J₂`, add, and use
   submodularity of `ρ` (`finrank_sup_add_finrank_inf_eq` on the spans) to get equality everywhere; then
   `rx (J₁ ∪ J₂) ≤ rx J₁ + rx J₂ − rx (J₁ ∩ J₂) ≤ ρx J₁ + ρx J₂ − ρx (J₁ ∩ J₂) = ρx (J₁ ∪ J₂) ≤ rx (J₁ ∪ J₂)`.
   By `hconn` (grow a good union one sharing output at a time), `I` itself is good.
8. `ρx U I ≥ dim U`, because each `R_U δ_o` lies in `span (R_U ∘ x '' I)` (as `δ_o ∈ span (x '' I)`, from 5) and the
   `R_U δ_o` span `Dual U` (`U ≤ Ω`). Also `ρx U I ≤ dim U`. So `ρx = rx = dim U`, and `rx I ≥ card O` (the `δ_o` are
   independent in `span (x '' I)`), while `dim U ≤ card O`. Hence `dim U = dim V = card O` and
   `card I = 2·card O − 1`, and `span (x '' I) = Ω`, `span (y '' I) = Ω`: every row is supported on `O`.

Other routes are welcome if shorter. Only the statement in `Component.lean` is fixed.

### 2c. The leak of a three-row pair (`Leak.lean`)

Setting: `i : K` with `3·i ≠ 0`; three rows `I` (from the component lemma: a component with `O = {i, −i}` and
`card I = 3`); every `x j` supported on `{i, −i}` among nonzero frequencies, so `x j = α j δ_i + conj (α j) δ_{−i}`;
coefficients `c = W' i` and `conj c = W' (−i)` on `I`; `∑ c j T j = τ i`, `∑ conj c j T j = τ(−i)`.

**Lemma.** `∑_{j∈I} c j · (α j)^2 ≠ 0` or `∑_{j∈I} conj (c j) · (α j)^2 ≠ 0`.

Proof. (a) `α j ≠ 0` (else `T j = 0`). (b) No two `α j` are real multiples of each other: otherwise pick `u ≠ 0` with
`Re(α j u) = 0` for both; then `v ↦ u·v` on `ℂ` would equal a single real-rank-one term. (c) `c` and `conj c` are
linearly independent (`τ i ≠ λ τ(−i)`). (d) If both sums vanish, `(α j²)_j` and `(conj α j²)_j` are both orthogonal
to `c` and `conj c`, a two-dimensional space in `ℂ³`, so they are proportional; then all `α j²` lie on one real line
through `0`, so two `α j` are real multiples. Contradiction with (b).

Note `Lrow j (2i) = (α j)^2` for such rows when `3i ≠ 0` (only `t = i` contributes; `X j (2i) = 0`).
`Lrow j k = 0` for `k ∉ {±i, ±2i}`.

### 2d. Triangular minor (`Minor.lean`, pure linear algebra)

If a matrix `E : Fin a → Fin b → ℂ` (or finite types) has rows `r : Fin s → rows` and columns `q : Fin s → cols`
with `E (r t) (q t) ≠ 0` and `E (r t) (q t') = 0` for `t < t'`, then `s ≤ rank E`.

### 2e. Doubling cycles (`Cycles.lean`, combinatorics)

`σ : pairs → pairs`, `σ [k] = [2k]`, is a permutation; its fixed points are the pairs with `3k = 0`; there are `f`.
For any set `S` of pairs, let `c(S)` be the number of `σ`-cycles contained in `S`. Then

* `2·c(S) ≤ card S + f`;
* there are `S' ⊆ S` with `card S' = card S − c(S)` and an injective order `S' → Fin (card S')` in which
  `σ⁻¹ v` comes before `v` whenever both lie in `S'`, and `S'` has no fixed point.

### 2f. Assembly (`Core.lean`)

Components of the overlap graph of `W'` (outputs `i : K`, joined when supports meet; `i` and `−i` always meet).
Each component is a union of pairs: `card O = 2h`. By 2b, `card I ≥ 4h − 1`; call it *saving* at equality.
Let `s` = saving components with `h = 1`, `b` = saving with `h ≥ 2`. Then `r ≥ ∑ card I ≥ 4m − s − b`, `s + 2b ≤ m`.
Apply 2e to the set `S` of saving singleton pairs: get `S'`. For `v ∈ S'` pick by 2c a nonzero entry of `E` in rows
`{v, −v}` and columns `{2v, −2v}`. Row `±v` of `E` is zero outside columns `±v, ±2v` (2c note), and `±v = ±2u` with
`u = σ⁻¹ v`, earlier in the order. So 2d gives `rank E ≥ s − c`. With 2a: `card ι − r ≥ s − c`, so
`card ι ≥ 4m − b − c ≥ 4m − ⌊(m+f)/2⌋`.

## Ground rules

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. [Owen's Fourier lemmas](Owen/README.md) supply the reduction. The upper bound uses `mais-lean` at `a06426c`.
No `sorry`, `admit`, `axiom`, `native_decide`. Final check: `#print axioms` on `width_lower` shows only
`propext`, `Classical.choice`, `Quot.sound`.
