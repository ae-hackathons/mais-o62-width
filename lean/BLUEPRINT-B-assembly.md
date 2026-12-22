# Blueprint B (assembly): Theorem B for cyclic p, given Lemma E022

Status: complete draft, 2026-12-21. It uses Lemma E022 as a black box (Section 2.3); E022 now has its own paper
proof in [BLUEPRINT-B-E022.md](BLUEPRINT-B-E022.md). This assembly has not had an independent review and is not
formalized in Lean.

Outline
1. Setting and notation (reused from Theorem A)
2. Lower bound assembly: marked matrix, row support, sparsity count, no bidirected K4, colouring, rank, final count
3. The graph theorem needed (directed Brooks, special case) and a self-contained proof
4. Upper bound H <= U - h in Lean: what exists, what is missing
5. Formalization plan
6. Open or unproven steps

## 1. Setting and notation

Target (cyclic `p` only): for odd `p = 2m+1 ≥ 3`, with `f, g, h = 1` if `3, 5, 7 ∣ p` (else `0`),
`U = 1 + 4m − f − g`, `d = m − f − 2g`:

    U − ⌊d/3⌋ ≤ H(p) ≤ U − h.

`d ≥ 0` always: `g = 1` forces `m ≥ 2`, and `f = g = 1` forces `15 ∣ p`, `m ≥ 7`.

Everything below reuses the objects of Theorem A (`BLUEPRINT-A.md`, `O62Width/Core.lean`):

* `Reduced p ι X Y W` (from `Reduce.lean`): `n = card ι = H − 1` rows, complex Fourier tables `X, Y`,
  reality `conjX, conjY`, the interaction identity `bil`, and the left marginal identity `margL`.
* `exists_expansion`: a finset `B ⊆ ι` and coefficients `c : NZ p → ι → ℂ` with `Expansion X Y B c`
  (independent tensors on `B`, `∑_{j∈B} c o j • T j = δ_(o,o)`, `c (−o) = conj (c o)`), and
  `r := card B = finrank span(range T)`.
* Pairs `Fin m` (pair `b` is `{±(b+1)}`), `pairOf`, `kp`, `kn`, `dbl`, and the doubling
  permutation `σ = sigma` on pairs; `card_fixed_le`: at most `f` fixed pairs.
* Components `comp B c b`, `rows B c Q`, `comps`; `component_bound`: a component `Q` uses at least
  `4|Q| − 1` rows, and at equality ("saving") every row of `Q` has `X j k = Y j k = 0` for nonzero
  `k` outside the frequencies of `Q`.
* `Emat X Y c o k = ∑ j, c o j * Lrow X Y j k`, with
  `Lrow X Y j k = ∑_t X j t * X j (k − t) + 2 * Y j 0 * X j k` (left single-input term).
* `error_rank` (generic: any column type `C`, any `L : ι → C → ℂ` killed by the old readout).
* `rank_ge_of_triangular` (a lower-triangular selection with nonzero diagonal bounds the rank).
* `acyclic_part` (Cycles.lean), `Emat_diag` (leak of a saving non-fixed singleton at its double),
  `Emat_off` (singleton rows vanish off `±v, ±2v`).

**New in B: both marginals.** E022's nonzero entry can sit in the right single-input term. Put
`Rrow X Y j k = ∑_t Y j t * Y j (k − t) + 2 * X j 0 * Y j k` and use the error matrix with columns
`Side × NZ p`, `Side = {L, R}`:

    E2 o (L, k) = ∑ j, c o j * Lrow X Y j k,     E2 o (R, k) = ∑ j, c o j * Rrow X Y j k.

This needs `margR : ∀ i k, k ≠ 0 → ∑ j, W j i * Rrow X Y j k = 0`, which is not in `Reduced` today.
It is the mirror image of `margL` (swap the roles of the inputs `a, b`: the `(0,k)` Fourier
coefficient of the target `[a+b=c]` vanishes for `k ≠ 0`), so `Reduce.lean` needs one more field,
proved by copying the `margL` proof with `x ↔ y`. `error_rank` then gives
`rank E2 + r ≤ n` with `C = Side × NZ p` and `L j (L,k) = Lrow j k`, `L j (R,k) = Rrow j k`.
`E2` contains `Emat` as its `L` block, so `Emat_diag` and `Emat_off` still apply; their right-block
analogues (`Rrow` vanishes off `±v, ±2v` for a saving singleton) are the same proof.

If the Lean statement of E022 only ever produces a left-block entry, `Rrow` can be dropped. The
proof of E022 (both input sides, "a block is present when at least one entry is nonzero") does
not promise that, so this blueprint keeps both.

Writing `[k]` for the pair of `k`, components are sets of pairs, and for a component `Q` let
`A(Q) ⊆ NZ p` be its frequencies (`card A(Q) = 2|Q|`).

## 2. Lower bound `H ≥ U − ⌊d/3⌋` from Theorem A's structures and E022

Fix `h : Reduced p ι X Y W` (with `margR` added) and `B, c` from `exists_expansion`; `r = card B`,
`n = card ι`. Every step below is checked against the Lean objects of Section 1.

### 2.1 Classification of saving components (pure counting)

Split the components `Q ∈ comps B c` into: non-saving (`card (rows Q) ≥ 4|Q|`) and saving
(`= 4|Q| − 1`). Saving ones are classified as

| count | saving components with |
|---|---|
| `x` | `|Q| = 1`, its pair fixed by `σ` |
| `s` | `|Q| = 1`, its pair not fixed; `S` = the set of these pairs |
| `a` | `|Q| = 2`, some pair of `Q` fixed |
| `b` | `|Q| = 2`, no pair fixed, `σ` maps `Q` to itself (then `Q` is one doubling 2-cycle) |
| `t` | `|Q| = 2`, no pair fixed, `σ Q ≠ Q`: **eligible** |
| `v` | `|Q| ≥ 3` |

For a two-pair `Q` with no fixed pair, "`σ` maps `Q` into `Q`" is equivalent to "`Q` is a 2-cycle of
`σ`", so `b`/`t` is exactly E022's "the two pairs are (not) one doubling 2-cycle".

**Lemma 2.1 (counting; extends `counting` in Core.lean).**
(i) `r + x + s + a + b + t + v ≥ 4m` (sum `component_bound` over `comps`, `sum_rows_le`, `sum_card_comps`);
(ii) `x + s + 2(a + b + t) + 3v ≤ m` (`sum_card_comps`);
(iii) `x + a ≤ f` (distinct components contain distinct fixed pairs; `card_fixed_le`);
(iv) `k + b ≤ g`, where `k` = number of 2-cycles of `σ` contained in `S` (below).

For (iv): the pairs lying in 2-cycles of `σ` are the `[u]` with `σ²[u] = [u] ≠ σ[u]`, i.e.
`4u = ±u`, `3u ≠ 0`, so `5u = 0`, `u ≠ 0`. In `ZMod p` there are `4` such `u` if `5 ∣ p` and none
otherwise: two pairs, one 2-cycle. So `σ` has exactly `g` 2-cycles; the `k` inside `S` and the `b`
components are disjoint 2-cycles, each using 2 of these pairs, so `2k + 2b ≤ 2g`. Lean: a lemma
`card (univ.filter fun v => σ (σ v) = v ∧ σ v ≠ v) ≤ 2 * (if 5 ∣ p then 1 else 0)`, proved like
`card_fixed_le`: `5 * (b+1) ≡ 0 mod p` with `1 ≤ b+1 ≤ m < p/2` forces `5(b+1) ∈ {p, 2p}`, so `5 ∣ p`
and `b + 1 ∈ {p/5, 2p/5}`.

### 2.2 Doubling cycles inside `S` (extends `acyclic_part`)

Let `N = |S \ σ S|` (pairs of `S` whose `σ`-preimage is not in `S`; the starts of the paths of the
functional graph `v ↦ σ v` restricted to `S`). Let `k`, `c` be the numbers of 2-cycles and of
cycles of length `≥ 3` of `σ` contained in `S`. Since `S` has no fixed point,

    s ≥ N + 2k + 3c,                                                    (2.2a)

because the elements of `S` on cycles inside `S` number at least `2k + 3c`, and every other element
of `S` lies on a path whose start is in `S \ σ S` (and `S \ σS` contains no cycle element).
`acyclic_part`'s set `S' = acyclicSet σ S` removes one element per cycle inside `S`, so
`|S'| = s − k − c`, and it comes with the order `e` used by `card_le_rank`. For Lean, state the
combination actually used:

**Lemma 2.2.** `3 * |S'| + k ≥ 2 * |S| + |S \ σ S|`, with `S' ⊆ S`, no fixed points, and the order `e`
(`σ (e t') = e t → t' < t`).

(Equivalent to `(2.2a)` with `|S'| = s − k − c`. The present `acyclic_part` proves only
`|S| ≤ 2|S'| + #fixed`; the new statement needs the cycle count, not just the bound.)

### 2.3 E022 (black box) and the markers

**Lemma E022 (assumed).** Let `Q = {β₁, β₂} ∈ comps B c` be saving (`card (rows Q) = 7`), with
`σ βᵢ ≠ βᵢ` and `σ Q ≠ Q`. Then there are an output `o` with `pairOf o ∈ Q`, a side `s`, a pair
`β ∈ Q` and a frequency `k` with `pairOf k = σ β` such that `E2 o (s, k) ≠ 0`.

Lean shape (the E022 agent may phrase it differently; only this content is used):

```lean
theorem e022 (h : Reduced2 p ι X Y W) (hE : Expansion X Y B c) {Q : Finset (Fin m)}
    (hQ : Q ∈ comps B c) (h2 : Q.card = 2) (h7 : (rows B c Q).card = 7)
    (hfix : ∀ β ∈ Q, sigma β ≠ β) (hswap : ¬ ∀ β ∈ Q, sigma β ∈ Q) :
    ∃ o : NZ p, pairOf o ∈ Q ∧ ∃ s : Side, ∃ β ∈ Q, ∃ k : NZ p,
      pairOf k = sigma β ∧ E2 X Y c o (s, k) ≠ 0
```

**Markers.** For each eligible `Q` choose such `(o_Q, s_Q, β_Q, k_Q)` and put `μ_Q = σ β_Q = pairOf k_Q`.

* (M1) *Markers are distinct*: `σ` is injective and eligible components are disjoint.
* (M2) *Markers are not fixed*: `σ μ_Q = μ_Q` would give `σ β_Q = β_Q`.
* (M3) *No marker lies in `σ S`*: `μ_Q = σ v` with `v ∈ S` forces `v = β_Q ∈ Q`, but `v` is a
  singleton component.
* (M4) *A marker in `S` lies in `S \ σ S`* (by M3), so by (M1) at most `N` markers lie in `S`.

Let `𝓜` be the eligible components whose marker is **not** in `S`; `q = |𝓜| ≥ t − N`.

### 2.4 Row support of an eligible component

Let `Q = {[u],[w]}` be saving with two pairs, `A = {±u, ±w}`. By `component_bound` (saving case)
every row `j ∈ rows Q` has `X j t = Y j t = 0` for `t ∉ A ∪ {0}`.

**Lemma 2.4 (two-pair `Lrow_off`).** If `X j t = 0` for all `t ∉ A ∪ {0}`, then for `k ≠ 0`,
`Lrow X Y j k = 0` unless `k ∈ A ∪ (A + A)`. Same for `Rrow` with `Y`.
*Proof.* `∑_t X j t * X j (k − t)`: a nonzero term needs `t, k − t ∈ A ∪ {0}`; `t = 0` or `t = k`
gives `k ∈ A`, otherwise `k ∈ A + A`. The offset term `2 Y j 0 X j k` needs `k ∈ A`. ∎

(General form, useful for both Theorem A and B: support of `Lrow j` ⊆ `supp ∪ (supp + supp)`.)
With `Emat_eq_rows`: `E2 o (s, k) ≠ 0` and `pairOf o ∈ Q` imply `k ∈ A ∪ (A + A)`, `k ≠ 0`. As pairs,
`[k] ∈ {[u], [w], [2u], [2w], [u+w], [u−w]}` (`k = ±a ± a'`; `a' = −a` gives `0`; `a' = a` gives
`±2u, ±2w`; otherwise `±u ± w`).

Write `X(Q) = {[u+w], [u−w]}`. These are two **distinct** pairs (`u+w = ±(u−w)` forces `2w = 0` or
`2u = 0`), but either may coincide with `[u]`, `[w]`, `[2u]` or `[2w]` at special `u, w` (e.g.
`[w] = [2u]` gives `[u−w] = [u]`). Nothing below needs them to avoid these.

**Lemma 2.5 (foreign markers).** Let `Q ≠ Q'` be eligible, `μ_{Q'}` the marker of `Q'`, and suppose
`E2 o (s, k) ≠ 0` with `pairOf o ∈ Q` and `pairOf k = μ_{Q'}`. Then `μ_{Q'} ∈ Q ∪ X(Q)`.
*Proof.* By 2.4, `μ_{Q'} ∈ Q ∪ σQ ∪ X(Q)`. If `μ_{Q'} = σ γ` with `γ ∈ Q` then `γ = β_{Q'} ∈ Q'`
(injectivity), contradicting `Q ∩ Q' = ∅`. ∎

Checked by brute force (`check_labels.py`, all odd `p ≤ 401`, every pair `{u,w}`): the support set
`A ∪ (A+A) \ {0}` always lies in the six pairs, and `[u+w] ≠ [u−w]`.

### 2.5 The marked matrix and its digraph

Index set `𝓜` (`q` components). For `Q, Q' ∈ 𝓜` put `M Q Q' = E2 o_Q (s_{Q'}, k_{Q'})`. Then
`M Q Q ≠ 0` (choice of the marker). The digraph `D` on `𝓜` has an arc `Q → Q'` iff `Q ≠ Q'` and
`M Q Q' ≠ 0`. By Lemma 2.5:

    Q → Q'  ⟹  μ_{Q'} ∈ Q ∪ X(Q).                                        (2.5a)

All later combinatorics uses only the following abstract data, which `𝓜` satisfies:

> **Label structure.** A finite vertex set `V`, a finite label set `P` with a permutation `σ`,
> an injective `μ : V → P`, pairwise disjoint `Q : V → Finset P`, `X : V → Finset P` with
> `card (X v) ≤ 2`, and arcs with `v → w ⟹ v ≠ w ∧ μ w ∈ Q v ∪ X v`.

**Lemma 2.6 (any `z` markers carry at most `3z` arcs).** For every `Z ⊆ V`,
`#{(v,w) ∈ Z × Z : v → w} ≤ 3 |Z|`.
*Proof.* Each arc `(v,w)` has `μ w ∈ X v` (type X) or `μ w ∈ Q v`, `w ≠ v` (type Q). Type X arcs with
tail `v`: `μ` is injective, so at most `card (X v) ≤ 2`. Type Q arcs with head `w`: the `Q v` are
disjoint, so at most one `v`. Total `≤ 2|Z| + |Z|`. ∎

Remarks on the hypotheses actually used. (a) Coincidences (`[u±w]` equal to `[u]`, `[w]`, or to
`μ_Q` itself) only make some arcs fall into both types or into none; the bound counts each arc
once on the left and at least once on the right. (b) The **diagonal** is not an arc and is never
counted, even when `μ_Q ∈ X(Q)` (possible: `[u] = [3w]` gives `[2w] = [u − w]`). (c) Out-degrees
are not bounded by 3: a vertex can be the type-Q tail of many arcs. Only the induced count is
bounded. (d) Singleton savers do not enter `D` at all: their rows are not rows of `M`; they
interact with the markers only through the columns, handled in 2.8.

Random check (`check_digraph.py`): 1280 random families of disjoint eligible components with random
markers, `p ≤ 69`, using the **densest** arc set (2.5a) allows; every subset satisfied the bound,
no bidirected `K4` occurred, and every digraph was acyclically 3-colourable (exhaustive search).

### 2.6 No bidirected K4

For the markers we also have, for each `v` with `Q v = {[u],[w]}`: `X v = {[u+w],[u−w]}` and
`μ v ∈ {[2u],[2w]}`, and `μ v` is not fixed by `σ` (M2), where `σ[y] = [2y]`.

**Lemma 2.7.** No four vertices `v₁..v₄` have all twelve arcs `vᵢ → vⱼ`.
*Proof.* Let `Z = {v₁..v₄}`. For each `i` let `aᵢ = #{j ≠ i : μ vⱼ ∈ X vᵢ} ≤ 2` and
`bᵢ = #{j ≠ i : μ vⱼ ∈ Q vᵢ}`. By (2.5a) each of the three `j ≠ i` is counted in `aᵢ` or `bᵢ`, so
`3 ≤ aᵢ + bᵢ`. As in 2.6, `∑ bᵢ ≤ 4`. Hence `12 ≤ ∑ aᵢ + ∑ bᵢ ≤ 8 + 4`, so every `aᵢ = 2`,
`bᵢ = 1`, and the two sets are disjoint. Thus `X vᵢ = {μ vⱼ, μ vⱼ'}` for the two `j, j'` of type X,
and the third index `π(i)` has `μ v_{π(i)} ∈ Q vᵢ`. Since every label lies in at most one `Q v`,
`∑ bᵢ = 4` forces `π` to be a bijection of `Z` (no fixed points).
Row `i`: with `Q vᵢ = {[u],[w]}`, the labels `μ vᵢ ∈ {[2u],[2w]}` and `[u+w], [u−w]` have
representatives with a signed zero sum, because `2u = (u+w) + (u−w)` and `2w = (u+w) − (u−w)`.
So the triple `{μ vₗ : ℓ ≠ π(i)}` has a signed zero sum. As `π` is onto, **every** triple of the
four (distinct) markers has one.
*Label step.* Let `[A],[B],[C],[D]` be four distinct nonzero pairs in `ZMod p` (`p` odd) with every
triple signed-zero. From `{A,B,C}`: `[C] ∈ {[A+B],[A−B]}`; same for `[D]`; these two pairs are
distinct (above), so `{[C],[D]} = {[A+B],[A−B]}`. Applying this to the two pairs `[C],[D]` gives
`{[A],[B]} = {[C+D],[C−D]} = {[2A],[2B]}` (with `C = ε(A+B)`, `D = δ(A−B)`: `C ± D ∈ ±2A, ±2B`).
So `σ` maps `{[A],[B]}` onto itself, for **every** two of the four. Then
`σ{[A]} = σ({[A],[B]} ∩ {[A],[C]}) = {[A]}`: `[A]` is fixed, contradicting (M2). ∎

For cyclic `p` the label step already gives a contradiction without (M2): it makes **all four**
pairs fixed, and `σ` has at most one fixed pair. Brute force (`check_labels.py`, `k4occ.py`, odd
`p ≤ 401`): no 4-set of distinct pairs with all triples signed-zero exists at all. In Lean, either
route is short; using (M2) keeps the lemma valid for non-cyclic groups too.

### 2.7 Three acyclic colours, hence a large acyclic set

Definitions (chosen for Lean). A *dicolouring* of a digraph on `V` with `3` colours is
`col : V → Fin 3` together with a potential `ρ : V → ℕ` such that `v → w ∧ col v = col w → ρ w < ρ v`.
(For finite digraphs this is equivalent to "each colour class induces an acyclic digraph", and it
avoids defining cycles.) `Z ⊆ V` is *acyclic* if some `ρ` decreases along every arc inside `Z`.

**Theorem 2.8 (graph theorem, Section 3).** Let `D` be a finite loopless digraph such that every
`Z ⊆ V` spans at most `3|Z|` arcs, and no four vertices are pairwise joined in both directions.
Then `D` has a dicolouring with 3 colours.

**Corollary 2.9.** Some acyclic `Z₀ ⊆ 𝓜` has `3 |Z₀| ≥ q` (largest colour class; pigeonhole).

Both hypotheses hold for `D` on `𝓜` (Lemmas 2.6, 2.7); both are inherited by induced subdigraphs.
Without Lemma 2.7 the corollary is false: the `4 × 4` all-ones matrix gives `D = K4↔` with 12 arcs,
`3z` for `z = 4`, and largest acyclic set `1 < 4/3`.

### 2.8 One triangular minor

Use `rank_ge_of_triangular` on `E2` (rows `NZ p`, columns `Side × NZ p`) with `|S'| + |Z₀|` chosen
entries, **singletons first, then `Z₀` in increasing `ρ`** (ties broken by any injection, as in
`acyclic_part`, via `exists_enum_of_key`):

* singleton `t` (`v = e t ∈ S'`): row `kp v` or `kn v` (whichever `Emat_diag` makes nonzero),
  column `(L, dbl v)`; marker `Q ∈ Z₀`: row `o_Q`, column `(s_Q, k_Q)`.
* Diagonal: nonzero by `Emat_diag` and by the choice of markers.
* Singleton row, later singleton column: zero by `Emat_off` exactly as in `card_le_rank`.
* Singleton row `v`, marker column `k_Q`: the row vanishes unless `[k_Q] ∈ {v, σ v}`
  (`Emat_off` and its `Rrow` twin). But `[k_Q] = μ_Q ∉ S ∋ v` (definition of `𝓜`) and
  `μ_Q ≠ σ v` (M3). Zero.
* Marker row `Q`, later marker column `Q'`: `ρ Q ≤ ρ Q'`, so there is no arc `Q → Q'`, i.e.
  `M Q Q' = 0`.
* Marker rows at singleton columns come later and need nothing.

Hence `rank E2 ≥ |S'| + |Z₀|`, and with `error_rank`: `n ≥ r + |S'| + |Z₀|`.

This replaces E028's "project the row space onto the chosen columns" by a single minor; no rank of
`M` itself is ever needed, only the acyclic class.

### 2.9 The final count

Collect: (i)–(iv) of Lemma 2.1, Lemma 2.2 (`3|S'| + k ≥ 2s + N`), `q + N ≥ t` (M4),
`3|Z₀| ≥ q` (2.9), `n ≥ r + |S'| + |Z₀|` (2.8). Then

    3n ≥ 3r + 3|S'| + q ≥ 3r + (2s + N − k) + (t − N) = 3r + 2s + t − k
       ≥ 12m − 3x − s − 3a − 3b − 2t − 3v − k               (by (i))
       ≥ 12m − (m + 2f + g)                                    (by (ii), (iii), (iv)),

the last step because `m ≥ x + s + 2a + 2b + 2t + 3v` and `2f + g ≥ 2x + 2a + b + k ≥ 2x + a + b + k`.
So `3(4m − n) ≤ m + 2f + g = 3(f + g) + d`, i.e. `4m − n ≤ f + g + ⌊d/3⌋`, and
`H = n + 1 ≥ U − ⌊d/3⌋`. All steps are linear over `ℕ`/`ℤ`: one `omega` call.

Brute force (`check_count.py`): all 22 078 admissible small parameter vectors (`m ≤ 12`) with the
least `n` the constraints allow satisfy the bound; the formula reproduces E028's table
(`p = 3, 5, 7, 9, 15, 23, 25, 49, 343` → `4, 8, 12, 15, 26, 42, 45, 89, 628`).

### 2.10 Verdict on the assembly

Given E022 as stated in 2.3, the lower bound is complete: every step above is proved here, with no
appeal to E023 beyond its choice of the scalar minor (2.5) and no appeal to E028 beyond its
structure. Points that differ from the lab write-ups:

1. The error matrix must contain the **right** marginal too (`margR`, Section 1). Theorem A's Lean
   matrix `Emat` is left-only; E022 is not.
2. `acyclic_part` must be strengthened to count 2-cycles and longer cycles (Lemma 2.2).
3. E028's sentence "a row can have more than three outgoing arcs" is right and matters: the graph
   theorem must be applied through the **induced** arc bound (minimal counterexample), not via a
   maximum-degree hypothesis on `D` itself.
4. The non-cyclic case is out of scope (E022 is stated for cyclic `p`).

## 3. The graph theorem: what is needed, and a self-contained proof

### 3.1 The weakest statement that suffices

Digraphs are finite, loopless, without parallel arcs; digons (`v → w` and `w → v`) are allowed.
`Ĝ` is the underlying simple graph; *connected*, *cut*, *component* refer to `Ĝ`. A
*dicolouring* uses 3 colours and has no monochromatic directed cycle. `K4↔` is the complete
digraph on four vertices (12 arcs).

**Reduction (proof of Theorem 2.8 from Theorem 3.2).** Take a counterexample `D` to Theorem 2.8
with fewest vertices. Both hypotheses pass to induced subdigraphs, so every proper induced
subdigraph is 3-dicolourable. If some `w` had `d⁺(w) ≤ 2`, dicolour `D − w` and give `w` a colour
missing on `N⁺(w)` (Lemma 3.3 below); likewise for `d⁻(w) ≤ 2`. So `d⁺, d⁻ ≥ 3` everywhere. The
arc bound on `Z = V` gives `∑ d⁺ ≤ 3|V|`, so `d⁺(w) = 3` for all `w`, and then `∑ d⁻ = 3|V|`
gives `d⁻(w) = 3`. If `D` were disconnected, its components would be dicolourable separately
(a directed cycle lies in one component). So `D` is connected, 3-diregular, has no `K4↔`, is not
3-dicolourable, and all its proper induced subdigraphs are. Theorem 3.2 says no such `D` exists.

**Theorem 3.2 (the special case needed).** Let `D` be a connected digraph with
`d⁺(v) = d⁻(v) = 3` for every `v`, such that every proper induced subdigraph of `D` is
3-dicolourable. If `D ≠ K4↔`, then `D` is 3-dicolourable.

So yes: the directed Brooks theorem is needed **only for 3-diregular digraphs without `K4↔`**, and
we may even assume vertex-criticality. In a 3-diregular digraph a `K4↔` is a whole component, so
"contains no `K4↔`" and "`≠ K4↔`" agree for connected `D`.

This is the case `Δmax = 3` of the directed Brooks theorem (Mohar 2010; Harutyunyan–Mohar 2011;
four new proofs in Aboulker–Aubian, arXiv 2109.01600, Thm 1.2), restricted to regular digraphs.

**Choice of proof.** Of the four proofs in Aboulker–Aubian:

* §3 (Rabern-style, induction on `k` via a maximal acyclic set) needs the `k = 2` theorem and,
  for `k = 3`, says "Assume first that `k ≥ 3`. Then `T` induces `K_k↔`" where `T ∈ B_{k−1}`;
  for `k = 3`, `B₂` is all symmetric **odd cycles**, so `T` can be `C₅↔, C₇↔, …`, which that
  paragraph does not treat. Probably repairable, but not as written.
* §4 (k-trees) and §5 (Lovász partitions, Lemma 5.2 with obstruction-moving and acceptable
  paths) are long and also induct on `k`, so they need the `k = 2` theorem as well.
* §2 (Lovász's greedy proof) works at `k = 3` directly, needs no induction on `k`, and uses only
  greedy colouring plus connectivity. Its one heavy tool, the block decomposition of `Ĝ − v`,
  can be replaced by an elementary "end-part" argument (3.5).

We therefore prove Theorem 3.2 along §2, specialised to `k = 3`, with: the 2-edge-cut step (§2
(2)) folded into the 2-cut step; vertex-criticality used in place of their Lemma 1.3; the block
tree replaced by end-parts; and the symmetric case (their appeal to the undirected Brooks
theorem) proved by the same end-part argument. Throughout, `D` is as in Theorem 3.2 and, for a
contradiction, **not** 3-dicolourable.

Brute force (`check_brooks3.py`): all labelled 3-diregular digraphs on 5 and 6 vertices (44 and
7570) and 1500 random ones on 5–14 vertices: every one without `K4↔` is 3-dicolourable.

### 3.2 Greedy tools

**Lemma 3.3 (one vertex).** Let `φ` dicolour `D[U]` and `w ∉ U`. If the out-neighbours of `w`
in `U` use at most 2 colours, colour `w` with a missing one: `φ` stays a dicolouring of
`D[U ∪ {w}]`. Same with in-neighbours.
*Proof.* A new monochromatic cycle passes through `w`; the vertex after `w` on it is an
out-neighbour of `w` in `U` with `w`'s colour. (In-neighbours: the vertex before `w`.) ∎

**Lemma 3.4 (ordering).** Let `φ` dicolour `D[U]`, and let `W = V \ U` be nonempty with `Ĝ[W]`
connected, `x ∈ W`. Then `φ` extends to `D[V \ {x}]`.
*Proof.* Colour `W \ {x}` by decreasing `Ĝ[W]`-distance to `x`. When `w` is coloured, its
neighbour on a shortest path to `x` is still uncoloured; it is an out- or in-neighbour of `w`, so
`w` has at most 2 coloured out-neighbours or at most 2 coloured in-neighbours. Lemma 3.3. ∎

**Lemma 3.5 (key lemma, §2 (4)).** Let `x ∈ V` and `u ≠ v` both in `N⁺(x)` or both in `N⁻(x)`.
Then `{u, v}` is a digon, or `Ĝ − {u, v}` is disconnected.
*Proof.* Otherwise colour `u, v` with colour 1 (at most one arc between them: acyclic), extend to
`V \ {x}` by Lemma 3.4 with `U = {u, v}`, `W = V \ {u,v}`. Then `x` has two out- (or in-)
neighbours of colour 1, so its three out- (in-) neighbours use at most 2 colours: Lemma 3.3
colours `x`, and `D` is 3-dicolourable. ∎

### 3.3 Connectivity

Gluing principle (used in 3.6, 3.7(a), 3.7(d)). Let `V = V₁ ∪ V₂`. A directed cycle that meets
both `V₁ \ V₂` and `V₂ \ V₁` must pass from one side to the other and back again. Each passage
goes through a vertex of `V₁ ∩ V₂` or along an arc joining `V₁ \ V₂` to `V₂ \ V₁`. A directed
cycle visits each vertex at most once, so it needs two different such passages. Each gluing step
below shows that no monochromatic cycle can have two.

**Lemma 3.6 (§2 (1)).** `Ĝ` has no cut vertex.
*Proof.* If `Ĝ − c` splits into `C₁ ⊔ C₂` (both nonempty, no edges between), dicolour
`D[C₁ ∪ {c}]` and `D[C₂ ∪ {c}]` (proper, so possible), permute colours to agree at `c`, and glue.
A cycle meeting `C₁` and `C₂` would pass `c` twice. So `D` is 3-dicolourable. ∎

Consequently `Ĝ − w` is connected for every `w`, and for any 2-cut `{u,v}` with sides `C₁, C₂`,
each of `u, v` has a neighbour in each `Cᵢ` (else the other one alone separates).

**Lemma 3.7 (§2 (3), with (2) folded in).** If `Ĝ − {u, v}` is disconnected, there is no arc
between `u` and `v`.
*Proof.* Suppose `u → v` (rename otherwise). Write `V \ {u,v} = C₁ ⊔ C₂`, both nonempty, no edges
between; `Dᵢ = D[Cᵢ ∪ {u,v}]` are proper, hence dicolourable.
(a) *If `D₁, D₂` have dicolourings `φ₁, φ₂` that agree on whether `u, v` share a colour, `D` is
dicolourable.* Permute `φ₂` to agree with `φ₁` on `u` and `v`, glue. A monochromatic cycle meeting
`C₁` and `C₂` passes through both `u` and `v`, so `φ(u) = φ(v)`, and it is `u ⇝ v ⇝ u` with one
segment inside `Cᵢ ∪ {u,v}` and the other inside `Cⱼ ∪ {u,v}` (`i ≠ j`). The segment `v ⇝ u`
lies in some `Dⱼ`; with the arc `u → v` it closes a monochromatic cycle of `Dⱼ`: impossible.
So, renaming `C₁, C₂`: every dicolouring of `D₁` gives `u, v` the **same** colour and every
dicolouring of `D₂` gives them **different** colours.
(b) *`u` has no out-neighbour in `C₂`.* Else `u` has at most 2 out-neighbours in `D₁`; dicolour
`D₁ − u` and colour `u` avoiding them (Lemma 3.3). As `v ∈ N⁺(u)`, `u, v` differ: contradicts (a).
Symmetrically (`v` avoiding its in-neighbours in `D₁`, which include `u`): *`v` has no
in-neighbour in `C₂`.*
(c) *`u` has at most one in-neighbour in `C₂`.* Else `u` has at most one in-neighbour in `D₁`;
dicolour `D₁ − u` and give `u` a colour different from that in-neighbour and from `v`. Then `u`
has no in-neighbour of its colour in `D₁` (Lemma 3.3), and `u, v` differ: contradicts (a).
Symmetrically *`v` has at most one out-neighbour in `C₂`.*
(d) By Lemma 3.6 both `u` and `v` have a neighbour in `C₂`. With (b), (c): the only arcs between
`C₂` and `C₁ ∪ {u,v}` are one arc `c → u` and one arc `v → c'` (`c, c' ∈ C₂`). Dicolour `D[C₂]`
and `D₁`, and permute the colours of `D[C₂]` so that `c` and `u` differ. A monochromatic cycle
meeting both parts would use both crossing arcs, but `c → u` is not monochromatic. So `D` is
3-dicolourable. ∎

### 3.4 End-parts (replacing blocks)

Fix a vertex `y` and put `H = Ĝ − y` (connected by 3.6). A *cut vertex of `H`* is `c` with `H − c`
disconnected. For a reference vertex `ρ` of `H`, an **end-part** is a pair `(c, F)` with `c` a cut
vertex of `H`, `F` a component of `H − c`, and `ρ ∉ F ∪ {c}`.

**Lemma 3.8.** For an end-part `(c, F)`:
(i) every `H`-neighbour of `F` outside `F` is `c`;
(ii) `H − F` is connected;
(iii) `y` has a neighbour in `F`;
(iv) if `F` is minimal by inclusion among end-parts (same `ρ`) contained in a given set `F₀`,
then no vertex of `F` is a cut vertex of `H`.
*Proof.* (i) `F` is a component of `H − c`. (ii) `H − F` is `c` plus the other components of
`H − c`, each joined to `c` (as `H` is connected). (iii) In `Ĝ`, by (i) the neighbours of `F`
outside `F` are among `c, y`. If none is `y`, then `c` separates `F` from `ρ` in `Ĝ`,
contradicting 3.6. (iv) Let `z ∈ F` be a cut vertex of `H` and `K` a component of `H − z` with
`ρ ∉ K` (one exists: `H − z` has at least two components). `H − F` is connected (ii), avoids `z`
and contains `ρ`, so it lies in the component of `ρ`; hence `K ⊆ F \ {z}`. Then `(z, K)` is an
end-part strictly inside `F ⊆ F₀`: contradiction. ∎

**Lemma 3.9 (two end-parts).** Let `(c₁, F₁)`, `(c₂, F₂)` be end-parts (references may differ)
with `F₁ ∩ F₂ = ∅`, no edge between `F₁` and `F₂`, and no cut vertex of `H` in `F₁ ∪ F₂`. Let
`u₁ ∈ F₁`, `u₂ ∈ F₂`. Then `H − {u₁, u₂}` is connected. If moreover `w ∉ F₁ ∪ {c₁}` is not a
cut vertex of `H`, then `H − {w, u₁}` is connected.
*Proof.* `c₁ ∉ F₂` and `c₂ ∉ F₁` (cut vertices). `R = H − F₁ − F₂` is connected: a shortest
path in `H − F₁` (connected, (ii)) from any `r ∈ R` to `c₁` cannot enter `F₂`, whose only exit is
`c₂` (i), without repeating `c₂`. Every `z ∈ F₁ \ {u₁}` reaches `c₁` inside `(F₁ \ {u₁}) ∪ {c₁}`:
take a path in `H − u₁` (connected: `u₁` is not a cut vertex) from `z` to `c₁` and stop at its
first vertex outside `F₁`, which is `c₁` by (i). Same for `F₂ \ {u₂}` and `c₂ ∈ R`.
For `H − {w, u₁}`: every `r ∉ F₁ ∪ {w}` reaches `c₁` in `H − w − F₁` (cut a path in `H − w` at its
first visit to `c₁`; before that it cannot be in `F₁` by (i)), and `F₁ \ {u₁}` reaches `c₁` as
before; `c₁ ≠ w`. ∎

### 3.5 Proof of Theorem 3.2

Recall `D` is connected, 3-diregular, vertex-critical, `≠ K4↔`, and assumed not 3-dicolourable.
"Not a cut" means `Ĝ` minus the pair is connected.

**Case A: some arc `u → v` has no reverse arc `v → u`.**
By 3.7, `{u, v}` is not a cut. Let `N⁺(u) = {v, a, b}`.
*`{v, a}` is a cut with no arc between `v` and `a`.* By 3.5 at `x = u`, `{v, a}` is a digon or a
cut. If a digon, then `u, v ∈ N⁻(a)`; but `{u,v}` is neither a digon (`v ↛ u`) nor a cut,
contradicting 3.5 at `x = a`. So it is a cut, and 3.7 makes it arc-free. Same for `{v, b}`.
Take `y = v`, `H = Ĝ − v`, reference `ρ = u`. Then `a`, `b` are cut vertices of `H`, and `u` is
not (as `{u,v}` is not a cut). Let `F_a` be a component of `H − a` not containing `u`, and `F_b`
one of `H − b` not containing `u`; `(a, F_a)`, `(b, F_b)` are end-parts.
*`F_a ∩ F_b = ∅` and no edge joins them.* If `z ∈ F_a ∩ F_b`, take a path in `H` from `z` to `u`
and its first vertex in `{a, b}`, say `a`. The part from `z` to `a`, followed by the edge `a u`,
avoids `b`, so `z` and `u` lie in the same component of `H − b`: contradiction. Symmetric if `b`
comes first. If `z ∈ F_a`, `z' ∈ F_b` are adjacent, 3.8(i) gives `z' = a`; but `a` is joined to
`u` in `H − b`, so `a ∉ F_b`.
Choose end-parts `F₁ ⊆ F_a` and `F₂ ⊆ F_b` minimal by inclusion (3.8(iv): no cut vertices of `H`
inside). By 3.8(iii), `v` has neighbours `u₁ ∈ F₁` and `u₂ ∈ F₂`. The three neighbours
`u, u₁, u₂` of `v` are distinct and pairwise non-adjacent (3.8(i); `u ∉ F_i ∪ {cᵢ}`), so no two
form a digon. No two form a cut in `Ĝ`: by 3.9, `H − {u₁,u₂}`, `H − {u,u₁}`, `H − {u,u₂}` are
connected, and `v` is still joined to the third of `u, u₁, u₂`.
Now `u ∈ N⁻(v)`. If `u₁` or `u₂` is in `N⁻(v)`, that vertex and `u` are two in-neighbours of `v`;
otherwise `u₁, u₂ ∈ N⁺(v)`. Either way 3.5 at `x = v` is contradicted.

**Case B: every arc lies in a digon.** Then `D` is the symmetric digraph of a cubic graph `Ĝ`,
`N⁺(x) = N⁻(x) = N(x)`, and 3.5 says: any two neighbours of any vertex are adjacent or a cut.
*B1: no pair of vertices is a cut.* Then the three neighbours of any `x` are pairwise adjacent;
each already has degree 3 inside `{x} ∪ N(x)`, so this set is a component: `Ĝ = K4`, `D = K4↔`.
Excluded.
*B2: some `{c, y}` is a cut.* Put `H = Ĝ − y`; `c` is a cut vertex of `H`. Let `K₁, K₂` be two
components of `H − c`. With reference `ρ₂ ∈ K₂`, `(c, K₁)` is an end-part; choose a minimal
end-part `F₁ ⊆ K₁` (reference `ρ₂`). Symmetrically `F₂ ⊆ K₂` (reference `ρ₁ ∈ K₁`). They are
disjoint, not adjacent, and contain no cut vertex of `H` (3.8(iv)). By 3.8(iii), `y` has
neighbours `u₁ ∈ F₁`, `u₂ ∈ F₂`: non-adjacent, and `Ĝ − {u₁, u₂}` is connected (3.9, plus the
third neighbour of `y`). This contradicts 3.5 at `x = y`. ∎

So Theorem 3.2, hence Theorem 2.8 and Corollary 2.9, hold. The proof uses no result from outside
this section. Its ingredients are: greedy extension (3.3), a distance ordering (3.4), gluing of
dicolourings along a cut vertex or a 2-cut (3.6, 3.7), and connectivity bookkeeping (3.8, 3.9).

### 3.6 Notes for formalizing Section 3

* Definitions: `adj : V → V → Prop` irreflexive (`Digraph V` in Mathlib, or a bare relation);
  `Ĝ := SimpleGraph.fromRel adj`; a dicolouring as `col : V → Fin 3` with
  `∀ v, ¬ Relation.TransGen (fun a b => adj a b ∧ col a = col b) v v`. For 2.8 convert a colour
  class to a potential `ρ` (finite + irreflexive `TransGen` ⇒ well-founded; take the height).
* Work with vertex **subsets** `S : Finset V` and `(Ĝ.induce S).Connected` throughout, rather than
  with subgraph types; "cut" = `¬ (Ĝ.induce (S \ {u,v})).Connected`.
* Lemma 3.4 needs `SimpleGraph.dist` in `Ĝ.induce W` and "a vertex at distance `d+1` has a
  neighbour at distance `d`" (Mathlib has `Walk` / `dist` API; the step lemma may need proving).
* The gluing steps (3.6, 3.7(a), 3.7(d)) are the only places that decompose a monochromatic cycle;
  state one lemma: *if every arc between `V₁ \ V₂` and `V₂ \ V₁` in one direction is
  non-monochromatic, a monochromatic `TransGen` cycle stays on one side*, plus the 3.7(a) variant.
* Criticality enters only as "every proper induced subdigraph is 3-dicolourable"; the minimal
  counterexample is a strong induction on `Fintype.card` of the vertex subset.

## 4. Upper bound `H ≤ U − h` in Lean (cyclic `p`)

### 4.1 Definitions agree

* `MAIS.O62Upper.Fits p h := ∃ u v w : Fin h → ZMod p → ℝ, ∀ x y z, ∑ j, w j z * (u j x + v j y)^2 = [x+y=z]`.
* `MAIS.O62.LowerBound.IsExactFitP p H x y V := ∀ a b c, ∑ j, V c j * (x j a + y j b)^2 = [a+b=c]`
  (Theorem A's target). Owen's `Philos.MAIS.O62LowerBound.IsExactFitP` is the same text.
* So `Fits p h ↔ ∃ x y V, IsExactFitP p h x y V`, with `V c j = w j c`: a two-line lemma
  (`⟨u, v, fun c j => w j c, hfit⟩` and back). No other mismatch.
* `FitsConst p h`: width `h + 1`, unit `0` has `(u 0 x + v 0 y)^2 = 1` for all `x, y`;
  `fits_of_fitsConst : FitsConst p h → Fits p (h + 1)`.

### 4.2 Arithmetic

`U − h = 1 + 4m − f − g − h = 2p − 1 − (f + g + h)`. With savings `s = f + g + h`, the target is
`Fits p (2p − 1 − s)`, i.e. `FitsConst p (2p − 2 − s)` then `fits_of_fitsConst`.

### 4.3 Case table (all odd `p ≥ 3`)

| divisors of `p` among 3, 5, 7 | `s` | construction (existing names unless marked) |
|---|---:|---|
| none | 0 | `fitsConst_fourier` |
| 3 | 1 | `fitsConst_of_dvd` with `fitsConst_three : FitsConst 3 3` (`3 + 2(p−3) = 2p − 3`) |
| 5 | 1 | `fitsConst_of_dvd` with `fitsConst_five : FitsConst 5 7` |
| 7 | 1 | `fitsConst_of_dvd` with **`fitsConst_seven : FitsConst 7 11` (missing)** |
| 3, 5 | 2 | `fitsConst_saving_add` (`d₁ = 3, d₂ = 5`) |
| 3, 7 | 2 | `fitsConst_saving_add` (`3, 7`) with `fitsConst_seven` |
| 5, 7 | 2 | `fitsConst_saving_add` (`5, 7`) with `fitsConst_seven` |
| 3, 5, 7 | 3 | `fitsConst_saving_add` at `p = 15` (`3, 5`), then at `p` with `d₁ = 15, d₂ = 7`; this is exactly the proof of `fits_105_of_fitsConst_seven` |

So **no combination lemma for three divisors is needed**: two applications of the two-divisor
`fitsConst_saving_add` do it (15 and 7 are coprime). All the existing lemmas above were compiled by
the previous agent against this project's toolchain with standard axioms only
(`blueprintB/leanchk/upper.log`).

### 4.4 What is missing

1. **`fitsConst_seven : FitsConst 7 11`.** Owen's archive already proves the width-12 fit in Lean:
   `Philos.MAIS.O62Width12.exists_exact_fit_width12 : ∃ x y V, IsExactFitP 7 12 x y V`
   (`.proof-cache/ext/owen/mais-o62-followup/lean/Philos/MAIS/O62Width12.lean`; data checked by
   `decide +kernel`, no `native_decide`; real roots by rational interval arithmetic + IVT). Its
   explicit unit `3` has `x₃ = 0` (all seven entries `([], 1)` in `exx`) and
   `y₃ = (1, −1, 1, −1, 1, 1, −1)` (entries `([[±1]], 1)` in `exy`), read off
   `O62Width12Data.lean`; so `(x₃ a + y₃ b)^2 = 1`. `fitsConst_seven` is then the proof of
   `fitsConst_five` with `Equiv.swap 0 3` on `Fin 12` and `fit_of_roots` in place of `fit_of_sq`
   (~40 lines). Proving `(x₃ a + y₃ b)^2 = 1` needs `rv g₀ k₀ ([], 1) = 0` and
   `rv g₀ k₀ ([[±1]], 1) = ±1`, by `simp` on `rv`'s definition over 49 cases (`fin_cases`).
2. **Owen's modules in the build.** The project's MAIS dependency (Seinari's `mais-lean`) contains
   `Width8Sqrt5` but **not** the width-12 files. They must be added (copied into the project, or
   Owen's package added as a dependency): `O62/PackedPoly` (1102 lines), `O62/EulerJacobi` (81),
   `O62Width12Data` (generated, 120 KB), `Formula`, `Check0..6`, `CheckE`, `Sound`, `Intervals`,
   `Roots`, `O62Width12` (1280 lines together), and `IsExactFitP` (retarget to
   `MAIS.O62.LowerBound.IsExactFitP` instead of importing Owen's 1070-line `O62LowerBound`).
   Owen built them with Lean and Mathlib 4.33.1. Section 4.5 records the initial test on 4.33.0.
   The [current vendored files](Owen/README.md) build with Lean and Mathlib 4.37.1.
3. **The assembly theorem** (~60 lines): `fits_upper : Odd p → 3 ≤ p → Fits p (2p − 1 − f − g − h)`
   by the eight cases of 4.3, then the `Fits ↔ IsExactFitP` bridge.

Nothing else is missing: E028's "one universal row `1²` supplies all constant terms" is what
`FitsConst` + `fitsConst_combine_coprime` already formalize (sharing the constant unit), and
E028 §4's subgroup pull-back is `fitsConst_of_dvd`.

### 4.5 Compile check of Owen's width-12 fit against this project (done)

`build_owen12.sh` (scratch only; `lean -o` into the scratch tree, never `lake build`) compiled
Owen's `PackedPoly`, `EulerJacobi`, `O62Width12Data`, `Formula`, `Check0..6`, `CheckE`, `Sound`,
`Intervals`, `Roots`, `O62Width12` **unchanged** with the original project pin of Lean 4.33.0 / Mathlib
`db584cd`, replacing only Owen's `O62LowerBound` import by a 6-line shim containing the identical
`IsExactFitP` definition (the full `O62LowerBound` pulls in `CMulRank` etc., not needed). All
modules exit 0; total wall time about 2 minutes (kernel `decide` checks ≈ 11 s each);

    'Philos.MAIS.O62Width12.exists_exact_fit_width12' depends on axioms: [propext, Classical.choice, Quot.sound]

So the port is mechanical: copy the 14 files (renaming the namespace if wanted), point
`IsExactFitP` at `MAIS.O62.LowerBound.IsExactFitP`, then write `fitsConst_seven`. For the
unit-3 facts, `∀ a < 7, ent exx 3 a = ([], 1)` and the `exy` row are closed by `decide`, then
`simp [rv, realVal, qeval, peval]` (`qeval _ _ [] = 0`, `qeval _ _ [[±1]] = ±1`, divided by
`max 1 1`).

## 5. Formalization plan

Target statements (cyclic `p`, `m = (p−1)/2`, `f g h` the indicators):

```lean
theorem width_lower_B (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (H : ℕ)
    (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) (h : IsExactFitP p H x y V) :
    1 + 4 * m ≤ H + f + g + (m - f - 2 * g) / 3

theorem width_upper_B (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p) :
    ∃ x y V, IsExactFitP p (1 + 4 * m - f - g - h) x y V
```

Modules, in dependency order. Sizes are new Lean lines, estimated from the Theorem A files.

| module | content | reuses | size | difficulty |
|---|---|---|---:|---|
| `Reduce` (+) | `margR` field / `Reduced2`; proof mirrors `margL` with `x ↔ y` | `Reduce.lean` helpers | 60 | easy |
| `Error2` | `Side`, `Rrow`, `E2`; `error_bound2` (`error_rank` with `C = Side × NZ p`); `E2_eq_rows`; support lemma `Lrow/Rrow` ⊆ `A ∪ (A+A)` (2.4); `Rrow` twins of `Emat_off` | `error_rank`, `Emat_eq_rows`, `Lrow_off` | 200 | easy–medium |
| `Classify` | classes `x s a b t v`; Lemma 2.1 (i)–(iv); `σ` has at most `g` 2-cycles | `component_bound`, `sum_rows_le`, `sum_card_comps`, `card_fixed_le` | 250 | medium |
| `Cycles2` | Lemma 2.2: `3|S'| + k ≥ 2|S| + |S \ σS|` for `S' = acyclicSet σ S` | `Cycles.lean` (`acyclicSet`, `IsCycleMin`, `CycleIn`, `acyclic_part`) | 200 | medium |
| `E022` | the black box (statement 2.3), proved elsewhere | — | — | (other agent) |
| `Markers` | marker choice; (M1)–(M4); the set `𝓜`; `q + N ≥ t`; Lemma 2.5 | `Error2`, `Classify`, `E022` | 200 | medium |
| `Labels` | abstract label structure; Lemma 2.6 (arc count); Lemma 2.7 (no `K4↔`), incl. the `ZMod p` label step | — (pure) | 250 | medium |
| `Dicolour` | Section 3: Lemmas 3.3–3.9, Theorem 3.2, Theorem 2.8, Corollary 2.9 (acyclic class with potential `ρ`) | Mathlib `SimpleGraph.induce`, `Connected`, `dist`, `Relation.TransGen` | 1500–2500 | **hard** |
| `CoreB` | one triangular minor (2.8), final `omega` (2.9) | `rank_ge_of_triangular`, `exists_enum_of_key`, `Emat_diag`, `Emat_off` | 250 | medium |
| `MainB` | `width_lower_B` from `Reduce` + `CoreB` | `Main.lean` pattern | 40 | easy |
| `Owen12` | port Owen's width-12 modules (Section 4.4 item 2) | Owen's archive | 0 new (port) | see 4.5 |
| `Upper` | `fitsConst_seven` (swap `0 3`); `fits_upper` (8 cases); `Fits ↔ IsExactFitP` | `O62Upper`: `fitsConst_*`, `fitsConst_saving_add` | 120 | easy |

Total new Lean: roughly 3 000–4 000 lines, about half of it `Dicolour`.

**Hardest part: `Dicolour`.** Mathlib has no Brooks theorem (undirected or directed) and only
basic `Digraph`. The proof of Section 3 is elementary, but it needs, with vertex **subsets** as the
basic objects: connectivity of `Ĝ.induce S` and how it behaves when one or two vertices are deleted;
components of `Ĝ.induce (S \ {c})`; a distance ordering inside `Ĝ.induce W`; and three gluing
lemmas saying a monochromatic cycle cannot cross a cut vertex, a 2-cut with an arc inside it, or a
two-arc cut with one bichromatic arc. Recommended order: (1) definitions + Lemma 3.3 + the minimal
counterexample shell (Theorem 2.8 from 3.2); (2) Lemma 3.4/3.5 (distance ordering); (3) gluing
lemma, then 3.6 and 3.7; (4) end-parts 3.8–3.9; (5) the two cases of 3.5. Steps (3)–(4) are where
most of the time will go.

**Second hardest: `Classify` + `Cycles2`** (Finset bookkeeping over components and cycles of a
permutation restricted to a set); Theorem A's `counting` and `acyclic_part` show the style.

**Interfaces to fix early.** (a) The exact Lean statement of E022 (2.3), in particular that it
produces an entry of `E2` (both sides) at a column `k` with `pairOf k = σ β`, `β ∈ Q`, in a row of
`Q`. (b) The dicolouring definition (`col` + potential `ρ`, or `TransGen`-irreflexive classes)
shared by `Labels`, `Dicolour` and `CoreB`.

## 6. Open, unproven or corrected steps

Nothing in the cyclic lower bound was found false. Status of each ingredient:

| step | status |
|---|---|
| E022 (local two-pair test) | black box (2.3) here; proved on paper in [BLUEPRINT-B-E022.md](BLUEPRINT-B-E022.md), reviewed in R3. |
| `margR` (right marginal) | missing from `Reduced`; easy mirror of `margL`. Needed because E022's entry may be on the right side. |
| Lemma 2.1–2.2 counting, (M1)–(M4) | proved here; Lemma 2.2 needs a stronger `Cycles` lemma than `acyclic_part`. |
| six labels per row, `≤ 3z` arcs | proved here (2.4–2.6), robust to all label coincidences; checked by brute force. |
| no bidirected `K4` | proved here (2.7); for cyclic `p` the label step alone is contradictory. |
| directed Brooks | needed only for connected, 3-diregular, vertex-critical digraphs `≠ K4↔`; full self-contained proof in Section 3 (no appeal to the literature). |
| triangular minor + count | proved here (2.8–2.9) with one minor instead of E028's projection argument; count checked by brute force. |
| upper bound | everything exists except `FitsConst 7 11` and Owen's width-12 modules in the build (4.4–4.5). |

Corrections and cautions relative to the sources:

1. E028/E023 treat the error matrix as containing both marginals (correct); Theorem A's Lean
   `Emat` contains only the left one, so it must be widened (Section 1).
2. Aboulker–Aubian §3, case `k = 3`, treats the induced component `T ∈ B₂` as `K₃↔`; `B₂` also
   contains symmetric odd cycles of length `≥ 5`. Not used here; Section 3 follows §2 instead.
3. E028 §2 "rank `M ≥ ⌈q/3⌉`" is used only through an acyclic colour class; this blueprint uses the
   class directly in one triangular minor, so `rank M` itself never appears.
4. Non-cyclic groups are out of scope (E022 is stated for cyclic `p`; R2 §4.2).

Scripts (all `python3 -I`, in [`assembly/`](assembly/)):
`check_labels.py` (label arithmetic, odd `p ≤ 401`), `k4occ.py` (no K4 label quads, `p ≤ 401`),
`check_digraph.py` (random marker digraphs: arc bound, no `K4↔`, 3-dicolourable),
`check_count.py` (final inequality chain), `check_brooks3.py` (Theorem 3.2 on all 3-diregular
digraphs with 5–6 vertices and random ones up to 14). Owen's width-12 fit is now vendored in `Owen/` and compiled with the project (`O62Width.width_upper`).
