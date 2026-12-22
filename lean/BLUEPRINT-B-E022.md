# Blueprint for Lemma E022 (the two-pair leak), Lean-ready

Status (2026-12-22): steps 1–4 done. Sections 1–3: statement, coincidences, plan. Section 4: basic facts, Case A
(proved, all coincidence cases), two numerical tests. Section 5: Case B tree (proved down to OB4). Section 6: OB4
(proved, no cubic). **E022 is proved on paper; not yet formalized in Lean.** Independent review [`../reviews/R3-E022.md`](../reviews/R3-E022.md):
sound; its one fixable point (S1, H-conn missing from the Lean shape in §1) and its cosmetic points are fixed here.
Scripts: [`e022/`](e022/). `coinc.py`, `coinc2.py` and `naming.py` need only Python 3. The others need
numpy, scipy and sympy. Run them as `python3 -I e022/<script>.py`. Saved outputs and solutions are in `e022/out/`.

## 1. Setting and exact statement

**Data.** `Q = {[a],[b]}`, `A = {a, −a, b, −b}` (four distinct nonzero frequencies, since `a ≠ ±b`, `p` odd).
Rows `j : Fin 7`. Per row, eight complex numbers and one real number:

* left: `x j = X j a`, `y j = X j b`; right: `u j = Y j a`, `v j = Y j b`;
* `X j (−a) = conj (x j)`, `X j (−b) = conj (y j)`, `Y j (−a) = conj (u j)`, `Y j (−b) = conj (v j)`;
* `τ j = X j 0 + Y j 0 ∈ ℝ` (only this sum occurs: for `k ≠ 0`, `Lrow j k = ∑_{t ∉ {0,k}} X j t X j (k−t) + 2 τ j X j k`
  and `Rrow j k = ∑_{t ∉ {0,k}} Y j t Y j (k−t) + 2 τ j Y j k`).

Write `L j : A → ℂ` and `R j : A → ℂ` for these left and right vectors.
Coefficients `cA = c a`, `cB = c b : Fin 7 → ℂ`; `c (−a) = conj ∘ cA`, `c (−b) = conj ∘ cB`. Pairing `⟨d, w⟩ = ∑ j, d j * w j`.

**Hypotheses.**

* (H-exp) For `o ∈ {a, b}` and `k, l ∈ A`: `∑ j, c o j * (L j k * R j l) = if k = o ∧ l = o then 1 else 0`.
  32 equations; those for `−a, −b` are their conjugates (by the reality of `L, R, c`) and need not be listed.
* (H-ind) The seven vectors `T j = (L j k * R j l)_{(k,l) ∈ A × A} ∈ ℂ^16` are linearly independent.
* (H-cov) `∀ j, cA j ≠ 0 ∨ cB j ≠ 0`. (H-conn) `∃ j, cA j ≠ 0 ∧ cB j ≠ 0`. H-conn **is used**, in §5.4 D5 (it
  supplies OB4's O-mix). Review R3 (S1) notes that D5 could instead close that subcase with a 3-row `leak_core`.
* (H-elig) `3a ≠ 0`, `3b ≠ 0`, not (`[2a] = [b]` and `[2b] = [a]`); names chosen so that `[2b] ∉ Q` (naming N;
  always possible, checked in `naming.py`).
* (H-kill), the negated conclusion. Let `K = {w : Fin 7 → ℂ | ⟨cA,w⟩ = ⟨conj cA,w⟩ = ⟨cB,w⟩ = ⟨conj cB,w⟩ = 0}`.
  The four columns `ML2a j = Lrow j (2a)`, `MR2a j = Rrow j (2a)`, `ML2b j = Lrow j (2b)`, `MR2b j = Rrow j (2b)`
  (explicit formulas in §2) all lie in `K`. That is 16 complex equations. The columns `−2a, −2b` add nothing:
  `E(o, −k) = conj E(−o, k)`.

**Conclusion.** `False`. Equivalently, some output `o ∈ {±a, ±b}`, side `s ∈ {L, R}` and column `k ∈ {2a, 2b}` (so
`[k] = σ[a]` or `σ[b]`) have `∑ j, c o j * (Lrow or Rrow) j k ≠ 0`. This is the content of `e022` in
BLUEPRINT-B-assembly.md §2.3.

**Lean shape (abstract, in the style of `Leak.lean`).** Unknowns `x y u v cA cB : Fin 7 → ℂ`, `τ : Fin 7 → ℝ`, and
six case constants `d₁ d₂ t₁ t₂ s₁ s₂ ∈ {0,1}` (§2) entering only through
`ML2a = x² + 2τ(d₁y + d₂ȳ) + 2x̄(t₁y + t₂ȳ)`, `ML2b = y² + 2ȳ(s₁x + s₂x̄)`, and `MR2a`, `MR2b` (the same with
`x,y ↦ u,v`). Hypotheses H-exp, H-ind, H-cov, H-conn, H-kill; conclusion `False`. (`τ` real is not needed by the proof; R3, S3.)
§3 suggests the proof needs much less of the `2a` column than this.

**What the downstream supplies (Lean names in `O62Width/Core.lean`, `Reduce.lean`).**

| hypothesis | source | new glue needed |
|---|---|---|
| 7 rows | `h7 : (rows B c Q).card = 7`; `Fin 7 ≃ rows B c Q` | equivalence |
| support in `{0} ∪ A` | `component_bound hE b₀`, second part (`7 < 8`) | none |
| H-exp | `exp_rows hE ho` evaluated at `(k,l) ∈ A × A` | evaluation lemma |
| H-ind | `hE.ind` restricted to `rows` (as inside `component_bound`); then restrict to `A × A` (rows vanish elsewhere) | small lemma |
| reality | `h.conjX`, `h.conjY` (at `k = 0` they make `X j 0`, `Y j 0` real), `hE.real` | none |
| H-cov | `mem_rows` (with `c_ne_zero_iff`) | none |
| H-conn | `mem_comps`, `mem_comp` (`ReflTransGen (PR B c)` inside a 2-element component gives `PR β₁ β₂`) | small lemma |
| H-elig | `hfix` via `sigma_eq_iff` / `three_mul_eq_of_fixed`; `hswap`; naming by swapping `β₁, β₂` | small lemma |
| column formulas | generalize `Lrow_eq` / `Lrow_double` to support `{0, ±a, ±b}` (§2); copy for `Rrow` | new lemma |
| H-kill ⇐ ¬conclusion | `E2` analogue of `Emat_eq_rows` | copy |

E022 does **not** use `W`, `bil`, `margL` or `margR`: it is a statement about the 7 rows and `c` alone (as the
leak lemma 2c is). `margR` is needed only downstream to define `E2`. The *tightness of each output support*
(`|S_o| + 1 = r_x(S_o) + r_y(S_o)`) is proved inside `Component.lean` (`Good`, `supp_subset_and_good`) but not
exported by `component_card`. (Superseded: the final proof, §5–§6, does not use tightness; see §5.1.)

## 2. Coincidences among the labels

Labels: `0, ±a, ±b, ±2a, ±2b, ±(a+b), ±(a−b), ±3a, ±3b`. Every coincidence is a relation `γa + δb = 0`, `|γ|, |δ| ≤ 6`.
Up to the symmetries `a ↦ −a`, `b ↦ −b`, `a ↔ b`, write `s, o` for the two labels in either order. Brute force
(`coinc.py`, `coinc2.py`): all odd `p ≤ 101` (composite included), all eligible pairs, 40814 ordered configurations.

| relation | label coincidences it creates | smallest `p` (alone) | smallest prime | effect on the doubled columns |
|---|---|---|---|---|
| `2s = ±o` ("D", `σ[s] = [o]`) | `[2s]=[o]`, `[s−εo]=[s]`, `[s+εo]=[3s]` | 7 (11) | 7 | `Lrow(2s)` gains `2τ·X(2s)`, an offset at a label of `Q` |
| `3s = ±o` ("T") | `[3s]=[o]`, `[2s]=[s−εo]` | 7 (17) | 7 | `Lrow(2s)` gains `2·X(−s)·X(3s)` |
| `4s = ±o` (`σ²[s]=[o]`) | `[s+εo]=[3s]`-type: `a+b=−3b`, `a−b=−3a` | 7 (17) | 7 | none |
| `2s = ±3o` | `[2s]=[3o]` | 7 (13) | 7 | none |
| `3s = ±3o` (`3 ∣ p`) | `[3a]=[3b]` | 9 (21) | none | none |
| `5s = 0` (`5 ∣ p`; `s` in the swap 2-cycle) | `[2s]=[3s]` | 15 (25) | none | none |

"Alone" = first `p` where it is the only relation. Several at once (first `p`): D+T+`4s`+`2s=±3o` (7; only
when `7 ∣ p`), D+`4s`+`3s=±3o` (9), T+`4s`+`2s=±3o` (11), T+`4s` (13), `5s=0`+T, `5s=0`+`2s=±3o`+`3s=±3o`,
`4s`+`3s=±3o` (15). Excluded for eligible pairs: `s = ±o`, `2s, 4s = 0` (`p` odd), `3s = 0`
(fixed pair), `2s = ±o` with `2o = ±s` (the swap), `2s = ±o` with `3s = ±o` (gives `5s = 0`, then the swap),
`3s = ±o` with `3o = ±s` (gives `5s = 0`, again the swap).

**Doubled columns, all cases** (verified symbolically for every configuration above, all four sign choices of
`(a,b)`; `coinc.py` prints `formula check: OK`). Only `t, k−t ∈ {±a,±b}` or the offset contribute, so:

    Lrow(2a) = x² + 2τ·X(2a)·[2a ∈ ±b] + 2x̄·X(3a)·[3a ∈ ±b]
    Lrow(2b) = y² + 2ȳ·X(3b)·[3b ∈ ±a]            (no offset: [2b] ∉ Q by naming N)

`Rrow` is the same with `X ↦ Y`. Columns `−2a, −2b` are the conjugates. Under naming N the possible
`(d₁,d₂,t₁,t₂,s₁,s₂)` (`d`: `2a = ±b`; `t`: `3a = ±b`; `s`: `3b = ±a`), from `naming.py`:

| case | tuples | smallest `p` | example `(p,a,b)` |
|---|---|---|---|
| G, generic | all zero | 13 | (13,1,5) |
| D | `d₁` or `d₂` | 9 | (9,1,2), (11,1,2) |
| T | `t₁`/`t₂` or `s₁`/`s₂` (both doubles outside `Q`, so the names can put T on `a`) | 11 | (11,1,3), (11,3,1) |
| D+T | `(d₁,s₂)` or `(d₂,s₁)` | 7 | (7,1,2); only when `7a = 0`, i.e. `Q = {[p/7·k],[2p/7·k]}` |

At most one of `d, t` is nonzero, at most one of `s₁, s₂`, and `t, s` are never both nonzero. The H-exp and H-ind
systems do not depend on the case (`A` has four distinct elements); only H-kill does.

## 3. Proof plan

**Basic facts (routine).** (i) `cA, conj cA, cB, conj cB` are independent (they produce independent targets), so
`dim K = 3`. (ii) `K` is spanned by the 12 unmatched products `w^{kl} = (L j k · R j l)_j`, `k ≠ l`, and
`⟨c o, w^{kk}⟩ = [k = o]`. (iii) The left columns `x, x̄, y, ȳ ∈ ℂ⁷` are independent, and so are the right
columns (each `e_o` is in the row span). (iv) No row has `L j = 0` or `R j = 0` (else `T j = 0`).
Put `X₀ = span{x, x̄, ȳ}`, `Y₀ = span{u, ū, v̄}`, the column spans without label `b`. Then `⟨cB, π·ρ⟩ = 0` for all
`π ∈ X₀`, `ρ ∈ Y₀` (products `L k · R l` with `k, l ≠ b`), while `⟨cB, y·v⟩ = 1`.

**Case A: `y` and `v` have no zeros on the 7 rows. Routine, uses only the two `2b` columns.**
Then `y·Y₀ ⊆ K` (unmatched products) has dimension 3, so `K = y·Y₀`; likewise `K = v·X₀`. From `ML2b ∈ K`:
`ρ := ML2b / y ∈ Y₀`; from `MR2b ∈ K`: `π := MR2b / v ∈ X₀`. Expand `π·ρ` with `ML2b = y² + 2ȳx'`,
`MR2b = v² + 2v̄u'` (`x' ∈ span{x,x̄}`, `u' ∈ span{u,ū}`; `x' = u' = 0` unless T sits on `b`). It equals
`yv + 2x'·(ȳv/y) + 2u'·(yv̄/v) + 4(x'v̄/y)(ȳu'/v)`. Each quotient lies in `Y₀` or `X₀`, because `ȳv, x'v̄ ∈ K = y·Y₀`
and `yv̄, ȳu' ∈ K = v·X₀`. So `⟨cB, π·ρ⟩ = 1`, but also `= 0`. This replaces E021's cross-term step
(E021 L297–309) and needs neither tightness nor H-cov/H-conn. It works for any `x', u'` in those spans, the
cross-term coefficients included, and the two sides need not share them.

**Case B: `y` or `v` vanishes somewhere. The real difficulty.** `K ≠ y·Y₀` now. Follow E021 §4 (L233–296) with
`Z = zeros(y)`, `T = supp(y)`, `l` = rank of the right rows on `T`. The side swap `(x,y,cA,cB) ↔ (u,v,...)`
is a literal symmetry of the abstract hypotheses, so WLOG `Z ≠ ∅`.

* `l = 4` is impossible: `y·Y₀` would be all of `K` but vanish on `Z`, contradicting (iv)+(ii). `l ≥ 2`. Short.
* `l = 3`: `zeros(v) = Z` (E021 L256–270). Its "fixed direction" and real-generator arguments are medium
  difficulty. `|Z| ≤ 3`. If `|Z| = 3`, output `a` lives on the three pure rows, and **`leak_core` in `Leak.lean`
  applies verbatim** with the `2a` column on those rows. If `|Z| = 2`, output `b` vanishes on `Z` (needs the
  "multiplication lower bound": the pair-`a` projections span ≥ 3 dimensions); then repeat Case A on `T` with
  `K' = {h ∈ K : h|_Z = 0} = y·Y₀ = v·X₀` (dimension 2).
* `l = 2`: one output support of at most 4 rows has a pure side (right pure at `b` if `|Z| = 3`, left pure at
  `a` if `|T| = 3`). For 3 rows this is again `leak_core`. **For 4 rows it is E019's four-row obstruction (E019
  L83–118), the hardest piece:** a real-linear map `T` with `z² = T(zb)`, the real cubic
  `Im(z² · conj(T z)) = 0` having at most 3 real directions, row scaling, and a 2+2 split. No Lean analogue yet.

**Where the `2a` column enters.** Only through `cA, conj cA` on an output-`a` support contained in `Z`, where
`y = 0`. So the offset (case D) and the cross term (case T on `a`) vanish there, and the `2a` input is just
`⟨cA, x²⟩ = ⟨conj cA, x²⟩ = 0` on pure rows. (E022 L70–72; R1 §4.2 agrees.)
**What the sources contribute.** E021 §4: the case tree for B and the pairing idea, which is Case A.
E019 L69–118: the ≤4-row pure obstruction; its 3-row half is `leak_core`, its 4-row half is new.
Theorem A's `Leak.lean`: reusable as is.

**Next steps (proposed).** Step 2: write Case A in full (short), with the basic facts. Step 3: the B case tree to
the point where only the 4-row obstruction is left. Step 4: the 4-row obstruction. Look for a proof without
the cubic first. Test numerically whether its 4-row subcase can occur under the other constraints.

## 4. Basic facts and Case A

Notation. Vectors are `Fin 7 → ℂ`, `w·w'` is the entrywise product, `⟨d, w⟩ = ∑ j, d j * w j` (bilinear, no
conjugation). For `k, l ∈ A` put `w^{kl} = (L j k * R j l)_j`. Outputs: `c_a = cA`, `c_{−a} = conj cA`, `c_b = cB`,
`c_{−b} = conj cB`, so `K = {w | ∀ o ∈ A, ⟨c_o, w⟩ = 0}`.

### 4.1 Basic facts

* **(F0) All four expansions.** For `o ∈ {a,b}`, conjugating H-exp at `(k,l)` and using `conj (L j k) = L j (−k)`,
  `conj (R j l) = R j (−l)` gives `⟨c_{−o}, w^{−k,−l}⟩ = [k = l = o]`. So `⟨c_o, w^{kl}⟩ = [k = l = o]` for all
  `o, k, l ∈ A`. (In Lean this is `hE.exp` at `negK o` directly.)
* **(F1) `dim K = 3`.** The `c_o` (`o ∈ A`) are independent: if `∑ λ_o c_o = 0`, pairing with `w^{oo}` gives
  `λ_o = 0` by F0. So `w ↦ (⟨c_o, w⟩)_{o∈A}`, `ℂ⁷ → ℂ⁴`, is onto and its kernel `K` has dimension `7 − 4 = 3`.
  This is the only place where "7 rows" (saving) enters.
* **(F2) Products.** `⟨c_o, w^{kl}⟩ = [k = l = o]` (F0). So every unmatched product `w^{kl}`, `k ≠ l`, lies in `K`,
  and `⟨c_o, w^{kk}⟩ = [o = k]`. (Also `K = span{w^{kl} : k ≠ l}` by H-ind, not needed below.)
* **(F3) Column independence.** Pairing F0 at `k = o`: `∑ j, (c_o j · L j o) • R j = e_o` in `ℂ^A`. So the rows
  `R j` span `ℂ^A`, the `7 × 4` matrix has rank 4, and its columns `u, ū, v, v̄` are independent. Likewise
  `x, x̄, y, ȳ`.
* **(F4) Conjugation symmetry; columns `−2a, −2b` add nothing.** `{c_o}` is closed under `conj`, hence so is `K`
  (`⟨c_o, conj w⟩ = conj ⟨c_{−o}, w⟩`). For real tables `Lrow j (−k) = conj (Lrow j k)`: substitute `t ↦ −t`
  in the sum and use `conjX` and the reality of `X j 0`, `Y j 0`. `Rrow` likewise. Then
  `E(o, −k) = ⟨c_o, conj Lrow(k)⟩ = conj E(−o, k)`. As `o` runs over all of `A`, the kills at `k ∈ {2a, 2b}`
  are equivalent to the kills at `±2a, ±2b`.
* **(F5) Naming.** `[2s] ≠ [s]` for `s ∈ Q` (`2s = s` forces `s = 0`; `2s = −s` forces `3s = 0`). Eligibility
  excludes `[2a] = [b] ∧ [2b] = [a]`, so some pair `β ∈ Q` has `σβ ∉ Q`; name it `[b]`. In Lean: for `|Q| = 2`,
  `sigma β ∈ Q ↔ sigma β = β'` by `hfix`, and `hswap` gives such a `β`. The conclusion of `e022` (`∃ β ∈ Q, …`) is
  symmetric in the two pairs, so the naming costs nothing. The representatives `a = kp β₁`, `b = kp β₂` are
  fixed. The signs of the coincidences go into `d, t, s` (§2), not into a WLOG.
* **(F6)** No row has `L j = 0` or `R j = 0` (else `T j = 0`, against H-ind). Not used in Case A.

### 4.2 Case A: `y j ≠ 0` and `v j ≠ 0` for every row

**Used:** the 7 rows (F1), F0, F3 (in A3/A4), naming N, and the two kills `ML2b ∈ K`, `MR2b ∈ K` (8 of the 16 kill equations).
**Not used:** H-ind, H-cov, H-conn, the `2a` columns, `τ`.

By §2 under naming N, `ML2b = y·y + 2ȳ·x'` and `MR2b = v·v + 2v̄·u'` with `x' = s₁x + s₂x̄`, `u' = s₁u + s₂ū`.
The cases G, D and T-on-`a` have `x' = u' = 0`. T-on-`b` and D+T have one `sᵢ = 1`. The proof uses only
`x' ∈ span{x, x̄}` and `u' ∈ span{u, ū}`, so it covers all four cases at once, with arbitrary coefficients that
may differ between the two sides. Put `X₀ = span{x, x̄, ȳ}` and `Y₀ = span{u, ū, v̄}`.

* **A1.** `⟨cB, π·ρ⟩ = 0` for `π ∈ X₀`, `ρ ∈ Y₀`. Bilinear; on spanning vectors `π·ρ = w^{kl}` with
  `k, l ∈ {a, −a, −b}`, and F2 gives `[k = l = b] = 0`.
* **A2.** `⟨cB, y·v⟩ = ⟨cB, w^{bb}⟩ = 1`.
* **A3.** `y·Y₀ = K`. `y·u = w^{b,a}`, `y·ū = w^{b,−a}`, `y·v̄ = w^{b,−b}` lie in `K` (F2). `w ↦ y·w` is injective
  (`y` has no zero) and `u, ū, v̄` are independent (F3), so `dim (y·Y₀) = 3 = dim K` (F1).
* **A4.** `v·X₀ = K`. The same argument with `x·v = w^{a,b}`, `x̄·v = w^{−a,b}`, `ȳ·v = w^{−b,b}`.
* **A5.** `ML2b ∈ K = y·Y₀`, so `ML2b = y·ρ` with `ρ ∈ Y₀`. `MR2b ∈ K = v·X₀`, so `MR2b = v·π` with `π ∈ X₀`.
* **A6.** Four more memberships from F2 and A3/A4:
  `ȳ·v = w^{−b,b} = y·ρ₁`; `x'·v̄ ∈ span{w^{a,−b}, w^{−a,−b}}`, so `x'·v̄ = y·ρ₂` (`ρ₁, ρ₂ ∈ Y₀`);
  `y·v̄ = w^{b,−b} = v·π₁`; `ȳ·u' ∈ span{w^{−b,a}, w^{−b,−a}}`, so `ȳ·u' = v·π₂` (`π₁, π₂ ∈ X₀`).
* **A7.** The following entrywise identity holds as a polynomial identity (`caseA_sym.py`: `True`):
  `(y² + 2ȳx')(v² + 2v̄u') = yv·yv + 2u'·y·(yv̄) + 2x'·v·(ȳv) + 4(ȳu')(x'v̄)`.
  Substitute A5 on the left and A6 on the right:
  `yv·(ρ·π) = yv·(yv + 2u'·π₁ + 2x'·ρ₁ + 4π₂·ρ₂)`. Since `y·v` has no zero entry, cancel it in each entry:
  `ρ·π = y·v + 2u'·π₁ + 2x'·ρ₁ + 4π₂·ρ₂`.
* **A8.** Pair with `cB`. The left side gives `0` by A1. On the right, `⟨cB, y·v⟩ = 1` (A2). The other three
  terms give `0` by A1, since `u' ∈ Y₀`, `x' ∈ X₀`, `π₁, π₂ ∈ X₀` and `ρ₁, ρ₂ ∈ Y₀`. So `0 = 1`. ∎

The membership claims in A1, A3, A4 and A6 (which `(k,l)` each product is, and that it is unmatched, or not `(b,b)`
in A1) are checked mechanically in `caseA_sym.py`.
**Numerical check of A3.** Drop all kills and keep `|y j|, |v j| ≥ 0.2·‖row‖` by a penalty (`numtests.py nonezf`).
Without kills the system does not depend on `(p,a,b)`. 9 of 10 starts give exact solutions of H-exp: residual
≤ 1e-14, `|V| ≤ 5.6`, connected supports 7/7/7 or 7/3/3. On each, `y·Y₀` has rank 3 (singular-value ratio
0.14–0.55) and `max |⟨c_o, y·Y₀⟩| ≤ 4e-15`, so `K = y·Y₀`. **So Case A is not vacuous**: zero-free saving expansions exist; they
just cannot kill both `2b` columns.
**Lean.** Linear algebra on `Fin 7 → ℂ` with `Pi` multiplication. `dim K` comes from rank–nullity for the
surjection `ℂ⁷ → ℂ⁴`. `y·Y₀` is the image of `Y₀` under the injective linear map `w ↦ y * w`. Then
`Submodule.eq_of_le_of_finrank_le`. A7 is a `ring` identity followed by `mul_left_cancel₀` in each entry. No
division, no case split on the coincidences. Estimate 150–250 lines.

### 4.3 Numerical tests (R1's model `r1_vp.py`; annealed Tikhonov ending at `λ = 0`; genuine = residual
`< 1e-9`, `|V| < 1e3`, `σ_min(T) > 1e-4`)

**(a) Only the `2b` columns killed, both sides.** Max weight `≤ 53` in every genuine solution (`numtests.py only2b`, 10–12 starts each, seed 3):

| `(p,a,b)`, case | genuine | zeros of `y`, `v` in every genuine solution | supports a/b/overlap |
|---|---|---|---|
| (11,3,1) T-on-`b` | 12/12 | 3 and 3, same rows | 3/7/3 (10), 3/4/0 (2) |
| (17,1,5) G | 10/12 | 3 and 3, same rows | 3/4/0 (10) |
| (13,1,5) G, (9,1,2) D | 8/10 each | 3 and 3, same rows | 3/4/0 (8) |
| (7,1,2) D+T | 10/10 | 3 and 3, same rows | 3/7/3 (8), 3/4/0 (2) |

G and D have the same `2b`-only system, since D changes only the `2a` column. Connected `2b`-only solutions
appear only when `2b` carries a cross term (T-on-`b`, D+T).

No genuine solution has `y` and `v` zero-free, as Case A predicts. Structure (`p7left.py zeros|leaf|four`, at
`(11,3,1)`):
* **Connected solutions (3/7/3):** `Z(y) = Z(v) = supp(cA)`, `|Z| = 3`, right rank on `T` `l = 3`. This is the
  "l = 3, |Z| = 3" leaf of §3, which `leak_core` closes with the `2a` column.
* **Disconnected solutions (3/4/0):** output `a` sits on 3 pure-`a` rows. Output `b` sits on the other 4 rows,
  pure at `b` on both sides (left and right rank 2), and `⟨cB, v²⟩ = ⟨c̄B, v²⟩ = 0` holds there (≤ 1e-14).
  This support is not tight (`4 > 2 + 2 − 1`), so it does not contradict E019's four-row obstruction. But it
  shows that obstruction really needs tightness (right rank 3). H-conn excludes these solutions, and so does
  `leak_core` at `2a` on the `a` side.

**(b) Only the left marginals killed, at `±2a, ±2b`** (`numtests.py left`, 10 starts each, seed 4). **The claim
is false at `p = 7`.**

| `(p,a,b)`, case | genuine | best residual | max weight there | reading |
|---|---|---|---|---|
| (7,1,2) D+T | **1/10** | 2.4e-15 | 1.5 (`σ_min` 0.41) | **exact solution** |
| (11,1,2) D | 0/10 | 2.7e-8 | 2.4e4 | limit (weights blow up) |
| (11,3,1) T | 0/10 | 4.2e-7 | 2.0e4 | limit |
| (13,1,5), (17,1,5) G | 0/10 | 2.0e-6 | 8.2e4 | limit (same system) |
| control (5,1,2) swap | 8/8 | 1.4e-15 | 0.8 | exact, as expected |

The `p = 7` solution (`p7left.py left`) is connected: `cA` uses all 7 rows, `cB` uses 5, and they overlap in
5 rows. All 16 left entries `E(o, L·)` (`o ∈ A`, columns `±2a, ±2b`) are ≤ 8e-16. The right entries are 0.16–1.6. `y` and `v` vanish on the
same 2 rows, and `cB` vanishes there. **So `margR`/`Rrow` cannot be dropped** (at least not for `7 ∣ p`, `Q` the
two pairs `{[p/7], [2p/7]}`). Away from `7 ∣ p`, only limits were found in these short runs. That is evidence,
not proof.

### 4.4 What this changes for Case B

* The connected `2b`-only solutions sit exactly in the `l = 3, |Z| = 3` leaf. So the `2a` column is needed there,
  in the form `leak_core` uses, which confirms §3.
* Tightness of the output supports is genuinely needed in the `l = 2` leaf (see the 3/4/0 solutions). So in Case B
  it must be exported from `Component.lean` or re-derived; H-cov/H-conn alone do not give it directly. (Superseded
  in §5.1: the tree gets the needed rank from H-conn instead, and never uses tightness.)
* The `p = 7` left-only solution sits in the `l = 3, |Z| = 2` leaf (`p7left.py leaf`: `l = 3`; `cB = 0` on `Z`). There E021 pairs the left
  and right `2b` columns on `T`. So that leaf must use both sides, and the D+T case has to be handled in it.
* Plan for step 3: the `l = 3, |Z| = 2` leaf is "Case A on `T` with `K' = {h ∈ K | h|_Z = 0}`" once `cB|_Z = 0`
  and `dim K' = 2` are shown. Check whether A1–A8 go through verbatim on `T`. `K' = y·Y₀ = v·X₀` should replace A3/A4.

## 5. Case B: `y` or `v` has a zero

### 5.1 Setup, the side swap, the case tree, tightness

Notation. `I = Fin 7`. `Z = {j | y j = 0}`, `T = I \ Z`, `Z' = {j | v j = 0}`, `T' = I \ Z'`.
`l = dim span{R j | j ∈ T}` is the right rank on `T`, and `l' = dim span{L j | j ∈ T'}` is the left rank on `T'`.
`P_a`, `P_b` are the tensor entries in `{a,−a}²` and `{b,−b}²`. `τ|_{P}` is the projection to `P`, and
`M_a = span{e_a⊗e_a, e_{−a}⊗e_{−a}}` is the matched plane of `a`. The involution `r ↦ r̃`, `r̃(k) = conj r(−k)`
on `ℂ^A` fixes every `L j` and every `R j` (reality).

**Side swap.** Map `(x, y, u, v) ↦ (u, v, x, y)` and keep `c` and `τ`. Then `w'^{kl} = w^{lk}`, so H-exp
(`⟨c_o, w^{kl}⟩ = [k = l = o]`) is invariant. H-ind is invariant (transposing tensors is a linear isomorphism).
H-cov, H-conn and the naming are untouched. H-kill swaps `ML2a ↔ MR2a` and `ML2b ↔ MR2b`, with the same constants
`d, t, s` and the same `τ` (§2: `Rrow` is `Lrow` with `X ↦ Y`). So the hypothesis set is invariant, and the swap
exchanges `(Z, l) ↔ (Z', l')`. In Lean: one `wlog`, discharged by the lemma itself applied to `(u, v, x, y)`.

**Tree.** By §5.2, `l = 4 ⟺ Z = ∅`, and likewise `l' = 4 ⟺ Z' = ∅`.
* `Z = Z' = ∅`: Case A (§4.2).
* `min(l, l') = 2`: swap so that `l = 2`; see §5.4.
* Otherwise `l, l' ∈ {3, 4}`, not both 4: swap so that `l = 3`. §5.3 shows `l' = 3` and `Z' = Z`.

**H-tight (statement).** For each `o ∈ A` with support `S_o = {j | c_o j ≠ 0}`:
`|S_o| + 1 = rx(S_o) + ry(S_o)`, where `rx(J) = dim span{L j | j ∈ J}` and `ry` is the same with `R`. The `≥`
half always holds (Sylvester: `e_o⊗e_o = ∑_{S_o} c_o j L j ⊗ R j` has rank 1; `sylvester` in `Component.lean`).
The `≤` half is the equality case of the component lemma for each output support: `Good x y Ω Ω (supp (c o) I)`
from `supp_subset_and_good` / `good_of_connected`. Here `rrk` with `U = V = Ω` equals `frk`, because the rows
live on `Ω`. Exporting it would need a theorem `component_good`: if `I.card < 2 * O.card`, then
`∀ o ∈ O, Good x y (omega O) (omega O) (supp (c o) I)`.
**The tree below never uses H-tight.** The one place E021/E019 use it, the 4-row support of §5.4, gets the rank
it needs from H-conn + H-ind + Sylvester (§5.4). So nothing new has to be exported. This corrects my step-2
report, which said tightness must be exported.

### 5.2 `2 ≤ l`, and `l = 4 ⟺ Z = ∅`

* **(B1) `K` is nonzero at every row.** For `j ∈ I`, F6 gives `L j ≠ 0` and `R j ≠ 0`. Pick `k` with `L j k ≠ 0`.
  Then `L j (−k) = conj (L j k) ≠ 0`. Pick `l` with `R j l ≠ 0`. One of `w^{kl}`, `w^{−k,l}` is unmatched and
  nonzero at `j`, and it lies in `K` (F2).
* **(B2) `e_b, e_{−b} ∈ span{R j | j ∈ T}`, so `l ≥ 2`.** F0 for output `b` at `k = b` gives
  `∑ j, (cB j * y j) • R j = e_b`, and the terms with `j ∈ Z` vanish. Output `−b` at `k = −b` gives
  `∑ j, (conj cB j * conj (y j)) • R j = e_{−b}`, with the same vanishing.
* **(B3) `dim (y·Y₀) = l − 1`.** `w ↦ y·w` is injective on vectors supported on `T`, so
  `dim (y·Y₀) = rank{u, ū, v̄}|_T`. The four restricted columns have rank `l` (column rank = row rank). And
  `v|_T ∉ span{u, ū, v̄}|_T`: otherwise `v = αu + βū + γv̄` on `T` puts every `R j` (`j ∈ T`) in the hyperplane
  `r(b) = αr(a) + βr(−a) + γr(−b)`, which does not contain `e_b`, against B2. So the rank is `l − 1`.
* **(B4) `l = 4 ⟹ Z = ∅`.** By B3, `y·Y₀ ⊆ K` (F2) has dimension 3 = `dim K`, so `K = y·Y₀`. That vanishes on
  `Z`, so `Z = ∅` by B1. Conversely `Z = ∅ ⟹ l = 4` by F3.
* **(B5) `l ≤ 3 ⟹ |Z| ≥ 2`.** `Ann = {t ∈ ℂ^A | ∀ j ∈ T, ∑_k R j k * t k = 0}` is nonzero. It lies in the
  `a`-plane by B2, and it is `~`-closed because the `R j` are `~`-fixed. So it contains a fixed vector
  `t = (s, s̄, 0, 0)` with `s ≠ 0`. Contract F0 for output `a` on the right with `t`:
  `∑_{j ∈ Z} (c_a j * (R j · t)) • L j = s • e_a`, since rows in `T` drop out. Output `−a` gives
  `s̄ • e_{−a}` the same way. So `span{L j | j ∈ Z} ⊇ {e_a, e_{−a}}`, and `|Z| ≥ 2`.
* **(B6) Multiplication bound, used in §5.3–5.4.** Let `J ⊆ I` be such that rows outside `J` have zero `P_a`
  projection. Then `dim span{T j|_{P_a} | j ∈ J} ≥ 3`. Proof: the span contains `M_a` (project the `±a`
  expansions). If it were exactly `M_a`, each `T j|_{P_a} = (x j, x̄ j) ⊗ (u j, ū j)` would have
  `x j ū j = 0`, hence be `0`, and the span would be `0`. The same holds for `P_b` with `y, v`.

Lean: B1–B4 are finrank arguments on `Fin 7 → ℂ` and `A → ℂ`. B5 needs the "fixed vector in a `~`-closed
subspace" step, which is short: take `t + t̃` or `I•(t − t̃)`.

### 5.3 `l = 3` (after the swap). Proved; the `|Z| = 3` leaf uses `leak_core` with the `2a` column

Write `K_Z = {h ∈ K | h|_Z = 0}`. Symbolic steps are checked in `caseB_sym.py` (all `True`).
* **C1.** `y·Y₀ ⊆ K_Z` (F2), and `dim (y·Y₀) = 2` (B3). `K|_Z ≠ 0` (B1, `Z ≠ ∅`), so `dim K_Z ≤ 2`. Hence
  `K_Z = y·Y₀`, and `K|_Z = span{g}` is one-dimensional with `g j ≠ 0` for every `j ∈ Z` (B1).
* **C2. `Z ⊆ Z'`.** `|Z| ≥ 2` (B5). On `Z`, `y = 0`, so `x j ≠ 0` (F6). Suppose `v j₀ ≠ 0` for some `j₀ ∈ Z`.
  The unmatched products `x·v`, `x̄·v` restrict on `Z` to `αg` and `βg`, and at `j₀` both `α, β ≠ 0`. Then for
  every `j ∈ Z`, `x j v j = α g j ≠ 0`, and `x j / x̄ j = α/β`. So `xu = (α/β)·x̄u` and `x̄ū = (β/α)·xū` are in
  `span{g}` on `Z`, as are `xv, x̄v, xv̄, x̄v̄`, and all entries with left label `±b` vanish there. So
  `T j = g j • μ` (`j ∈ Z`) for one fixed `μ`, and two rows of `Z` give dependent tensors, against H-ind.
  Hence `v = 0` on `Z`.
* **C3. `l' = 3`, `Z' = Z`.** `Z' ⊇ Z ≠ ∅` gives `l' ≤ 3` (B4, swapped). `l' ≠ 2` (tree), so `l' = 3`, and C2
  swapped gives `Z' ⊆ Z`.
* **C4. `|Z| ≤ 3`.** On `Z`, `L j = (x j, x̄ j, 0, 0)` and `R j = (u j, ū j, 0, 0)`, so `T j` lives on `P_a`. The
  `Z × 4` matrix with columns `xu, xū, x̄u, x̄ū` (restricted to `Z`) has independent rows (H-ind), so its rank is
  `|Z|`. Its two unmatched columns lie in `span{g}`, so the rank is `≤ 3`. With B5: **`|Z| ∈ {2, 3}`; `|Z| = 1`
  cannot occur.**
* **C5. `|Z| = 3`.** `S_Z = span{T j | j ∈ Z}` has dimension 3 inside `P_a`. Its projection to the unmatched
  entries `(a,−a), (−a,a)` has rank `≤ 1` (both columns lie in `span{g}`), so its kernel, of dimension `≥ 2`
  and inside `M_a`, is all of `M_a`. So `e_a⊗e_a = ∑_{j∈Z} λ j • T j`, and by uniqueness of coefficients (H-ind)
  `cA = λ`: `cA = 0` off `Z`. **Apply `leak_core`** (`Leak.lean`) with `Z = {j₁,j₂,j₃}`, `aᵢ = x jᵢ`,
  `bᵢ = u jᵢ`, `cᵢ = cA jᵢ`:
  `h1`: `⟨cA, w^{aa}⟩ = 1`; `h2`: `⟨cA, w^{a,−a}⟩ = 0`; `h3`: `⟨cA, w^{−a,a}⟩ = 0`; `h4`: `⟨cA, w^{−a,−a}⟩ = 0`
  (all F0, with `cA = 0` off `Z`).
  `E1`: `⟨cA, ML2a⟩ = 0` (kill), and `ML2a j = x j²` on `Z`, because every extra term of ML2a has a factor `y` or `ȳ`
  (§2, `caseB_sym.py`). `E2`: `⟨conj cA, ML2a⟩ = 0` (the kill for `c_{−a}`). This covers D and T-on-`a`.
  Lean glue: an enumeration `Z ≃ Fin 3`, plus `Finset.sum_subset` to drop rows where `cA = 0`.
* **C6. `|Z| = 2`.** (i) *Fixed directions on `T`.* `W = span{R j | j ∈ T}` has dimension 3 and contains
  `e_{±b}` (B2). Its projection to the `a`-plane has kernel `span{e_{±b}}`, so its image is one-dimensional,
  `~`-closed, and spanned by some `(ζ, ζ̄)`. So `u j = λ j ζ` with `λ j ∈ ℝ` on `T`. Swapping (`l' = 3`, `T' = T`)
  gives `x j = μ j ξ` with `μ j ∈ ℝ`. (ii) *`cB = 0` on `Z`.* On `T`, `T j|_{P_a} = μ j λ j • τ_T` with
  `τ_T = (ξ,ξ̄)⊗(ζ,ζ̄)`. By B6 (`J = I`) the projections span `≥ 3` dimensions. `Z` gives at most 2 and `T` at most
  1, so the two `Z`-projections and `τ_T` are independent. Projecting output `b` to `P_a`:
  `∑_{j∈Z} cB j • T j|_{P_a} + (∑_{j∈T} cB j μ j λ j) • τ_T = 0`, hence `cB j = 0` for `j ∈ Z`.
  (iii) *`dim K' = 2`* for `K' = K_Z`: `K' = y·Y₀` (C1), and swapped `K' = v·X₀`.
  (iv) *A1–A8 on `T`.* A1 and A2 are unchanged. A3 and A4 become `K' = y·Y₀ = v·X₀`. In A5 and A6 the six
  vectors `ML2b, MR2b, ȳv, x'v̄, yv̄, ȳu'` lie in `K` and vanish on `Z` (`caseB_sym.py`), so they lie in `K'`
  and have the same representations. A7 holds entrywise. Cancel `y j v j ≠ 0` on `T` (`Z' = Z`) to get
  `ρπ = yv + 2u'π₁ + 2x'ρ₁ + 4π₂ρ₂` on `T`. A8: `cB = 0` on `Z`, so `⟨cB, ·⟩` only sees `T`, and
  `0 = ⟨cB, ρπ⟩ = 1`. Since `x', u'` are arbitrary as before, **all of G, D, T and D+T are covered.**

### 5.4 `l = 2` (after the swap). Reduced to `leak_core` (3 rows) or OB4 (4 rows)

B6 in the form used here: if `M_a ⊆ span{T j|_{P_a} | j ∈ J}`, then that span has dimension `≥ 3`, so `|J| ≥ 3`.
This holds when `c_{±a}` vanish off `J`, or when rows outside `J` have zero `P_a`-projection. Likewise for `b`.
* **D1.** `span{R j | j ∈ T} = span{e_b, e_{−b}}` (B2, `l = 2`). So `u = 0` on `T`, and `v j ≠ 0` on `T` (F6).
  On `Z`, `L j = (x j, x̄ j, 0, 0)` with `x j ≠ 0`.
* **D2. `|Z|, |T| ≥ 3`.** `T`-rows have zero `P_a`-projection (`u = 0`), so B6 applies with `J = Z`. `Z`-rows have
  zero `P_b`-projection (`y = 0`), so B6 for `b` applies with `J = T`. As `|Z| + |T| = 7`, `(|Z|, |T|)` is
  `(3, 4)` or `(4, 3)`.
* **D3. `|Z| = 3`.** The three `Z`-projections to `P_a` are independent (D2). Projecting output `b` to `P_a` gives
  `∑_{j∈Z} cB j • T j|_{P_a} = 0`, so `cB = 0` on `Z`. Then `S_b ⊆ T` and `3 ≤ |S_b| ≤ 4` (B6 for `b`). The right
  side on `S_b` is pure at `b`. `MR2b = v² + 2v̄u' = v²` on `T` (`u' ∈ span{u, ū}` is `0` there), so the kills read
  `∑_{S_b} cB v² = ∑_{S_b} conj cB · v² = 0`.
  *`|S_b| = 3`:* `leak_core` with `aᵢ = v jᵢ`, `bᵢ = y jᵢ`, `cᵢ = cB jᵢ`. `h1`–`h4` are
  `⟨cB, w^{bb}⟩ = 1`, `⟨cB, w^{−b,b}⟩ = ⟨cB, w^{b,−b}⟩ = ⟨cB, w^{−b,−b}⟩ = 0` (F0; the factors appear in swapped order,
  but products commute). `E1`/`E2` are the two kills. *`|S_b| = 4`:* this is OB4 with `i = b`, `z = v`,
  `Q = L`, `d = cB`.
* **D4. `|T| = 3`.** This is the mirror image: the `T`-projections to `P_b` are independent. Projecting output `a`
  to `P_b` gives `cA = 0` on `T`. So `S_a ⊆ Z` with `3 ≤ |S_a| ≤ 4`, the left side is pure at `a`, and
  `ML2a = x²` on `Z` (C5). *`|S_a| = 3`:* `leak_core` exactly as in C5. *`|S_a| = 4`:* OB4 with `i = a`,
  `z = x`, `Q = R`, `d = cA`.
* **D5. The extra input OB4 needs (O-mix), from H-conn.** In D3 with `S_b = T`: suppose `x = 0` on `T`. Then
  `T`-rows are pure at `b` on both sides (`T j ∈ P_b`), while `Z`-rows have zero `P_b`-projection. The `P_b`-part
  of output `a` gives `∑_{j∈T} cA j • T j = 0`, so `cA = 0` on `T` (H-ind). Now `supp cA ⊆ Z` and
  `supp cB ⊆ T` are disjoint, against H-conn. So some `L j` (`j ∈ T`) has a nonzero `a`-component. D4 is the
  same argument with `v` on `Z`.

**Lemma OB4 (four-row obstruction; proved in §6.3).** Data: a 4-element index set `S`, a label `i`,
and for `j ∈ S`: `z j ∈ ℂ`, `Q j : A → ℂ` with `Q j (−k) = conj (Q j k)`, and `d j ∈ ℂ`. Put
`P j = z j e_i + conj (z j) e_{−i}`.
* (O-exp) `∀ l ∈ A`: `∑_{j∈S} d j z j Q j l = [l = i]` and `∑_{j∈S} d j conj(z j) Q j l = 0`;
* (O-kill) `∑ d j z j² = 0` and `∑ conj(d j) z j² = 0`;
* (O-supp) `d j ≠ 0` and `z j ≠ 0` for all `j ∈ S`;
* (O-mix) some `Q j l ≠ 0` with `l ∉ {i, −i}` (equivalently `rank{Q j} = 3`; `≥ 2` and `≤ 3` are automatic, by
  O-exp and Sylvester);
* (O-ind) the four tensors `P j ⊗ Q j` are independent.

Conclusion `False`. **Which hypotheses are really needed.** The 3/4/0 solutions of §4.3 satisfy O-exp, O-kill,
O-supp and O-ind (tensor singular values 1.38, 1, 1, 0.29) but have `Q` pure (`rank 2`). So **O-mix is necessary**,
and it is exactly what E019's proof uses ("a nonzero real column from a frequency outside `i`"). O-ind is kept
because it is free here; step 4 should check whether the proof needs it.

### 5.5 Numerical sanity check of the tree (`classify.py`)

I re-found the genuine solutions of §4.3 (same seeds) and put each into its leaf. On each, I checked every claim of
§5.2–5.4 that does not use the kills. These claims follow from H-exp, H-ind and reality alone (plus H-conn for D5),
so they must hold on every solution, killed or not. Rank tolerance `1e-7`.

| solutions | leaf | connected | # | claims checked (all pass) |
|---|---|---|---|---|
| `nonezf` (13,1,5) | Case A | yes | 9 | B2, B4, B5, A3 (`K = y·Y₀`) |
| `left` (5,1,2) control | Case A | yes | 6 | B2, B4, B5, A3 |
| `left` (5,1,2) control | `l = 2`, `(|Z|,|T|) = (3,4)`, `|S_b| = 4` | yes | 2 | B2, B4, B5, D1, D2, D3 (`cB = 0` on `Z`), D5 (O-mix) |
| `left` (7,1,2) | `l = l' = 3`, `|Z| = 2` | yes | 1 | B2, B4, B5, C1, C2/C3 (`Z = Z'`), C4, C6(i) fixed directions, C6(ii) `cB = 0` on `Z`, C6(iii) `K' = y·Y₀ = v·X₀` |
| `only2b` (11,3,1), (7,1,2) | `l = l' = 3`, `|Z| = 3` | yes | 18 | B2, B4, B5, C1, C2/C3, C4, C5 (`cA = 0` off `Z`) |
| `only2b` all five configs | `l = 2`, `(3,4)`, `|S_b| = 4` | no (3/4/0) | 30 | B2, B4, B5, D1, D2, D3 |

66 solutions in total, all 66 pass every claim that applies, and no solution lands outside the tree.
The leaves `l = 2` with `|T| = 3`, and `l = 2` with a 3-row support, were not reached by these searches. They are
covered by the proofs only. The two connected `l = 2` solutions (`p = 5`, the swap control, left kills only) are
OB4 configurations without the right kill `⟨cB, v²⟩ = 0`. They are consistent with OB4 but do not test it.

### 5.6 Status of §5 and Lean estimate

**Proved (paper):** 5.1 (swap WLOG, tree), 5.2, 5.3 (all of `l = 3`), and 5.4 down to OB4. That makes E022 true
whenever OB4 is. The 2a column is used only in C5 and D4 (`leak_core`, left side) and the 2b columns in C6 and D3,
with both sides used in C6. Used: H-exp, H-ind, H-conn (D5 only), reality, the kills, naming N. Not used: H-tight,
H-cov, `τ`'s reality.
**Lean estimate for §5 (excluding OB4):** B1–B6 about 250 lines (finrank on `Fin 7 → ℂ` and `A → ℂ`; the
`~`-fixed-vector step). C1–C6 about 400 (C6(iv) reuses the Case A lemma stated for a coordinate subset with
`K'`). D1–D5 about 200. Two `leak_core` instantiations about 80. The `wlog` swap and the tree about 80. Total
about 1000 lines, plus Case A (150–250) and OB4 (step 4, unknown; E019's proof involves a real cubic).
Recommendation: state Case A once for a row subset `T` with a subspace `K'` and the hypotheses A3/A4 as
inputs, so §4.2 and C6 share it.

## 6. OB4, the four-row obstruction

### 6.1 Falsification search (`ob4_search.py`): no solution, only limits

OB4 on its own, with no ambient network. Unknowns: `z, q, r ∈ ℂ⁴` (`Q j = (q j, q̄ j, r j, r̄ j)` on `(i, −i, o, −o)`)
and `d ∈ ℂ⁴`. O-exp and O-kill are 10 complex equations, all **linear in `d`**: `M d = e₁` with rows
`zq (= 1), zq̄, zr, zr̄, z̄q, z̄q̄, z̄r, z̄r̄, z², z̄²` (`= 0`). The last row is the conjugate of `∑ conj(d) z² = 0`.
`d` is eliminated by least squares, with annealed Tikhonov ending at `λ = 0`. Each row `(z j, q j, r j)` is
normalized, which fixes the joint real row scaling. Penalties enforce O-mix (`∑|r j|² ≥ 0.2`) and
`|z j| ≥ 0.05`, and in the "with O-ind" runs also `σ_min(normalized tensors) ≥ 0.05`. **Exact** means: residual
`< 1e-12`, `max|d| < 1e3`, `min|d|/max|d| > 1e-3`, and every penalty margin met.

| runs | starts | exact | best residual | `max|d|` there | at the best point |
|---|---|---|---|---|---|
| without O-ind (seeds 11, 12) | 300 | 0 | 2.0e-5 | 2.0e5 | `min|z| = 0.050`, `∑|r|² = 0.200` (both at their floor), `σ_min(T) ≈ 8e-6` |
| with O-ind (seeds 21, 22) | 300 | 0 | 1.45e-3 | 45 | all three constraints at their floor |

No run got below `1e-6`. The near-solutions are limits: weights blow up and the solver presses against
`z → 0`, `r → 0` (loss of O-mix) and, without O-ind, dependent tensors. §6.3 proves that no solution exists even
without O-ind and without `d j ≠ 0`.

### 6.2 Reduction

**Gauge and naive count.** The symmetries are: per-row real scaling `(z j, Q j, d j) ↦ (α z j, α Q j, d j/α²)`
(4 real), a phase in the `i`-plane `(z, q) ↦ (e^{iθ} z, e^{−iθ} q)` (every zero equation stays zero, `zq` is
fixed), and a phase `r ↦ e^{iθ'} r` (1 each). The unknowns are 32 real (`z, q, r, d`), 26 after gauge. The
equations are 20 real. **A naive count predicts a 6-dimensional family of solutions, yet there are none**, so the
obstruction is structural (§6.3), not a matter of counting.

**Lemma R (eliminating `d`).** Let `C = span{q, q̄, r, r̄} ⊆ ℂ⁴` (the column span of `[Q j l]`), and assume
`z j ≠ 0`.
1. O-exp's second half says `d ⊥ z̄·C` (`⟨d, z̄·Q(l)⟩ = 0` for all `l`). If `dim C = 4` then `z̄·C = ℂ⁴` and
   `d = 0`, against `⟨d, zq⟩ = 1`. So `dim C ≤ 3`. The rows `Q j` span `e_i`, `e_{−i}` (O-exp and its conjugate),
   and by O-mix one more vector, so `dim C ≥ 3`. Hence **`dim C = 3`**.
2. `d ≠ 0`, and `z̄·C` (dimension 3, since `z̄` has no zero) lies inside `ann(d)` (dimension 3). So
   **`ann(d) = z̄·C`**: a vector `w` has `⟨d, w⟩ = 0` iff `w ∈ z̄·C`.
3. `C` is conjugation-closed, so `C = ker φ` for a **real** `φ ∈ ℝ⁴`, `φ ≠ 0` (if `φ` spans `C^⊥` then so does
   `φ̄`; take `φ + φ̄` or `i(φ − φ̄)`). Put `ψ j = φ j z j / z̄ j`. Then `w ∈ z̄·C ⟺ φ(w/z̄) = 0`, and
   `z·w ∈ z̄·C ⟺ ψ(w) = 0` (`ob4_proof_check.py` (a)).
4. The remaining equations of O-exp and O-kill now read:
   (R1) `zq̄ ∈ z̄C`: `ψ(q̄) = 0`; (R2) `zr, zr̄ ∈ z̄C`: `ψ(r) = ψ(r̄) = 0`; (R3) `z² ∈ z̄C`: `ψ(z) = 0`;
   (R4) `z̄² ∈ z̄C`: `φ(z̄) = 0`, so `φ(z) = 0` (`φ` is real); (R5) `⟨d, zq⟩ = 1` forces `zq ∉ z̄C`: `ψ(q) ≠ 0`.
   Conversely, R1–R5 with `dim C = 3` give a `d` (it spans `ann(z̄C)`, normalized so `⟨d, zq⟩ = 1`), and
   `d j ∝ φ j / z̄ j`.

So OB4 is equivalent to the infeasibility of R1–R5 together with `C = ker φ`, `dim C = 3`. Counting R as written:
18 + 3 real unknowns against 14 real equations and one inequation. The system is still underdetermined.

### 6.3 Proof of OB4 (no cubic)

**Key identity.** `ψ(z̄) = ∑ φ j (z j / z̄ j) z̄ j = ∑ φ j z j = φ(z)` (`ob4_proof_check.py` (a)).

**Proof.** Work in Lemma R's notation; suppose R1–R5 hold.
1. `ψ(z̄) = φ(z) = 0` by the key identity and R4.
2. `ψ` is not a multiple of `φ`, because `ψ(q) ≠ 0 = φ(q)` (R5, `q ∈ C`). So `N = ker φ ∩ ker ψ` has dimension 2.
3. `N` contains `q̄` (`φ(q̄) = 0` since `q̄ ∈ C`; `ψ(q̄) = 0` by R1), and `z` (R4, R3), and `z̄` (R4 and step 1).
4. `φ` is real, so `conj(N) = ker φ ∩ ker ψ̄`. It contains `q`, `z̄` and `z`.
5. If `z, z̄` are linearly independent, then `N = span{z, z̄} = conj(N)`, both being 2-dimensional. So
   `q ∈ conj(N) = N` and `ψ(q) = 0`, against R5.
6. If `z̄ = λ z`, then `z j / z̄ j = 1/λ` for all `j` (`z j ≠ 0`), so `ψ = φ/λ` and `ψ(q) = φ(q)/λ = 0`, against R5. ∎

**What OB4 really uses.** O-exp (both halves, plus its conjugate for `e_{−i}`), O-kill (both), `z j ≠ 0`, and
O-mix, only through `dim C ≥ 3`. Not used: O-ind, `d j ≠ 0`, R2 (`r` enters only through `dim C`). The row count
4 is essential: step 2 of Lemma R needs `dim (z̄·C) = 3 = 4 − 1`. The 3/4/0 solutions have `dim C = 2`, and there
`ann(d) ≠ z̄C`, which is consistent.
**Instances (§5.4).** D3: `i = b`, `z = v`, `Q = L` on `S_b = T` (`q = y`, `r = x`), `d = cB`. O-exp is F0 for
output `b` at entries `(l, b)` and `(l, −b)`. O-kill is the two `MR2b` kills (`= v²` on `T`). `z ≠ 0` is D1.
O-mix is D5. D4: `i = a`, `z = x`, `Q = R` on `S_a = Z` (`q = u`, `r = v`), `d = cA`, with the `ML2a` kills.
**Paper-only steps:** none beyond finite-dimensional linear algebra. The identity and the membership
equivalences are checked symbolically (`ob4_proof_check.py` (a)). 600 random starts (§6.1) find no
counterexample. 2000 random instances with `dim C = 3` all leave a residual `≥ 0.41` in `M d = e₁`
(`ob4_proof_check.py` (b)), which is a weak sanity check only.
**Lean estimate for OB4:** about 150–200 lines. The pieces are: `dim C = 3` (finrank of a column span, the
`ann(d) = z̄·C` dimension squeeze via `Submodule.eq_of_le_of_finrank_le`), a real generator of `C^⊥` (the
`~`-closed-subspace lemma of B5, reused), `ψ` and the identity (`Finset.sum_congr` + `field_simp`), and the 2-case
end via `finrank` of `N` and `conj(N)`.

### 6.4 Status

**E022 is proved on paper**, subject to review: Case A (§4.2), the Case B tree (§5.1–5.4), with its leaves closed
by `leak_core` (Theorem A's `Leak.lean`, unchanged) and OB4 (§6.3). E019's real-cubic argument is not needed.
Total Lean estimate: Case A 150–250, §5 about 1000, OB4 150–200, plus the downstream glue of §1. Roughly 1400–1600
lines.
