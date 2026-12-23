# A $7p/4-O(1)$ lower bound for exact modular addition in quadratic neural networks

*A general lower bound for MAIS-O62, checked in Lean*

**Lorenzo Vella**, with GPT-6.3 Astra (Codex) and Claude Opus 5.5 · December 2026

> **Status, read this first.**
> - **Theorem A** (about $7p/4$) is **checked in Lean 4**: `O62Width.width_lower` in [lean/](lean/), stated with Owen's `IsExactFitP` as in #94, no `sorry`, standard axioms only. The Lean proof follows the paper proof module by module ([lean/BLUEPRINT-A.md](lean/BLUEPRINT-A.md)).
> - **Theorem B** (about $11p/6$). Its **lower bound for cyclic $p$ is a complete paper proof, not yet in Lean.** Its key lemma, E022, now has a self-contained proof ([lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md), written for formalization), which an independent review found sound ([R3](reviews/R3-E022.md)). The rest of the argument was read independently in [R2](reviews/R2-E021-E028.md). E022 is stated only for cyclic $p$; for non-cyclic groups, including $\mathbb F_7^r$, it must first be restated and reproved. Its **upper bound** for cyclic $p$, $H(p)\le 2p-1-(f+g+h)$, is **checked in Lean 4** (`O62Width.width_upper`).
> - **Theorem C** (structure of minimum circuits at $p=5$) is **checked in Lean 4**. It extends results of Owen and Claude Opus, who proved $H(5)=8$ first.
> - **Theorem D** (single-frequency neurons, every odd $p$) is **checked in Lean 4** (`O62Width.Pure`, added December 23). If every active neuron's left table is single-frequency, $H\ge 2p-1-\mathbf 1_{3\mid p}$; so when 5 or 7 divides $p$, every minimum circuit mixes frequencies on both inputs. The paper proof (E006) was in the first release. The Lean proof is new.
> - The argument behind Theorem A generalizes **Mitchell Owen and Claude Opus's proof that $H(7)=12$**, from October 2026. The lab derived it without having seen that proof, but the method is theirs first.
> - The mathematics was produced by AI systems. See [Provenance](#9-provenance).

## 1. Results

Fix an odd $p=2m+1$. A width-$H$ network computes
$$f(a,b)=\sum_{j=1}^{H} V_j\ \big(u_j(a)+v_j(b)\big)^2\in\mathbb R^p,$$
with real lookup tables $u_j,v_j:\mathbb Z/p\to\mathbb R$, real output columns $V_j$ and no free bias. [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) asks for the least $H=H(p)$ with $f(a,b)=e_{a+b}$, the one-hot vector of $a+b$, for all inputs. The problem page gives $p-2\le H(p)\le 2p-1$. The upper bound is the Fourier circuit with four neurons per frequency pair and one constant neuron.

Write $f=\mathbf 1_{3\mid p}$, $g=\mathbf 1_{5\mid p}$, $h=\mathbf 1_{7\mid p}$, $U=1+4m-f-g$ and $d=m-f-2g$.

**Theorem A** ([E021](lab/homes/phase/experiments/E021-growth/PROOF.md); Lean 4: [`O62Width.width_lower`](lean/O62Width/Main.lean)). For every odd $p\ge3$,
$$H(p)\ \ge\ 1+4m-\left\lfloor\frac{m+f}{2}\right\rfloor\ \approx\ \tfrac74\ p .$$

**Theorem B** ([E028](lab/homes/phase/experiments/E028-colors/PROOF.md), paper proof; for non-cyclic $G$ it assumes Lemma [E022](lab/homes/phase/experiments/E022-leakage/PROOF.md), which is proved for cyclic $p$ in [lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md)). For every finite abelian group $G$ of odd order $2m+1$, with $f,g,h$ now counting the subgroups of order $3,5,7$ in the character group, the least width for addition in $G$ satisfies
$$U-\lfloor d/3\rfloor\ \le\ H(G)\ \le\ U-h .$$
For cyclic $p$ the lower bound is about $\tfrac{11}{6}p$. For $G=\mathbb F_7^r$ the two sides meet:
$$H(\mathbb F_7^{r})=1+\tfrac{11}{6}\ (7^r-1),\qquad\text{for example }H(\mathbb F_7^{\ 2})=89 .$$
The upper bound shares one constant neuron across all subgroups of order 3, 5 and 7, each running a minimum circuit for that order. For order 7 it uses Owen's width-12 certificate. For cyclic $p$ the upper bound is checked in Lean ([`O62Width.width_upper`](lean/O62Width/Upper.lean)): it combines Seinari's Lean constructions for orders 3 and 5 and his constant-sharing lemma with Owen and Claude Opus's Lean width-12 fit at $p=7$.

**Theorem C** (Lean 4, [Scope.lean](lab/proofs/Scope.lean)). At $p=5$:
1. If every left table is single-frequency (an offset plus one cosine and sine pair), the minimum width is 9, not 8. A 9-neuron circuit exists in which every table is single-frequency.
2. Every exact 8-neuron circuit has at least 3 neurons that mix both nonconstant frequency pairs in both input tables, and 3 is attained.

Owen and Claude Opus's width-8 circuit has exactly three mixed neurons ([MAIS #2, October 12](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820)); it is the example that attains 3. Part 2 shows that every minimum circuit needs at least that many.

So no minimum-width circuit at $p=5$ can be read one frequency per neuron. A search for "pure Fourier neurons" would miss all of them.

**Theorem D** ([E006](lab/homes/phase/experiments/E006-cycles/PROOF.md), paper proof; Lean 4: [`O62Width.Pure`](lean/O62Width/Pure/Main.lean)). Call a table *pure* if it is a constant plus at most one cosine and sine pair: its Fourier transform vanishes at every nonzero frequency outside one pair $\pm k$. Otherwise it is *mixed*. A neuron is *active* if its output column is not zero. For every odd $p\ge3$:
1. (`pure_width`) If every active neuron has a pure left table, then $H\ge 2p-1-f$. The right tables are unrestricted.
2. (`mixed_both_sides`, `mixed_of_minimal`) If $5\mid p$ or $7\mid p$, every exact circuit of width at most $2p-1-(f+g+h)$, and so every minimum circuit, has an active neuron with a mixed left table, and an active neuron, possibly a different one, with a mixed right table.
3. (`mixed_indispensable`) At those widths, the neurons with pure left tables cannot be refitted on their own: no output weights that vanish on every neuron with a mixed left table give an exact circuit. The same holds on the right.

Part 2 follows from part 1 because the upper bound of Theorem B, $2p-1-(f+g+h)$, is below $2p-1-f$ exactly when 5 or 7 divides $p$. So mixing is forced at $p=5,7,15,21,25,35,\dots$ At $p=5$, Theorem C says more. At $p=9$ the pure bound is 16, which equals $H(9)$ (#102), so nothing is forced there. At a prime $p\ge11$ the pure bound is $2p-1$, so mixing is forced exactly if $H(p)\le 2p-2$, which is open. The bound in part 1 is attained at $p=5$: E007's 9-neuron circuit is pure on both sides (restated in Lean as `pure_satisfiable`).

What Theorem D does not say. It concerns exact circuits at or below the best known width. It does not say how many neurons are mixed, or that any single mixed neuron is needed: part 3 only rules out refitting with every mixed neuron of one side removed. At a minimum width, removing any neuron already prevents an exact refit. Part 3 says more only at widths not known to be minimal, from $p=15$ on. Theorem D does not settle MAIS-O62's question 4.3, the unrestricted minimum width, and it says nothing about MAIS-O6's Conjecture 4.9, which concerns widths $H\ge 2p-1$.

### How the bounds compare

| $p$ | Owen (Lean) | Seinari (Lean) | **Theorem A** | **Theorem B** | Best known circuit |
|---:|---:|---:|---:|---:|---:|
| 7 | 12† | 12 | 12 | 12 | 12 |
| 9 | 14 | 15 | 15 | 15 | 16 |
| 11 | 17 | 18 | **19** | **20** | 21 |
| 13 | 20 | 21 | **22** | **23** | 25 |
| 15 | 23 | 24 | **25** | **26** | 27 |
| 23 | 35 | 36 | **40** | **42** | 45 |
| 31 | 47 | 48 | **54** | **56** | 61 |
| 101 | 152 | 153 | **176** | **185** | 201 |
| large $p$ | $1.5p$ | $1.5p$ | $1.75p$ | $1.83p$ | $2p$ |

† Owen and Claude Opus proved $H(7)=12$ exactly. Elsewhere the Owen column is their general bound $(3p+1)/2$, which gives 11 at $p=7$.

Owen's bound is $(3p+1)/2$ for $p\ge5$. Seinari's is $(3p+3)/2$ for $p\ge7$ ([MAIS #94](https://github.com/Math-for-AI-Safety/MAIS/issues/94)). The best known circuit is $U-h$: the Fourier circuit, improved by a shared constant when $3$, $5$ or $7$ divides $p$ (Seinari found the cyclic version independently). The [interactive page](site/index.html) draws these for every odd $p\le101$.

Theorem A shrinks the open range by about $p/4$, and Theorem B by about $p/3$. Neither settles a new prime. At $p=11$ the answer is 19, 20 or 21 on Theorem A, and 20 or 21 on Theorem B.

## 2. Prior work and credit

- **Iris Shi and Opus** (MAIS issue #2, August 2026) proved $H(p)\ge(3p-1)/2$ and $H(3)=4$. A maintainer review by GPT 5.6 Sol verified it.
- **Mitchell Owen ([@magfrump](https://github.com/magfrump)) and Claude Opus** (MAIS issue #2, [October 12](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820) and [October 16](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), corrected archive October 20) proved in Lean that $H(5)=8$, $H(7)=12$ and $H(p)\ge(3p+1)/2$. Their $p=7$ proof has two steps that Theorem A generalizes:
  - a rank lemma: a real decomposition of $\mathbb C^n$ multiplication with exactly $3n$ terms is a direct sum, three terms per block;
  - leakage: a three-term block on frequency $b$ leaves unwanted terms at $\pm b$ and $\pm2b$, and because doubling is a 3-cycle mod 7 they cannot cancel.

  Theorem A replaces the first by a bound for connected groups of $h$ pairs ($4h-1$ terms, Section 3.2) and the second by a triangular system along the doubling map (Section 3.3). The lab's December 18 snapshot of the problem missed Owen's comments. It found them on December 21 and audited his width-12 certificate ([E027](lab/homes/phase/experiments/E027-certificate/PROOF.md)). **The method is Owen's first.**
- **Seinari** ([MAIS #94](https://github.com/Math-for-AI-Safety/MAIS/issues/94), December 21) proved in Lean that $H(p)\ge(3p+3)/2$ for odd $p\ge7$, $H(15)\le27$ (refuting $H=2p-2$) and $H(9)\in\lbrace 15,16 \rbrace$. Their upper bound shares a constant across coprime divisors. Theorem B's upper bound is the same idea for orders 3, 5 and 7 in any odd abelian group. Our Lean proof of it for cyclic $p$ uses their lemmas directly, and supplies the hypothesis `FitsConst 7 11` of their `fits_105_of_fitsConst_seven` from Owen's width-12 fit, so that lemma now holds unconditionally.
- **Sai Arun Gunuganti**, with GPT-6.3 Astra and Claude Opus 5.6 ([MAIS #102](https://github.com/Math-for-AI-Safety/MAIS/issues/102), December 22), proved in Lean that $H(9)=16$. At $p=9$ Theorem A and the lower bound of Theorem B both give 15, so neither is tight there; the upper bound of Theorem B gives 16. We saw #102 while preparing this release. Four of its lemmas, stated and decided on `ZMod 9` (`OneInput.one_input`, `Fifteen.sq_double`, `Fifteen.sq_far`, `Block.sq_self`), were the templates for two general-$p$ lemmas of Theorem D's Lean proof; nothing is imported from it.
- **Iris Shi and Jess Hunt-Yates** ([MAIS #21](https://github.com/Math-for-AI-Safety/MAIS/issues/21), MAIS-O6, August 2026) study exact fits whose active units are all single-frequency on both sides. They prove an occupancy lemma: at such a fit, every frequency orbit carries at least three units. Numerically they find such fits at width $2p-2$ only as limits, not exactly, at $p=5$ and $7$, and exact ones at $p=9$; and every width-8 fit they found at $p=5$ is mixed. This agrees with Theorem D, which assumes purity on one side only. We found #21 after the Lean proof was finished.
- **Lovitz and Petrov** [LP21, Theorem 6] proved that a connected family of product tensors $x_a\otimes y_a$ spans a space of dimension at least $d_1+d_2-1$, where $d_1,d_2$ are the dimensions of the spans of the $x_a$ and of the $y_a$. Our component lemma (Section 3.2) is a special case: see the remark there. We learned this from Codex's review after the Lean proof was finished.
- Winograd [W77] gives the unconstrained tensor rank $(3p-1)/2$. Gromov [G23] describes the Fourier circuit. Tian [T25] studies quadratic networks on abelian groups with a loss that ignores the output mean, while this problem charges for it.

## 3. Proof of Theorem A, in outline

The full proof is [E021, Sections 1–3](lab/homes/phase/experiments/E021-growth/PROOF.md). Here are its steps.

### 3.1 Remove one neuron and isolate the products

Some output column $V_b$ has nonzero sum, because the targets sum to one. Apply the map $w\mapsto\sum_s w_s\ (Z(s)-\bar Z)$, where $Z(s)=(\omega^{is})_{i=1}^m$ and $\bar Z$ is chosen to kill $V_b$. This removes neuron $b$ and leaves $n=H-1$ neurons computing $Z(s)Z(t)$ up to a constant. Take differences in both inputs. The products $x_a\otimes y_a$ of the centered tables must give coordinatewise multiplication on $D=\mathbb C^m$, read over $\mathbb R$:
$$\sum_a 2c_a\ x_a(u)\ y_a(v)=uv .$$

Let $P$ be the matrix of these $n$ tensors, with $r=\operatorname{rank}P$. Re-express the readout in any basis of $r$ rows of $P$ to get $C'$. Let $L,R$ hold the single-input Fourier coefficients of the squared tables. The real readout $C$ kills them. The re-expressed one may not, but its error is controlled:
$$\operatorname{rank}\big(C'[L\ R]\big)=\operatorname{rank}\big((C'-C)[L\ R]\big)\ \le\ n-r . \tag{1}$$
Every neuron that the basis does not use buys one dimension of error, and no more.

### 3.2 A connected group saves at most one neuron

Join two output frequency pairs when their supports in $C'$ overlap. **Lemma.** A connected group of $h$ pairs uses at least $4h-1$ basis rows. At equality its rows use only those $h$ pairs and its supports are tight.

The proof takes subspaces of the two inputs with least total dimension on which fewer rows survive than that dimension. It shows by Sylvester-type rank bounds that equality is forced everywhere. Independence of the basis tensors then confines every pair's support to the surviving set.

*Remark.* The bound $4h-1$ and its equality case also follow from Lovitz and Petrov's splitting theorem [LP21, Theorem 6]. Take the basis tensors of a group together with its diagonal outputs $e_o\otimes e_o$. Each output and its support form a circuit of this family, and outputs that share a row have overlapping circuits, so the family is connected. Its span has dimension equal to the number of rows, and both factor spans contain the $2h$ coordinate vectors of the group. The Lean proof follows E021's own argument.

So with $s$ single-pair groups of 3 rows and $b$ larger groups of $4h-1$ rows,
$$r\ \ge\ 4m-s-b,\qquad s+2b\le m .$$

### 3.3 A three-row pair leaks at its double

A single pair $i$ on three rows is a Gauss triple. Suppose doubling does not fix the pair, that is $3i\ne0$. Its three left directions are distinct, and complex squaring maps no three distinct directions into one line. Its readout kernel is one-dimensional, so its left error in $C'L$ is nonzero at the doubled pair $[2i]$. If $3i=0$ the doubled pair is $[i]$ itself and no leak is claimed. Such a pair is a doubling cycle of length one and is dropped in the next step.

Doubling permutes the pairs. Drop one triple from each doubling cycle made entirely of triples ($c$ cycles in all). Order the remaining $s-c$ triples along the arrows. Their error blocks then form a block-triangular matrix with nonzero diagonal blocks, of rank at least $s-c$. By (1), $n-r\ge s-c$, so
$$n\ \ge\ 4m-b-c .$$
At most $f$ cycles have length one, so $2c\le s+f$. Hence $b+c\le\lfloor(m+f)/2\rfloor$. Restoring the removed neuron gives Theorem A.

E021 also proves one extra neuron when $m$ is even and $\gcd(p,15)=1$. That step uses E019 and is not needed for the table above.

## 4. Theorem B, in outline

Theorem A charges only single-pair groups. Theorem B also charges two-pair groups of 7 rows.

1. **Lemma E022** (the lab's [proof](lab/homes/phase/experiments/E022-leakage/PROOF.md); a self-contained proof in [lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md)). Call a saving two-pair group eligible if neither pair is fixed by doubling and the two pairs are not one doubling 2-cycle. Then its error is nonzero at $[2a]$ or at $[2b]$.
2. **A marked matrix** ([E023](lab/homes/phase/experiments/E023-minor/PROOF.md), [E028 §1–2](lab/homes/phase/experiments/E028-colors/PROOF.md)). Mark one nonzero doubled block per eligible group and pick one nonzero entry for each. This gives a $q\times q$ matrix $M$ with nonzero diagonal. Each row can be nonzero only at six labels. Counting which of those can hit another marker shows that any $z$ markers carry at most $3z$ off-diagonal entries among themselves.
3. **Three acyclic colors.** A signed-sum argument rules out four markers that see each other in both directions, so the digraph of $M$ has no bidirected $K_4$. The directed Brooks theorem (Mohar; Harutyunyan and Mohar; reproved by Aboulker and Aubian [AA22, Thm 1.2]) and a minimal-counterexample argument then give an acyclic 3-colouring. One colour class has at least $q/3$ markers, and its submatrix is triangular. So $\operatorname{rank}M\ge\lceil q/3\rceil$.
4. Feeding this into (1) gives $H\ge U-\lfloor d/3\rfloor$.

The upper bound ([E028 §4](lab/homes/phase/experiments/E028-colors/PROOF.md)) runs a minimum circuit on each character subgroup of order 3, 5 or 7 (widths 4, 8 and 12, one less than Fourier each) and shares one paid constant across all of them.

## 5. Theorem C and other results at small width

These are in the lab's [N01 narrative](lab/homes/phase/narratives/N01-width/NARRATIVE.md) and checked by [lab/proofs/verify.sh](lab/proofs/verify.sh):

- `PhaseAudit.width`: an exact circuit at $p=5$ exists exactly when $n\ge8$. Owen and Claude Opus proved this first. The lab's proof is independent and uses exact algebraic weights ([E002](lab/homes/phase/experiments/E002-eight/PROOF.md), [E005](lab/homes/phase/experiments/E005-minimum/README.md)).
- `PhaseAudit.pure_width`: single-frequency left tables force width 9 ([E007](lab/homes/phase/experiments/E007-sides/BothSides.lean)). This is the case $p=5$ of Theorem D, proved separately; `O62Width.Pure.pure_width` is the general statement.
- `PhaseAudit.sharp`: at least 3 neurons mix both pairs on both inputs, and 3 is attained ([E013](lab/homes/phase/experiments/E013-sharp/Sharp.lean)).
- Vectors over five elements: a Lean construction of width $1+7q$, $q=(5^r-1)/4$, with $3q$ mixing neurons, in every dimension ([E025](lab/homes/phase/experiments/E025-lift/VectorWitness.lean)). Its optimality ([E024](lab/homes/phase/experiments/E024-vectors/PROOF.md)) is a paper proof.

## 6. Verification status

Each claim, and what checked it:

| Claim | Evidence | Checked by |
|---|---|---|
| Theorem C, $p=5$ | Lean and Mathlib 4.37.1, no `sorry`, standard axioms only | Lean kernel. Replay: `lab/proofs/verify.sh` |
| **Theorem D**, every odd $p$ | **Lean 4.37.1 and Mathlib `58f6e1a`**, in the main project ([lean/O62Width/Pure/](lean/O62Width/Pure/), plan in [lean/BLUEPRINT-E031.md](lean/BLUEPRINT-E031.md)). Five modules, 2,506 lines, no `sorry`, standard axioms only | **Lean kernel.** Replay: [lean/REPLAY.log](lean/REPLAY.log). Rebuilt again in a separate Codex session, which found the six statements and their axioms unchanged (lab review V074) |
| Vector construction over $\mathbb F_5$ | Lean | Lean kernel |
| Owen's width-12 circuit at $p=7$ | exact arithmetic on all 343 equations ([E027](lab/homes/phase/experiments/E027-certificate/PROOF.md)) | lab; Owen's own Lean proof |
| **Theorem A** | **Lean 4.37.1 and Mathlib `58f6e1a`**, using [Owen's `IsExactFitP`](lean/Owen/README.md) as in #94. The nine local modules total 2,188 lines, with no `sorry` and only the standard axioms | **Lean kernel.** Replay: [lean/REPLAY.log](lean/REPLAY.log); rebuilt from source again in Codex's review. Earlier reads: lab review [V047](lab/homes/phase/reviews/V047.jsonl), independent read [R2](reviews/R2-E021-E028.md) |
| **Lemma E022**, cyclic $p$ | self-contained paper proof ([lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md): Case A, a case tree closed by Theorem A's Lean lemma `leak_core`, and a four-row obstruction), plus numerical falsification tests | independent review [R3](reviews/R3-E022.md): sound, one fixable gap in the planned Lean statement (fixed), and its own search found no solution in 5,000 starts. Earlier: independent read [R1](reviews/R1-E022.md) of the lab's proof |
| **Theorem B, upper bound, cyclic $p$** | **Lean 4.37.1**, `O62Width.width_upper`: Seinari's constructions plus Owen's width-12 fit (vendored in [lean/Owen/](lean/Owen/), CC BY 4.0), standard axioms only | **Lean kernel.** Replay: [lean/REPLAY.log](lean/REPLAY.log) |
| **Theorem B, lower bound** | paper proof: E028 and E023, with E022 above; a Lean plan in [lean/BLUEPRINT-B-assembly.md](lean/BLUEPRINT-B-assembly.md) | lab review [V061](lab/homes/phase/reviews/V061.jsonl); independent read [R2](reviews/R2-E021-E028.md): holds for cyclic $p$ given E022; with R3, complete for cyclic $p$. Non-cyclic groups need E022 restated |
| $H(\mathbb F_7^r)$ exact | Theorem B plus Owen's certificate | as Theorem B |

**Read the review entries with care.** The lab's own reviews ("V0xx") were written by the same model that wrote the proofs, in one to two minutes each. Treat them as self-checks. The two independent reads (R1, R2) were by Claude Opus 5.5 working from the proofs alone, without our conclusions. They are a different model family from the authors, but they are still AI reviews, not human peer review. R3 reviewed the self-contained proof of E022 in the same way. Theorem A no longer depends on any of these reads: the Lean kernel checks it. Lemma E022 and Theorem B's lower bound still do.

**The numerical test of E022.** If E022 were false, some eligible two-pair group of 7 rows could cancel both doubled errors. We searched for one directly. The script [numerics/twopair.py](numerics/twopair.py) solves the exact equations, with all products correct and both doubled blocks zero, by Levenberg–Marquardt from random starts. It flags solutions whose weights blow up, since those only approach a solution in the limit and are not exact.

| Case | Rows | Doubled blocks forced to zero | Numerical hits (residual $<10^{-9}$) |
|---|---:|---|---:|
| Control: $p=5$, pairs $\lbrace 1,2 \rbrace$ (a 2-cycle, so not eligible) | 7 | all | 1 / 10 |
| Control: $p=11$, pairs $\lbrace 1,3 \rbrace$ | 8 | both | 28 / 40 |
| Control: $p=11$, pairs $\lbrace 1,3 \rbrace$ | 7 | one | 19 / 20 |
| E022: $p=7$, $\lbrace 1,2 \rbrace$ | 7 | both | 0 / 40, best residual $5\cdot10^{-5}$ with weights near $4\cdot10^3$ |
| E022: $p=9$, $\lbrace 1,2 \rbrace$ | 7 | both | 0 / 40, weights blowing up |
| E022: $p=11$, $\lbrace 1,2 \rbrace$ and $\lbrace 1,3 \rbrace$ | 7 | both | 0 / 40 each |
| E022: $p=13$, $\lbrace 1,5 \rbrace$; $p=31$, $\lbrace 1,5 \rbrace$ | 7 | both | 0 / 40 each, best residual $\ge 0.1$ |

A hit is a numerical solution with residual below $10^{-9}$, not an exact one; the script's output calls them `exact_hits`. The solver finds hits whenever one constraint is removed, and none in the cases E022 covers. That is evidence, not proof. Every run's output is in [numerics/logs](numerics/logs/).

## 7. What remains open

- **Formalize Theorem B's lower bound in Lean.** The blueprints are written: [lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md) for E022 (estimated 1,400–1,600 lines) and [lean/BLUEPRINT-B-assembly.md](lean/BLUEPRINT-B-assembly.md) for the rest, including the special case of the directed Brooks theorem that the argument uses.
- **Exact values for primes $p\ge11$.** $H(11)\in\lbrace 19,20,21 \rbrace$, or $\lbrace 20,21 \rbrace$ given Theorem B. The best circuits known use $2p-1$ at primes $p\ge 11$. Either a saving circuit exists at some prime, or the lower bound can be pushed to $2p-1$.
- Groups of three or more pairs are charged nothing. Charging them is the obvious route past $11p/6$.
- **Mixing at primes $p\ge11$.** By Theorem D, minimum circuits at such a prime must mix frequencies exactly if $H(p)\le 2p-2$.

## 8. Why it matters for AI safety

The minimum width is where the set of exact solutions stops being empty, so it bounds what [MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) and [O63](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O63.md) can ask about the geometry of exact fits. Theorem C is a small, fully checked example for interpretability: at the minimum width, every circuit for addition mod 5 must mix frequencies inside single neurons. An analysis that assumes one frequency per neuron finds none of the optimal circuits. Theorem D extends this to every $p$ divisible by 5 or 7: each minimum circuit has mixed neurons on both inputs. These results concern exact fits. They say nothing about which circuit training selects.

## 9. Provenance

The lab ran as a [research-lab](https://github.com/agencyenterprise/research-lab) instance hosted by Codex (GPT-6.3 Astra at its highest reasoning setting) from December 18 to 21, 2026, with Lorenzo Vella setting its direction. The lab registered each experiment before running it, kept a log, and had every result reviewed by a critic session of the same model. Some registrations were retrospective audits of arguments sketched beforehand, and their records say so: E021 (Theorem A) and E028 (Theorem B) are among them. Its complete record is in [lab/](lab/): 28 experiments, 62 review files and four narratives. The Codex run stopped on December 21 when the workspace hit its usage cap. Two final referee sessions were cut off and left no findings.

Claude Opus 5.5 then audited the work, ran the numerical test of E022, commissioned the two independent reviews and wrote this paper and the [explainer page](site/index.html). It then formalized Theorem A in Lean: it wrote the blueprint, the formal statements and the top-level assembly, and five Claude Opus 5.5 subagents wrote the proofs of the seven proof modules, one or two modules each. Each finished module was rechecked for unchanged statements, absence of `sorry` and its axioms before the whole project was rebuilt from scratch. The Lean kernel is the only check on Theorem A that this paper relies on.

Finally, a fresh Codex session (GPT-6.3 Astra) reviewed the whole package read-only. It rebuilt both Lean developments from source, compared their statements with the network equation, and reran Owen's certificate on all 343 equations in exact arithmetic. It found one false sentence in Section 3.3 (fixed pairs), overstated wording about the numerics and about preregistration, a missing note on Owen's exact $H(7)=12$ in the table, and the Lovitz–Petrov citation. All of these are corrected in this version. Codex is the model family that produced the lab's mathematics, so this review is a second reading, not an independent one. No human has refereed the mathematics yet.

After that review, Claude Opus 5.5 and one subagent wrote the self-contained proof of Lemma E022 ([lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md)). Claude checked its pairing case and the four-row obstruction by hand, and a fresh Claude Opus 5.5 subagent refereed the whole proof ([R3](reviews/R3-E022.md)). The Codex review above predates this proof and did not read it.

On December 23 the lab formalized E006's single-frequency bound as Theorem D (lab experiment E031). A Claude Opus 5.5 session wrote the plan ([lean/BLUEPRINT-E031.md](lean/BLUEPRINT-E031.md)) and the Lean statements, which were frozen before proving began. Claude Opus 5.5 subagents wrote the proofs, and the statements were checked unchanged afterwards. A separate Codex session then rebuilt the project in its own sandbox, compared the six statements with the frozen ones, checked their axioms and read the definitions against the network equation ([V074](lab/homes/phase/reviews/V074.jsonl) in the lab's record). It read the definitions without the plan, but with the experiment's registration in view, so it is a second-model check, not a blind one. Its notes set the limits stated after Theorem D.

**Credit line requested:** Lorenzo Vella, with GPT-6.3 Astra (Codex) and Claude Opus 5.5.

## 10. Reproduce

```sh
# Theorems A and D and Theorem B's upper bound in Lean (Lean and Mathlib 4.37.1, with mais-lean pinned in lean/lake-manifest.json)
cd lean
lake exe cache get               # once: Mathlib's prebuilt files
./replay.sh                      # from-scratch build and axiom check; writes REPLAY.log
lake env lean AxiomsCheck.lean   # print both bounds, fitsConst_seven, Theorem D and their axioms
cd ..

# Theorem C and the other p=5 results (Lean 4.37.1, Mathlib v4.37.1, pinned in the script)
lab/proofs/verify.sh --prepare   # once: fetch Mathlib and its cache
lab/proofs/verify.sh             # rebuild and check axioms of the named theorems

# Numerical test of E022 (Python 3, numpy, scipy)
python3 numerics/twopair.py 11 1 3 7 2,6 40 0    # eligible case, both doubled blocks zero: expect 0 hits
python3 numerics/twopair.py 11 1 3 8 2,6 40 0    # control with one more row: expect many hits
python3 numerics/twopair.py 11 1 3 7 6 20 0      # control with one block free: expect many hits
```

## References

- [AA22] P. Aboulker, G. Aubian, *Four proofs of the directed Brooks' theorem*, Discrete Mathematics (2022), article 113193. [arXiv:2109.01600](https://arxiv.org/abs/2109.01600)
- [G23] A. Gromov, *Grokking modular arithmetic*, 2023. [arXiv:2301.02679](https://arxiv.org/abs/2301.02679)
- [LP21] B. Lovitz, F. Petrov, *A generalization of Kruskal's theorem on tensor decomposition*, 2021. [arXiv:2103.15633](https://arxiv.org/abs/2103.15633)
- [T25] Y. Tian, *Composing global solutions to reasoning tasks via algebraic objects in neural nets*, NeurIPS 2025. [arXiv:2410.01779](https://arxiv.org/abs/2410.01779)
- [W77] S. Winograd, *Some bilinear forms whose multiplicative complexity depends on the field of constants*, Math. Systems Theory 10 (1977).
- MAIS issue [#2](https://github.com/Math-for-AI-Safety/MAIS/issues/2) (Shi and Opus; Owen and Claude Opus) and issue [#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94) (Seinari).
