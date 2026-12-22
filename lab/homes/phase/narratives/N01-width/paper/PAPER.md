# Why minimum width forces frequency mixing in addition modulo {{E005:modulus.value}}

<!-- Local submission draft for N01. Paths in the rendered text start in paper/build. -->

## Summary

A hidden neuron looks up a real number for each input, adds them and squares the result. A linear readout must return the entire one-hot vector for the sum. How many neurons does this take?

**The minimum is {{E005:minimum}}.** [The Lean theorem](../../../../experiments/E005-minimum/Minimum.lean) proves both directions at modulus {{E005:modulus.value}}. Lean also verifies that keeping either input side pure raises the minimum to {{E007:restricted_minimum}}. At minimum width, **at least {{E013:minimum}} must each mix both nonconstant Fourier pairs in both input tables**. The [character-based Lean statement](../../../../../../proofs/Scope.lean) includes a matching construction.

[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O62.md) asks for the minimum at odd moduli. [Opus and Iris Shi](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/O62/MAIS-O62-progress-1.md) obtained a lower bound of {{E005:excluded_width.value}} here and numerical candidates at the next width. Their candidates suggested grouping neurons by frequency. The proof uses exact algebraic weights and requires no numerical parameters.

**Prior results.** In October 2026, before this lab began, Mitchell Owen and Claude Opus [identified two pure neurons per frequency pair and three mixed neurons](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820) in the numerical candidates. In one example they described perpendicular directions within each pure pair and shared phase directions across the mixed triple. They subsequently [reported Lean proofs of the exact minima at five and seven](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666). Here we ask which features follow from minimum width alone and which also require the smallest possible mixer count. We also study coordinatewise addition of vectors, where the same constraint on mixing repeats for each direction.

[Tian](https://arxiv.org/pdf/2410.01779#page=3) studies quadratic networks on finite abelian groups with a loss that projects away the output mean. Our full one-hot equation charges the network for that mean. [Seinari](https://github.com/Math-for-AI-Safety/MAIS/issues/94) also describes how to share a constant across constructions for coprime divisors of a cyclic modulus.

## Results

Let $a,b,c$ range over residues modulo $p={{E005:modulus.value}}$. For width $n$ the required equation is

$$
\sum_{j\in J} V_j(c)\big(u_j(a)+v_j(b)\big)^{#2} = \mathbf{1}_{a+b=c}, \qquad |J|=n.
$$

All tables and output columns are real. Each input table may include an offset. A dedicated constant neuron counts toward the width. There is no free output bias.

### A circuit at width {{E005:minimum.value}}

<!-- N01.C1 -->
Put $C(x)+iS(x)=\omega^x$, where $\omega$ is a primitive fifth root of unity. The pair of complex coordinates $X(a)=(\omega^a,\omega^{{#2}a})$ turns addition into coordinatewise multiplication. Squaring a real projection produces a doubled frequency. Doubling swaps the frequency pairs, reversing orientation on the return trip.

The [construction](../../../../experiments/E002-eight/PROOF.md) exploits that swap. Write $Z_k=C(ka)-S(ka)+C(kb)-S(kb)$ and let $U,V$ be these expressions at the first and second frequencies. Three shifted squares of mixtures of $U,V$ yield both $U^{#2}-V$ and $V^{#2}+U$ after linear combination with a constant. Their linear terms cancel the unwanted harmonics. Four single-frequency squares supply the remaining components. Inverse Fourier synthesis then gives the one-hot vector.

The [real-weight witness](../../../../experiments/E002-eight/Eight.lean) proves {{E002:observed}} across {{E002:observed.n}} scalar equalities. As a control, setting the constant neuron's output column to zero lowers coordinate zero by one fifth on every input pair, causing at least {{E002:deletion_errors_min}}. This tests that specific circuit. The next argument excludes redesigns.

### Why width {{E005:excluded_width.value}} fails

<!-- N01.C2 -->
The target coordinates sum to one. Some output column must have a nonzero sum. Map a vector $w$ to $\sum_c w_c(X(c)-d)$, choosing $d$ to be the weighted mean of $X(c)$ under that column. This kills the entire column and maps the target to $X(a)X(b)-d$.

Take a difference in each input about the zero residue. The constant and the terms depending on only one input disappear. The grid differences span $\mathbb C\times\mathbb C$ over the reals. Hence the [remaining {{E005:products}}](../../../../experiments/E005-minimum/Reduction.lean) must implement multiplication on the whole space as a sum of products of real linear forms times fixed vectors.

**Why the terms separate.** Any three left forms share a nonzero kernel vector in this four-dimensional space. If both its coordinates were nonzero, multiplication by it would be invertible, yet only three output vectors could contribute. Thus a common nonzero kernel vector must lie in a coordinate plane.

A left form using both planes would vanish on a line in each. On either line at least two other forms must survive, since multiplication by a nonzero point on it has real rank two. Pick a distinct surviving form for each line. Together with the mixed form these would have no common nonzero kernel vector on either plane. This contradiction proves separation.

Each plane then needs {{E005:per_plane}}. Annihilating any one of them leaves two independent outputs spanning exactly that plane. This also forces the three input directions to be pairwise distinct. [Lean checks these conclusions](../../../../experiments/E005-minimum/Rigidity.lean) without assuming purity or excluding zero weights.

**Restoring the squares.** Fix the right input to zero and read the first output plane. Its target has only a constant and a first harmonic. The three remaining squares must cancel both components of their second harmonic. The real readout has rank two, so its kernel is a line. The real and imaginary columns of the squared directions lie in that kernel. Thus the squared directions are collinear. A line through the origin pulls back under complex squaring to just two lines, too few for three distinct directions.

[The formal argument](../../../../experiments/E005-minimum/README.md) concludes that width {{E005:excluded_width.value}} admits {{E005:observed}}. Padding with zero output columns extends the impossibility to every smaller width and the construction to every larger one.

### What an interpreter can infer

<!-- N01.C3 -->
Call a table pure if it is an offset plus a real combination of the cosine and sine at one frequency. [Lean verifies](../../../../experiments/E007-sides/Characters.lean) that this agrees with taking the two components of any one complex group character, including the trivial character. A neuron under the [MAIS-O6 definition](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O6.md) uses a common frequency pair for its two tables, allowing offsets.

**Separate witnesses in Lean.** Suppose only the active left tables must be pure. Right tables are unrestricted. The [verified minimum](../../../../experiments/E007-sides/BothSides.lean) is {{E007:restricted_minimum}}. At that width a [construction](../../../../experiments/E007-sides/Nine.lean) even uses a common pair within each neuron. Exchanging the inputs gives the same conclusion. Thus at width {{E005:minimum.value}} some left table mixes and some right table mixes. These existential statements leave the two indices unrelated.

For the lower bound, group neurons by the left frequency. Each group produces one output plane and must kill an unwanted interaction of opposite phases. These cancellations consume independent directions in the readout kernel, which has only {{E007:kernel_dimension}}. The [dimension count](../../../../experiments/E007-sides/SideRank.lean) forces offset terms in each group to be real-linear functions of its squared input coefficients. The [cubic lemma](../../../../experiments/E004-mixing/Cubic.lean) then bounds the number of directions. Each doubled harmonic must land in its group's own output plane, yet cancellation requires a nonzero contribution in the other plane. The planes intersect only at zero.

<!-- N01.C4 -->
**One neuron must mix both inputs at once.** Write $x,y$ for the first and second frequency coefficients from the left table, $u,v$ for those from the right. The two desired interaction columns are the rowwise products $xu$ and $yv$. Their four real components are independent modulo the readout kernel. Together with that kernel they span {{E012:span_rank}}.

Suppose no neuron mixes both inputs. The supports of $xu$ and $yv$ would then be disjoint. The wrong-frequency products $x\otimes v$ and $y\otimes u$ each stand for the four real products of their components. They must vanish after readout. [The separation argument](../../../../experiments/E013-sharp/Separation.lean) shows that at least one tensor is already zero before readout. Otherwise, on a matched support the two interactions partition the rows into classes on which the desired product is determined by a kernel direction. This leaves too little room for the two independent output components.

For instance, if $y\otimes u$ vanishes, each neuron has $y={#0}$ or $u={#0}$. These sets of rows cover the network and may overlap. On the first set, the real components of the left marginal at the doubled frequency span the restricted kernel. On the second, the corresponding right marginal does this. The [cubic argument on each restriction](../../../../experiments/E013-sharp/Restricted.lean) bounds its share of the joint space by {{E013:profile_bound}}. A [separate offset calculation](../../../../experiments/E013-sharp/Axes.lean) handles the case where both interactions vanish. The combined dimension would be at most {#6}, a contradiction. Thus [a common index exists](../../../../experiments/E013-sharp/Sharp.lean).

<!-- N01.C5 -->
**How many neurons mix both inputs?** The [verified sharp count](../../../../experiments/E013-sharp/Sharp.lean) is {{E013:minimum}}. The [positive-count step](../../../../experiments/E012-overlap/Overlap.lean) excludes both smaller positive counts. Each desired frequency product needs at least three rows to support its two independent output components and a nonzero kernel direction. Split the neurons into those carrying both desired products, those carrying only the first, those carrying only the second and those carrying neither.

The readout kernel together with the four desired columns spans {{E011:span_rank}}. Suppose one or two rows carry both products. On either exclusive group the kernel projects to at most two dimensions. When that projection has rank two, the two orders of interaction between unlike frequencies must partition the group. On each part a fixed direction in one input determines the desired product from an unwanted one. When the projection has rank one, the relevant input coefficients lie on a single line or a pair of perpendicular lines. Either way the exclusive group contributes at most {{E011:exclusive_bound}} to the joint span. Rows with neither product contribute at most one more dimension.

One common row is now too few. Two would require equality everywhere. On a remaining row where the kernel is visible, one order of interaction vanishes. Its columns then lie in the span of the two unwanted same-frequency products, one real projection per pair. This prevents the partition required by a rank-two projection. Equality in the rank-one case forces that interaction to vanish on both exclusive groups, hence everywhere. Yet it is nonzero on both common rows, a contradiction.

The [example](../../../../experiments/E012-overlap/CountWitness.lean) attains the bound with {{E013:attained}}. Wider circuits can avoid this cost. The displayed pure circuit has {{E011:at_nine}} mixing both inputs. This determines a minimum count at optimum width. The possible counts above it remain unclassified.

### Adding vectors over the five-element field

<!-- N01.C6 -->
Keep $p={{E005:modulus.value}}$ and allow each table to depend on an entire vector in $\mathbb F_p^r$, with $r$ positive. A direction is a line of linear forms on these vectors. Each line contains $p-{#1}$ nonzero forms, giving $q=(p^r-{#1})/(p-{#1})$ directions. A form and its negative give conjugate characters, so each line has two frequency pairs.

The [paper argument](../../../../experiments/E024-vectors/PROOF.md) gives minimum width ${#1}+{{E024:observed.value}}q$. At this width the least number of active neurons mixing both inputs is ${{E024:observed_mix.value}}q$. Requiring pure tables on one fixed side raises the minimum to ${#1}+{{E024:observed_pure.value}}q$. In particular, [adding two coordinates separately](../../../../../../vectors.html) needs {{E024:vector_width.value}} neurons. Cyclic addition on the same number of symbols [needs at least {{E024:cyclic_lower.value}}](../../../../experiments/E023-minor/PROOF.md).

<!-- N01.C8 -->
**One verified construction.** Choose a scalar projection in each direction, apply the scalar circuit to the projected inputs and combine the output characters by Fourier inversion. A single constant square supplies all the constant terms. [Lean verifies](../../../../experiments/E025-lift/VectorWitness.lean) the width, exact outputs, count of active mixers and deletion formula for the same network in every dimension, including zero. In dimension two, {{E025:two_mix.value}} of its {{E025:two_width.value}} neurons mix both inputs. Removing its shared constant shifts coordinate zero by ${{E025:two_shift.value}}$ for every input pair.

<!-- N01.C7 -->
**Why sharing across directions cannot beat the count.** The lower bound allows arbitrary mixing between directions. After projecting away any output column with nonzero sum, choose a basis of the remaining interaction tensors. Expressing the readout in that basis can leave unwanted terms that depend on just one input. The rank of these errors cannot exceed the number of discarded tensors. [E024](../../../../experiments/E024-vectors/PROOF.md) combines this constraint with a count of overlapping output supports. At minimum width the actual surviving rows split into groups of {{E024:independent.value}} independent interactions, one group per direction. Averaging over the inputs with fixed projections in one direction turns other groups into constants. Adding one paid square to that group then recovers a scalar adder. The scalar mixing bound applies to each disjoint group.

### What attaining both minima forces

Assume the width and simultaneous mixer count both attain their minima. Using the decomposition above, [E026](../../../../experiments/E026-structure/PROOF.md) shows that each group consists of three simultaneous mixers and four pure rows. Each frequency pair has two pure rows whose directions are perpendicular on each input side. The means of the two input tables in each pure row sum to zero.

Two exploratory deductions sharpen this description. First, on the three mixed rows of a group the real tensors $x_j\otimes v_j$ and $y_j\otimes u_j$ equal $d_jD$ and $d_jE$, respectively. The same nonzero multipliers $d_j$ work for both fixed tensors because the subspace of the readout kernel vanishing on the pure rows has dimension one. Second, exactly one output column has nonzero sum and its neuron has a positive constant square. Its input sum can still change sign. Replacing the constant in the construction by a sign depending on one input leaves every square unchanged.

In dimension two this gives an exploratory breakdown of {{E026:pure_two.value}} nonconstant pure rows, {{E025:two_mix.value}} simultaneous mixers and one constant square. [V053](../../../../reviews/V053.jsonl) and [V058](../../../../reviews/V058.jsonl) reviewed the paper arguments for necessity. [V056](../../../../reviews/V056.jsonl) replayed the Lean construction. Formal verification of vector optimality and the structural deductions remains open.

## What didn't hold

Deleting the constant breaks the displayed circuit. Searching among pure left tables loses the optimum even with arbitrary right tables. Both checks agree with the registered predictions. E001 was a retrospective survey. E002 used public numerical candidates as a lead. E003 supplied the lower bound and E005 checked its formalization. E004, E006, E009 and E011 audited earlier exploratory arguments. E007 registered a verification of the separate witnesses. E012 verified the positive-count implication and the construction. E013 removed the overlap assumption using the covering argument above. The formal checks followed exploratory derivations.

E024 and E026 audited earlier exploratory arguments. E025 verified the proposed construction in Lean. The argument in E026 assumes E024's decomposition, so their counts share a premise.

**At seven, the proposed exclusion N03.C2 fails.** The [restricted family](../../../../experiments/E008-cycle-three/PROOF.md) with fixed helpers requires {{E008:fixed_width}}. The [local audit](../../../../experiments/E027-certificate/PROOF.md) of [Owen’s corrected certificate](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6281260096) checked {{E027:observed}} using {{E027:width}}, including a paid constant square. Together with the [paper lower bound](../../../../experiments/E016-deficit/PROOF.md), this gives an unrestricted minimum of {{E016:lower}}. [V059](../../../../reviews/V059.jsonl) checked the exact arithmetic and the rejecting control. The lab inspected the external Lean statements without rebuilding that project.

## Limits

The lab's formal minimum concerns exact one-hot outputs modulo five. It says nothing about approximate classification, training outcomes or the learning-coefficient conjecture in MAIS-O6.

For odd $p\ge {{E005:modulus.value}}$, [our E003 derivation](../../../../experiments/E003-seven/PROOF.md) of the unrestricted lower bound $H\ge({#3}p+{#1})/{#2}$ is on paper. [Owen and Claude Opus reported an earlier Lean proof of this bound in October](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666). For odd $p\ge {#3}$, requiring pure tables on one side costs $H_{\rm pure}(p)={#2}p-{#1}-\mathbf{1}_{\{{#3}\mid p\}}$ neurons in total. This [restricted formula](../../../../experiments/E006-cycles/PROOF.md) is an exploratory paper result. The minimum for general odd moduli remains unresolved. All lab reviews were internal. We make no claim of priority.

## Replay

The [lab ledger](../../PAGE.md) rates the scalar lower bound, the mixing claims and the vector results as weak under its default rule requiring {#3} random seeds. Deductive proofs have no random trials. The ledger applies a zero-seed exception to the scalar construction alone. We kept the rule unchanged and report the Lean checks separately.

Run `lab/proofs/verify.sh --prepare` once for the pinned dependencies and `lab/proofs/verify.sh` thereafter from the repository root. The [script](../../../../../../proofs/verify.sh) rebuilds the local modules, treats warnings as errors and checks the axioms of the named theorems. Independent Codex reviews checked the [minimum](../../../../reviews/V010.jsonl), the [separate witnesses](../../../../reviews/V015.jsonl), the [positive-count argument](../../../../reviews/V027.jsonl) and the [unconditional count in Lean](../../../../reviews/V030.jsonl).

## Video script

[Open the circuit](../../../../../../demo.html) and change either input. “Each circle rotates by the amount we add. The network has to reconstruct every output coordinate. Giving only the winning class would make this a different puzzle.”

Disable the constant and restore it. “Removing this neuron breaks the answer for every input pair. Owen and Claude Opus previously reported the minimum width. Here is how our proof rules out a smaller circuit.”

Show the statement of `Lower.minimum`. “At the smaller width the remaining products would have to split into triples. Squaring forces three distinct directions onto two lines. Lean checked the contradiction and the working circuit.”

Switch to the pure circuit. “Both circuits get every sum right. Lean verifies that keeping even one input side pure costs an extra neuron.”

Switch back to eight and highlight the three rows with both colors in each input. “Lean verified that at least three neurons must mix both inputs at once at this width. This circuit hits that minimum.”
