# When a smaller circuit must mix frequencies

Take the simplest nontrivial case with two complex frequency pairs. Each of five input residues indexes two real lookup tables per hidden neuron. The neuron squares their sum. The output layer forms a linear combination of the squares. Require the exact coordinate vector of the sum modulo five at every pair, with no free bias.

**The minimum width is eight. If each table on one designated input side may use at most one frequency pair, the minimum is nine.** In particular, a single-frequency explanation of every neuron cannot describe any optimal circuit in this model.

## Three independent questions

1. [Can eight work?](../../experiments/E002-eight/PROOF.md) Yes. A real projection squared produces a term at twice the original frequency. Modulo five, doubling swaps the two nonconstant frequency pairs. Three affine squares mixing the pairs remove both unwanted terms. A paid constant and four pure squares complete the network. [Lean checks the whole witness](../../experiments/E002-eight/Eight.lean).
2. [Could seven work differently?](../../experiments/E005-minimum/README.md) Project the output to eliminate one neuron, then take differences in both inputs. Six rank-one products would have to implement two independent complex multiplications. Equality forces triples of distinct directions. Restoring the squares would force three directions into two lines. [Lean proves the exact threshold at five](../../experiments/E005-minimum/Minimum.lean). The [general paper proof](../../experiments/E003-seven/PROOF.md) gives a lower bound for every odd modulus at least five.
3. [Could eight work without mixing?](../../experiments/E007-sides/BothSides.lean) No. Even keeping only the left side pure forces width nine. The readout has three kernel dimensions to absorb all unwanted terms. The two groups require incompatible cancellations. Lean checks the dimension argument, the cubic obstruction, the [nine-unit witness](../../experiments/E007-sides/Nine.lean) and the [definition in terms of complex characters](../../experiments/E007-sides/Characters.lean).

## Interpretation

The output separates into two clean complex rotations. Yet any exact eight-unit implementation needs a mixed table on each side. A [stronger paper proof](../../experiments/E009-common/PROOF.md) places both mixed tables in a single active neuron by showing that disjoint sets of mixed units would leave two mergeable constant activations. A [second paper proof](../../experiments/E011-count/PROOF.md) excludes one and two by counting the independent coefficients on the remaining rows. The example attains the resulting minimum of three. [V024](../../reviews/V024.jsonl) checked the paper proof and both circuits. [E012](../../experiments/E012-overlap/README.md) verifies the positive count in Lean, and [E013](../../experiments/E013-sharp/README.md) gives an unconditional proof by covering the rows with two sets. [PhaseAudit.sharp](../../../../proofs/Scope.lean) states the result directly in terms of group characters.

This distinction matters when comparing two implementations after compression. A change in per-neuron frequency purity can be forced by available width even with exactly preserved behavior. That gives an example where a purity metric alone could misdiagnose a change of algorithm. There is no claim that a trained transformer follows this construction.

## Adding vectors

Consider two length-two inputs, each with five choices at each coordinate. Addition without a carry uses six scalar projections. The target matches all six projections of the two inputs' sum. Every other output matches exactly one. Subtracting one from the number of matches and dividing by five gives each output bit. A single paid constant covers the shared offset. [Compare the two laws of addition](../../../../vectors.html).

More generally the [paper theorem](../../experiments/E024-vectors/PROOF.md) gives $1+7q$ as the minimum for vectors of length $r$, where $q=(5^r-1)/4$. Every optimal network needs at least $3q$ active neurons mixing both inputs. After eliminating any column with nonzero coordinate sum, the remaining neurons split into seven per character line. The [independent audit](../../reviews/V053.jsonl) checked the argument allowing arbitrary tables on whole vectors. The [formal construction](../../experiments/E025-lift/VectorWitness.lean) reaches the width and mixing count and checks the constant deletion. General vector optimality still relies on the paper proof.

The [independent replay](../../reviews/V056.jsonl) checked the same
network for all dimensions, including deletion of the shared constant.
At both minima, [E026](../../experiments/E026-structure/PROOF.md)
uses E024 to prove that each line has three aligned simultaneous
mixers and four pure rows. Each pair has two pure rows with perpendicular
directions on either side and zero combined mean. Exactly one square
is constant. Its preactivation can change sign. [V058](../../reviews/V058.jsonl)
reviewed the paper proof. [Try the sign control](../../../../demo.html).

## Boundary of the result

[Owen and Claude Opus](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666)
reported the exact scalar minima at five and seven before this lab.
Their [earlier examples](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820)
exhibit the pure pairs and aligned mixed triple. Our necessity arguments
ask which properties hold across optimal circuits.

[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) asks for all odd moduli. The proof determines the minimum at five and improves the lower bound for larger odd moduli. [MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) optimizes a different quantity starting at a larger width. The above proofs give no comparison of local learning coefficients.

The [independent result review](../../reviews/V010.jsonl) checked the Lean proof against arbitrary real weights, including the zero-width case. A [second review](../../reviews/V015.jsonl) checked the separate witnesses and both boundary constructions. The [common-index review](../../reviews/V020.jsonl) concerns a paper argument. [V030](../../reviews/V030.jsonl) independently replayed the unconditional Lean proof and the exact controls. The [general paper theorem](../../experiments/E006-cycles/PROOF.md) determines the restricted minimum for odd moduli. The [ledger](PAGE.md) rates the lower bound weak because the default three-seed rule was retained and deductive proofs use no random seeds. The [local draft](paper/build/PAPER.md) and [replay instructions](../../../../README.md) describe the scope.
