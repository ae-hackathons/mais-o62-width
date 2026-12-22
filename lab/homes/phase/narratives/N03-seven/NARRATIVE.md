# What is the unrestricted width at seven?

**Twelve real quadratic neurons are necessary and sufficient.**
Mitchell Owen with Claude Opus [reported the exact minimum in October](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666).
Our December 18 snapshot missed this result. The [E027 audit](../../experiments/E027-certificate/PROOF.md)
checked all 343 equations in the corrected certificate using exact
arithmetic, including five disjoint real root intervals. A deliberately
incorrect target failed with residual one. [V059](../../reviews/V059.jsonl)
reviewed the verification. Our local lower bound is a paper proof.
We inspected the theorem statements in the external Lean project without
building it.

The witness refutes N03.C2. The ledger's default seed rule rates the
evidence weak because these proofs use no random seeds. With one side
pure, or with the specific [signed helpers](../../experiments/E015-signed/PROOF.md),
the minimum is thirteen.

## Why eleven fails

The [eleven-unit audit](../../experiments/E016-deficit/README.md)
starts with a pair of subspaces of the two inputs. Count a row whenever
either of its two linear forms survives restriction. The smallest pair
where that count falls below the sum of dimensions gives groups of
overlapping output supports. One group containing all three frequency
pairs would require eleven rows after the projection. Only ten remain.
In the other cases a three-row group fails to cancel its doubled
frequency or one entire input side must be pure.

[Independent review](../../reviews/V036.jsonl) checked the proof,
including rows that vanish on both subspaces and may still contribute
to the original output. The same argument improves the lower bound
for every odd modulus of at least seven coprime to three. It has no
Lean verification.

## What twelve requires

Remove any readout column with nonzero sum by projection. All eleven
remaining rows must be retained by every minimizing pair of
subspaces in the argument above. To see this, classify the frequency
pairs whose projected readouts use those retained rows.

* [E018](../../experiments/E018-remainder/PROOF.md) excludes just one
  active pair. The eight other rows would have to supply two complex
  multiplications and cancel both single-input errors of a triple.
  [V042](../../reviews/V042.jsonl) checked the rank and support cases.
* [E019](../../experiments/E019-split/PROOF.md) excludes two active
  pairs and every disconnected grouping of three. Its
  [review](../../reviews/V041.jsonl) includes the cases with missing
  Fourier coefficients.
* A connected group on all three pairs needs at least eleven retained
  rows. This exhausts the projected list. The minimizing dimension sum
  must then be twelve, so the two subspaces are the full input spaces.

For any one output frequency pair, the [rank test](../../experiments/E020-ranks/PROOF.md)
now applies. At least **five neurons** must contribute to that projected
pair, and their centered tables must span at least **three real
directions on each side**. Some contributing neuron must mix that
frequency with another on the left. The same must hold on the right,
possibly at a different neuron. [V044](../../reviews/V044.jsonl)
checked this consequence as well. The statements concern every
twelve-unit fit. They have paper proofs and no Lean verification.

## A test for dense readouts

With one more neuron it becomes possible for all three output pairs to
share one connected set of supports in the rank count. The question is
whether their unwanted single-input harmonics can cancel simultaneously.
Passing a count alone would give no circuit.

Suppose every remaining output column uses all three frequency pairs.
Center each of the two lookup tables separately in every remaining
neuron. As the input varies, the centered left and right activations
each span six dimensions in the same eleven-dimensional space, before
squaring. [E017](../../experiments/E017-dense/PROOF.md) shows they can
have only one or two dimensions in common. The proof derives an
interpolation formula from the two-input interactions. The unwanted
terms depending on the left input alone rule out greater overlap.

The [paper review](../../reviews/V038.jsonl) checked both the result at
seven and its extension to odd moduli at width twice the modulus minus
two, starting at five. An earlier attempt to exclude all dense readouts
lacked enough interpolation points in the last two cases. Both remain
open. This argument places no condition on sparse readouts.

## Extending the result

The [component argument](../../experiments/E021-growth/PROOF.md)
counts independent interaction products. [E022](../../experiments/E022-leakage/PROOF.md)
marks single-input errors that those products introduce. [E023](../../experiments/E023-minor/PROOF.md)
found a triangular submatrix containing at least one quarter of the
surviving markers. The [coloring proof](../../experiments/E028-colors/PROOF.md)
raises the fraction to one third.

For an odd abelian group of size $2m+1$ let $f,g,h$ count the
subgroups of orders three, five and seven in the dual, respectively.
With $d=m-f-2g$ and $U=1+4m-f-g$ this gives
$$
U-\lfloor d/3\rfloor\le H_{\min}\le U-h.
$$
[V061](../../reviews/V061.jsonl) checked this paper argument.
At seven the two endpoints agree. They also agree for every vector
space over seven elements. The line count $(7^r-1)/6$ gives a width
of $1+11(7^r-1)/6$, including 89 in dimension two. Each line uses
Owen's scalar adder with the same constant square.

[Explore cyclic intervals](../../../../widths.html). At order 49 the
cyclic interval still includes 89. At order 25 the cyclic range of
45 through 48 excludes the [vector minimum of 43](../../experiments/E024-vectors/PROOF.md).
