# When can shifted squares share a correction?

In the [eight-neuron circuit](../../experiments/E002-eight/PROOF.md),
three shifted squares produce both $u^2-v$ and $v^2+u$ with help from a
single constant. Why does the same saving disappear on a longer cycle?

## A precise polynomial question

Take $d\ge2$ real variables. Write $u_{d+1}=u_1$ and choose any nonzero
real weights $\lambda_i$. We want every $u_i^2+\lambda_i u_{i+1}$ to
be a linear combination of a common collection of real affine squares
and a freely available constant, as a polynomial identity. A square
may involve any or all of the variables.

| Cycle | Minimum number of affine squares | Reason |
|---|---:|---|
| Length two | 3 | Rescale to the two signs in the original construction and interpolate at three points. |
| Length three | 6 | Both a conic argument and an independent argument using changes of basis rule out five. |
| Any length $d\ge3$ | $2d$ | Saving one square would force an invertible rescaling of a directed cycle to be symmetric. |

The [first proof](../../experiments/E008-cycle-three/PROOF.md) derives
a lower bound of $2d-1$. Differentiating and zeroing the contributions of
$d$ independent slopes leaves a matrix with nullity at most one. For a
three-cycle the remaining equality case would require incompatible
conditions on the directions of the five slopes. The [general argument](../../experiments/E010-exchange/PROOF.md)
shows that at equality every choice of $d$ slopes is a basis. Comparing
two such bases differing by one row forces the readout to equal a scaled
transpose of the slopes. That would require a reverse edge for every
edge of the shift. Only a two-cycle can supply these.

The upper bound uses $(u_i+1)^2$ and $(u_i-1)^2$ for each variable.
Deleting a single edge removes the need to recover one linear term, so
$2d-1$ squares suffice in that modified problem. The graph argument below verifies that this is exact.

## Which corrections save a square?

The [graph theorem](../../experiments/E014-graphs/PROOF.md) allows many
cycles, missing terms and repeated use of one input. Take
$f_i(u)=u_i^2+(Lu)_i$ and let $M$ be $L$ with its diagonal set to zero.
If each row of $M$ has at most one nonzero entry, draw $i\to j$ for
each such entry. Let $s$ count isolated two-cycles. With a shared
constant the exact cost is
$$
d+\operatorname{rank}M-s.
$$

Completing a square absorbs a diagonal term. Rank counts how many
variables must be recovered linearly, since the nonzero columns of
$M$ have disjoint supports. An isolated pair can share one square.
Adding an incoming edge to the pair destroys that saving. The proof
allows a single square to combine any variables, even across components.

## What this means for the network

At seven the frequencies $1,2,4$ form a doubling cycle. The
[finite-grid proof](../../experiments/E008-cycle-three/PROOF.md#application-to-a-fixed-dictionary-at-seven)
shows that six fixed pure helpers and a paid constant cannot absorb
any nonconstant polynomial of degree at most two in the three
specified projections. Comparing cosine-sine cross terms isolates the
quadratic coefficients. The remaining marginal terms isolate the
linear ones. Consequently six adjustable squares are necessary, and
thirteen neurons in total suffice.

This exclusion concerns one prescribed dictionary. At seven the
[unrestricted minimum is twelve](../../experiments/E027-certificate/PROOF.md).
Owen's circuit reaches it, so an optimal circuit must depart from at least
one of the assumptions about the helpers, adjustable squares and paid
constant. This establishes a one-neuron cost for the restriction.

## What the signs buy at other moduli

The [signed construction](../../experiments/E015-signed/PROOF.md)
chooses two pure helpers per frequency pair by the sign of doubling.
The remaining squares can mix every projected pair. Inside this
dictionary the exact width at odd $p\ge3$ is
$$
2p-1-\mathbf 1_{3\mid p}-\mathbf 1_{5\mid p}.
$$

Order three gives a fixed pair and order five gives a swap. At fifteen
both occur, so twenty-seven neurons work. This is an upper bound for
unrestricted networks. Compared to the [one-sided purity threshold](../../experiments/E006-cycles/PROOF.md),
whenever five divides the modulus every minimum-width solution must
have a mixed table on each side.

For finite abelian groups of odd order the number of short cycles can
change at the same group size. At order twenty-five the cyclic group
uses forty-eight units in the dictionary, while the product of two
groups of order five uses forty-three.

## Evidence

These are paper audits of earlier exploratory arguments, with separate
internal reviews for [the first proof and grid reduction](../../reviews/V017.jsonl),
[the row exchange argument](../../reviews/V021.jsonl), [the graph theorem](../../reviews/V032.jsonl) and [the signed construction](../../reviews/V033.jsonl). The proofs here
have no end-to-end Lean verification. The default evidence rule expects
three random seeds, so the [ledger](PAGE.md) records weak evidence even
after the deductions passed review.
