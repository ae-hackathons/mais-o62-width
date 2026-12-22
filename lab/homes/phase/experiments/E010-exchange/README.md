# E010: Do all cycles longer than two require the full paired construction?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

The two corrections in [E002](../E002-eight/PROOF.md) share three squares
(K02). [E008](../E008-cycle-three/PROOF.md) bounds the possible saving by
one square and rules it out at length three. Can any longer cycle save one?
The lab search on 2026-12-18 for cyclic, shifted squares, exchange and
weighted shift found no prior local refutation. This audit makes no claim
of priority.

## From hunch to test

“Does attaining the derivative lower bound force diagonal symmetrizability
of the weighted shift?” If so, an invertible rescaling of the output rows
would have to turn each one-way edge into an edge with a matching reverse.

The complete exploratory proof in `.proof-cache/cyclic-rank.md` was read
before registration. The proposed rescaling for the two-cycle control also
predates registration. H1 gives the prior confidence in that argument
after seeing it. This experiment registers the verification criteria only.

## Design

Take independent real variables $u_1,\ldots,u_d$, indexed cyclically.
For arbitrary $\lambda_i\in\mathbb R\setminus\{0\}$ let $r$ be the fewest
real affine squares whose linear span with the constant contains all
$u_i^2+\lambda_i u_{i+1}$ identically. A square may mix all the variables.
Allow arbitrary offsets and readout coefficients. The predicted saving
$2d-r$ is exactly zero for every $d\ge3$. The question concerns the number
of squares. It leaves the form of optimal constructions open.

1. Derive the rank bound from the Jacobian. At equality, start with any
   basis of slope rows. Check both changes of basis that are needed to
   reach every other subset. Account for zero rows, padded readouts,
   repetitions and dependent subsets without a genericity assumption.
2. Compare two bases sharing $d-1$ rows. Track the kernels on both sides
   of the matrix products. Prove every denominator nonzero before dividing,
   and check whether one common diagonal row rescaling forces symmetry.
3. Expand the paired upper bound. Check that a two-cycle with any nonzero
   real weights attains three by changing variables in E002, then undo
   each output scaling separately. Finally set $\lambda_d$ to zero in a
   longer cycle. Check the upper bound $2d-1$ by dropping the linear
   extraction of $u_1$. This control makes no assertion of optimality.

Every equality and rank condition must hold exactly on paper. There is no
sampling. A proof for finitely many lengths cannot verify H1.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | What necessary symmetry would a one-square saving impose, and where could it fail? | Paper only | State the predicted saving, the symmetry condition and both exceptions. | pass |
| 1 | Do the exchange and symmetry proofs cover arbitrary real parameters and pass the construction checks? | Paper only | Exact proof for every d at least three, with a matching upper bound and successful two-cycle and deleted-edge controls. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:06:46Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can any real cycle of length d at least three save one of the 2d affine squares when every correction is nonzero?

**Kill criterion:** Any representation with fewer than 2d squares in scope refutes the claim. A gap in the argument or a failed control leaves the audit inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N02.C4 | For all d at least three and all nonzero real λ_i, recovering every u_i² + λ_i u_{i+1} cyclically by real linear readout of affine squares modulo constants requires exactly 2d squares. | 0.94 | 2026-12-18T22:06:46Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming every subset is a basis, using positivity to treat signed weights,
or ignoring a failed control would invalidate this audit. A polynomial
identity on all real inputs cannot be inferred from a finite grid here.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | Every longer cycle requires the cost of the paired construction. | Give the derivation and controls to a fresh critic. |
| Fails | An exact witness saves a square in scope. | Record the witness and locate the broken implication. |
| Inconclusive | A proof step or control remains unresolved. | Preserve the established bounds and isolate the gap. |

## Results

**Clarification after independent review V021.** The pre-run warning
about finite grids was too broad. To infer equality on all real inputs
from equality on a finite set, one must show the set determines the
polynomials in question. For example, a Cartesian product of three
distinct real values per coordinate suffices here. Fix all coordinates
but one at grid values. The difference of the two expressions has degree
at most two in the remaining coordinate, so its three roots make it
identically zero along that line. Repeating this argument one coordinate
at a time extends equality to all of $\mathbb R^d$. In contrast,
$u_1^2-u_1$ vanishes everywhere on $\{0,1\}^d$ but fails at $u_1=2$.
H1 concerns the full real domain and the proof uses no grid evaluations.

The [paper proof](PROOF.md) derives the zero saving predicted by H1.
At equality in the derivative bound, two changes of basis permit any
single exchange. Both kernel recurrences force the nonzero coordinates
needed for a common diagonal rescaling. That rescaling would make the
weighted shift symmetric, impossible on a directed cycle of length at
least three. The paired squares give a matching upper bound.

Both controls work. At length two, rescaling each output separately
extends the three-square identity to every nonzero signed pair. Setting
$\lambda_d=0$ at any longer length removes the linear term in $u_1$.
The single square $u_1^2$ and the remaining pairs then give the upper
bound $2d-1$.
