# E014: Which directed corrections allow several affine squares to be saved?

[Experiment page](PAGE.md) · [Card](card.json) · [Log](LOG.md)

## Why this ran

[E002](../E002-eight/PROOF.md) shares three units between two corrections
(K02). [E008](../E008-cycle-three/PROOF.md) rules out a saving at length
three (K07). [E010](../E010-exchange/PROOF.md) extends that exclusion to
a single longer cycle (K09) and gives an upper bound after deleting an
edge. What if linear terms are missing, repeated, or split across cycles?
A unit may use variables from several components. Adding separate lower
bounds would need justification.

The local search on 2026-12-18 for affine squares, graph cycle, indegree,
slopes, weighted permutation and saving found no conflicting lab result.
Priority outside the lab is unassessed. This is a paper audit. It makes
no claim of Lean verification, unrestricted network width, or a transfer
from all real inputs to a finite grid.

## From hunch to test

“Can a minimal subspace with too few active slopes force an isolated short cycle or a missing input term?”

The full [exploratory sketch](../../../../../.proof-cache/perm.md),
including the partial graph extension and diagonal shifts, and the E010
proof were available and read before registration. Both priors reflect
that knowledge. This experiment sets verification criteria for existing
predictions. Its two hypotheses overlap because a single cycle is a
special case of the graph theorem.

The proposed argument pads a putative short list with unused squares.
On a subspace where too few slopes survive, the remaining readout
supports should be forced to agree around each active cycle. If a pair
with an incoming branch could still save a unit in addition to the new
source's saving, the proposed count would already fail in three variables.

## Design

### Model and predictions

Take $d\ge1$ real variables. Each output is $u_i^2$ or
$u_i^2+\lambda_i u_j$ for a nonzero real weight of either sign. Draw
$i\to j$ and write $\sigma(i)=j$ in the second case.
A zero weight means an absent edge. A loop
counts toward both degrees. Several outputs may use the same $u_j$.
Let $p$ count vertices of indegree zero, including isolated vertices.
Let $s_0$ count cycles of length one or two with no incoming edge from
outside the cycle, once per cycle. Outdegree is at most one.

Minimize $r$ over identities
$$
f_i(u)=q_i+\sum_{a=1}^{r}c_{ia}(x_a u+t_a/2)^2
\quad\text{on all of }\mathbb R^d .
$$
The slopes, offsets and readout are arbitrary real parameters, with
one free constant function and a separate coefficient for each output.
The paired construction uses two squares per coordinate. H1 predicts
zero saving $2d-r$ on every single cycle of length at least three (C4).
H2 predicts zero residual $2d-r-p-s_0$ on every allowed graph (C5).
Record the graph residual as `predicted` and `observed` and the single
cycle saving separately. Require exact universal lower bounds and
matching upper bounds. There is no sampling or numerical tolerance.

### Proof checks

1. Start below the predicted minimum. Pad with one unused coordinate
   square per source and one per isolated short cycle. Choose a
   least-dimensional nonzero $W$ on which fewer than $2\dim W$ slopes
   remain active. For every nonempty subset $J$ of those slopes with
   restricted rank $r_J$, check $|J|\le2r_J-1$ via its common kernel,
   treating the full-rank case separately. Count indices even for repeated
   slopes. Keep zero slopes and zero readouts admissible.
2. Compare quadratic and linear coefficients on $W$, retaining the full
   slope on one side of the polarized quadratic identity. For each
   nonempty active readout support, verify equality in the rank bound,
   equality of full and restricted ranks, and inclusion of the coordinate
   row in the full span. Check the converse for an empty support and why
   an unused padded row rules out its coordinate being active.
3. Check that activity propagates from a target to **every** predecessor,
   including when several edges meet. Trace incoming edges back to a
   cycle. Use the outdegree bound to prove that the original vertex is
   on that cycle and that an outside edge into it is impossible. This
   must cover sinks, branch points, loops and disconnected graphs.
4. Call a set tight when $|J|=2r_J-1$. Check that tight sets with intersecting
   spans of positive dimension intersect tightly and span exactly the
   intersection there. Restrict to the annihilator of a proposed smaller
   tight support containing the required coordinate in its span. Verify
   the quotient rank and zero-product inequality. Deduce support inclusion
   along an active edge, then equality around a cycle.
5. On a common support, prove that the images of the full and restricted
   slope matrices coincide. Verify that coordinate functionals descend
   and remain independent there. Check the dimensions in the identification
   of each rescaled coordinate kernel with the orthogonal complement of
   this image. Use diagonal readouts only on their nonzero support.
   For $b=\sigma(j)$ choose $i$ distinct from $j,b$. Verify that the
   diagonal ratio sends the $i$ kernel onto the $j$ kernel, and that
   proportionality on the $i$ kernel contradicts independence of the
   $b,\sigma(i)$ functionals there. Test the choice explicitly at length
   three and identify why it fails at length two.
6. Expand all upper bounds. For a signed pair check the real cube root,
   two individual output scalings, and all three interpolation points.
   Check coverage of every requested linear term outside isolated cycles.
   Allow further diagonal terms $\mu_i u_i$ by translating inputs in both
   directions, tracking all output constants. Verify the count when a
   loop cancels, with and without outside predecessors. For the matrix
   $M$ of off-diagonal terms check the equivalent $d+\operatorname{rank}M-s_2$
   formula, with $s_2$ the isolated two-cycle count, using disjoint
   supports of nonzero columns.

### Boundary controls

All rows allow either sign on every present edge. Unlisted edges are
absent. Each prediction concerns the minimum, including the deleted-edge
case where E010 gives only a construction.

| Graph | Predicted minimum | Check beyond counting sources and cycles |
|---|---:|---|
| One isolated vertex or one loop | 1 | Compare the quadratic coefficient and complete the square. |
| Isolated two-cycle | 3 | Use a nonzero off-diagonal entry and verify signed interpolation. |
| Directed path on $d\ge2$ vertices | $2d-1$ | Check the minor on rows $1,\ldots,d-1$ and columns $2,\ldots,d$ in path order. |
| $1\to3,\ 2\to3$ | 4 | Compare the rank from a surviving edge with the cost of extracting $u_3$ once. |
| $1\to1,\ 2\to1$ | 3 | Check the edge from vertex 2 survives a diagonal change. |
| $1\leftrightarrow2,\ 3\to1$ | 5 | Test rows $1,3$ and columns $2,1$ against all diagonal changes. |
| Two disjoint pairs, one loop and one isolated vertex | 8 | Exhibit one minor using edges from both pairs in a single matrix. |
| One directed triangle | 6 | Compare the support obstruction with E010's exchange proof. |
| Two disjoint directed triangles | 12 | Apply the global support argument with unrestricted cross-component mixing. |

For the minor checks, first derive that the slope rows must span all
coordinates from the quadratic terms. Choose any $d$ independent slopes
and simultaneously zero their affine forms at one input point.
At most $r-d$ units then contribute
to the Jacobian, whose off-diagonal entries are fixed. For each indicated
minor check its determinant for arbitrary diagonal entries. This provides
an independent lower bound on those examples. The two-triangle case
specifically tests the global argument. Separate single-cycle bounds
alone cannot certify it.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | What does the proposed graph count predict for long cycles, paths, branches and isolated or attached short cycles? | Paper only | Specify both residuals and the boundary predictions, and identify which implications would rule out further savings. | pass |
| 1 | Do the support argument, constructions and independent checks establish both exact counts for arbitrary real parameters? | Paper only | Prove both universal equalities, with matching constructions, exact control counts and invariance under diagonal shifts. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:34:52Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can any mixing of slopes save more squares than counting sources and isolated cycles of length one or two predicts?

**Kill criterion:** An exact counterexample to either minimum refutes that prediction. An unresolved proof gap or failed validity check leaves the audit inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N02.C4 | For every single cycle of length d ≥ 3 with nonzero real weights, the minimum number of real affine squares spanning the corrected squares modulo constants is exactly 2d. | 0.98 | 2026-12-18T22:34:52Z |
| H2 | N02.C5 | With at most one nonzero real correction edge per output, the exact affine-square saving from 2d modulo constants equals the number of indegree-zero vertices plus the number of isolated cycles of length one or two. | 0.93 | 2026-12-18T22:34:52Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming componentwise additivity, silently imposing full rank on a
singular correction graph, or excluding mixed, repeated or unused slopes
would invalidate the lower bound. A failed validity check or unresolved
logical step precludes an affirmative verdict. The control examples
cannot substitute for a proof over every dimension and weight.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Both hold | The correction graph determines exactly how many units can be saved. | Request independent proof review. |
| A prediction fails | A certified counterexample refutes the corresponding equality. | Give the witness and identify the broken implication. |
| Mixed | The cycle count survives a certified failure of the graph extension. | Preserve the cycle result and isolate the counterexample. |
| Inconclusive | A proof obligation or validity check is unresolved. | Identify the gap and retain only established bounds. |

## Results

**Step 0.** The [predictions](PREDICTIONS.md) give zero saving on a
single long cycle and zero residual $2d-r-p-s_0$ on every allowed
graph. The control table distinguishes missing linear inputs, branches
and cycles with an outside predecessor.

**Step 1.** The [paper audit](PROOF.md) derives both equalities.
For outputs $u_i^2+(Lu)_i$ let $M$ be $L$ with the diagonal set to zero.
Draw $i\to j$ for $M_{ij}\ne0$, from the output to the input it requests.
If each row has at most one such entry, the minimum is
$$
r=d+\operatorname{rank}M-s_2,
$$
where $s_2$ counts two-cycles with no outside incoming edge.
The unrestricted diagonal disappears by an invertible translation.
In the convention that allows a loop as the only correction at its
vertex, this is $2d-p-s_0$.

The decisive lower bound uses a single subspace across the graph.
Counting incoming edges shows that active vertices form isolated cycles.
The readout supports must coincide along such a cycle, forcing an
impossible dependence of three coordinate functionals when its length
exceeds two. Signed interpolation supplies the matching cost on pairs.

All [recorded counts](facts.json) match the predictions. For the
distinction raised by [review V029](../../reviews/V029.jsonl), two
disjoint triangles have $\operatorname{rank}M=6$ while a diagonal
change can reduce the Jacobian rank to four. Its uniform rank bound
gives ten squares. The full proof gives twelve even if a unit mixes
both triangles. An isolated pair needs three squares. Adding a third
vertex pointing into it raises the minimum to five, confirmed separately
by a minor that survives every diagonal change.

### How the control tables correspond

[Independent review V032](../../reviews/V032.jsonl) passed both
predictions. Its first note asks which cases the phrase “first seven
rows” covers in the [proof](PROOF.md#independent-boundary-checks).
These are rows 1–7 of the [registered boundary controls](#boundary-controls).
The [prediction table](PREDICTIONS.md) splits the first row into an
isolated vertex and a single loop, so the same checks cover rows 1–8
there, through the graph with two disjoint pairs, a loop and an
isolated vertex. The two triangle cases occupy rows 8–9 here and
9–10 in the prediction table. Their sharp lower bounds use the
[common support argument](PROOF.md#why-a-common-support-cannot-serve-a-long-cycle).
