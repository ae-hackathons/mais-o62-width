# E013: Can Lean certify the sharp minimum of three common mixed neurons?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

K08 and K10 give paper proofs. [E012](../E012-overlap/Overlap.lean)
checks the positive case only. We need a proof from arbitrary real
weights that overlap occurs in the first place.

## From hunch to test

Both prior arguments and a complementary restriction sketch preceded
registration. This prospective verification tests a known proposed
deduction. It makes no priority claim.

## Design

Assume the exact width-eight network equation at five and split the
rows by which input products occur. If no active neuron mixes on both
sides, the two off-diagonal interactions cannot both occur. Orient the
blocks to cover all rows with two restrictions on which local purity
holds. Compare the joint rank with two bounds from the cubic. Account
for the case when both interactions vanish. Require an unconditional
Lean endpoint, followed by the exact lower bound and a matching fit.
Check the E002 witness and the pure E007 control at nine.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Specify the unconditional existential and sharp bound using the same predicate as E012. | pass |
| 1 | Does a fresh check certify at least three simultaneous mixed indices from an arbitrary exact fit alone? | varies | End-to-end proofs without warning or additional axioms, explicit attainment at three and pure control at nine, and independent scope review. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:31:54Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can Lean exclude zero common rows and certify three as the minimum from the exact network equation?

**Kill criterion:** Any exact width-eight fit with fewer than three common rows refutes sharpness. A formal endpoint with extra assumptions or a failed rebuild leaves verification incomplete.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C4 | Lean certifies zero width-eight exact fits modulo five with disjoint sets of active left-mixed and right-mixed neurons. | 0.78 | 2026-12-18T22:31:54Z |
| H2 | N01.C5 | Lean certifies at least three distinct common mixed indices in every exact width-eight fit at five, attained by E002. | 0.77 | 2026-12-18T22:31:54Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming a common neuron, ignoring a constant side or offset, or leaving
a product or rank condition in the endpoint would defeat this test.

## What each outcome would mean

An unconditional proof verifies the common witness. The sharp result
also requires the positive case and the construction. Any unfinished
deduction will remain marked as paper only.

## Results

**Sharp count at five.** [Sharp.lean](Sharp.lean) proves `shared`,
`count_lower`, `count_witness` and `sharp_count`. For all real
width-eight fits, the set of active indices whose two tables both
fail purity has cardinality at least three. The explicit E002 fit
has exactly three such indices. At nine the pure E007 example has none.

### Why the zero case is impossible

Write the left coefficients of the two pairs as $x,y$ and the right
coefficients as $u,v$. The desired products are $xu,yv$. The target
has four independent nonconstant output components. Together with the
three-dimensional readout kernel, their columns span seven dimensions.
[StrongFourier.lean](StrongFourier.lean) obtains all the marginal and
interaction equations in both input orders using the same readout.

If there is no common index, the two desired products have disjoint
supports. [Separation.lean](Separation.lean) shows that at most one of
the interactions $x\otimes v,y\otimes u$ can occur. Otherwise the
columns on a matched support would be determined by just two entries.
They need at least three.

For instance if $y\otimes u$ vanishes, each index $i$ satisfies
$y_i=0$ or $u_i=0$. These two sets cover every row and may overlap.
On the first, the left marginal gives
$x^2$. On the second, the right marginal gives $v^2$ with the chosen
orientation. [Restricted.lean](Restricted.lean) identifies their real
and imaginary columns with the corresponding two-dimensional restricted kernel.
[Axes.lean](Axes.lean) supplies a nonzero parallel column for the
[cubic argument](../E007-sides/Directions.lean) using the remaining
interaction or, if both vanish, the offset terms. The joint space of
kernel and desired columns has dimension at most three on each set.
Together the two restrictions cannot cover a space of
dimension seven.

This supplies the nonempty premise of [E012](../E012-overlap/Overlap.lean).
The [concrete example](../E012-overlap/CountWitness.lean) reaches three
at indices 5, 6 and 7. The proof concerns a minimum. It does not classify
all optimal circuits or predict what training will find.

[Scope.lean](../../../../proofs/Scope.lean) restates the count using
complex characters directly. This supplemental check followed the
registered proofs. Replay from the repository root with
`lab/proofs/verify.sh`.
