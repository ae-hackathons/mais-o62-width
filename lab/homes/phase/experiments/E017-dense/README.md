# What does a dense readout require of the two inputs?

## Why this ran

The [E016 paper](../E016-deficit/PROOF.md) leaves one width unresolved at seven. The December 18 recheck of [MAIS-O62](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and the [progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) found no solution there. Searching the lab for interpolation and seven found no such constraint. Priority remains unassessed.

## From hunch to test

A first exploratory sketch hoped to rule out every dense readout. Its degree count was too optimistic. Two exceptional degrees remain at seven. The present test asks whether an actual fit must fall into those remaining cases. This is a retrospective paper audit of the narrower sketch. The original stronger question remains open.

## Design

Start with width $2p-2$ at odd $p\ge5$. Eliminate one column with nonzero sum by the [E003 projection](../E003-seven/PROOF.md). Density means that every remaining projected readout column uses every nonconstant frequency pair. Center the two input tables separately in each remaining neuron. Regard them as two matrices with a row per neuron and a column for each possible input. The tested quantity is the real dimension of the intersection of their column spaces in the same neuron coordinates.

Derive all restrictions on the input coefficients from the interaction identity. Treat possible zero entries and repeated interpolation nodes. If the spaces overlap substantially, test whether proportionality by low-degree rational functions is forced on the nodes. Check polynomial identities even at points where the numerator and denominator of a candidate pair both vanish. Use single-input marginal cancellation to test the cutoff.

Check that an interaction-only dense interpolation construction can have large overlap, the order-three circuit can share two dimensions, and the known width-eight solution at five has a sparse projection when its constant is removed. These checks concern hypotheses of the argument. They cannot exclude other fits.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Specify the dimension cutoff, density condition, three controls and limitations before the audit. | pass |
| 1 | Does the intersection bound follow without assuming distinct nodes or particular table coefficients? | varies | Confirm each hypothesis only with a gap-free derivation, correct controls and independent review. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:54:05Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** At seven and width twelve, can every projected column use every frequency pair while the centered activation spaces share three dimensions?

**Kill criterion:** Any exact fit satisfying density and sharing at least three dimensions at seven refutes H1. Missing cases or a failed control give an inconclusive audit.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C4 | For any exact width-twelve fit at seven, every dense projection leaves at most two shared real dimensions between the two centered input column spaces. | 0.86 | 2026-12-18T22:54:05Z |
| H2 | exploratory | The same upper bound of two holds at every odd p at least five for width 2p−2 after every dense projection. | 0.81 | 2026-12-18T22:54:05Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming that all input frequencies occur, counting only generic configurations, or applying the result to sparse readouts would invalidate the test. An incomplete proof will be reported as inconclusive.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | A dense readout forces small overlap. | Test the remaining dimensions. |
| Fails | A fit with larger overlap exists. | Audit its exact weights. |
| Mixed or inconclusive | Identify the unsupported step or modulus. | Check just the surviving case. |

## Results

The [paper proof](PROOF.md) and both hypotheses passed [independent
review](../../reviews/V038.jsonl). The bound is two. At seven each
centered input space has dimension six in eleven dimensions, so at
least one dimension is shared. The interaction-only example allows
six shared dimensions. A single marginal identity rules out three
or more under the density assumption.

No dense fit is constructed. One and two shared dimensions remain
open, as do sparse readouts. This retrospective audit has no Lean
verification and no random trials.
