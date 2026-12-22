# How many directions must an output pair use?

## Why this ran

The December 18 check of [MAIS-O62](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and the [progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) leaves the minimum at seven open. In the lab, [E016](../E016-deficit/PROOF.md) sets a lower bound of twelve. A search for support arguments found [E019](../E019-split/PROOF.md), including a local obstruction on four or fewer rows. No priority claim.

## From hunch to test

A pure side on an entire support may force the two remaining right frequencies into the span of that pure side. Their phases could then conflict with a marginal identity. The outline of this argument preceded registration, including the candidate five-row reduction. This is a retrospective paper check and has no Lean verification.

## Design

Take any width-twelve real quadratic one-hot fit at seven, with no separate output bias. Project away any nonzero-sum column. Choose any minimizing pair of real subspaces in the sense of E016, and require that all three frequency pairs are active and connected through intersecting retained readout supports. No conclusion assumes that such a fit exists. The test does not use the outcome of E018.

On the support of each chosen output, measure the real rank of the centered table separately on each input side. A rank-two side must already span the chosen frequency plane. Use the tight count to constrain the other side. Verify that a basis for the complementary multiplication can be chosen without assuming that those rows have no coefficients at the original frequency. Check both the nonzero and vanishing alternatives for unwanted frequencies. Deduce a lower bound on support size only under the stated premises.

For controls, the pure block at seven uses just two directions at width thirteen. Compute the support sizes and ranks for the actual width-eight network at five after removing its constant. Neither comparison establishes a width-twelve fit.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Fix the conditional quantifiers, rank threshold and comparison circuits. | pass |
| 1 | Does a rank-two side contradict the marginal and interaction equations, including cases where the other coefficients vanish? | varies | Confirm only with complete coverage of rank two on either side, matching positive controls and independent review. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:03:19Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** In a connected three-pair projection at seven, can any readout support have slope rank two on even one input side?

**Kill criterion:** A width-twelve fit with three connected active pairs and rank two on a support refutes the claim. A missing implication or control gives an inconclusive audit.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C7 | Zero connected three-pair projections of exact width-twelve adders at seven have centered slope rank below three on either side of any output support. | 0.88 | 2026-12-18T23:03:19Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming every column occurs in every output, confusing a centered row rank with the number of mixed neurons, or ignoring the complementary slopes at the original pair would invalidate the check.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | Each pair must see at least three directions per side. | Investigate the smallest permitted support. |
| Fails | A fit realizes rank two. | Replay the fit independently. |
| Inconclusive | A rank or marginal argument is incomplete. | Identify and test the remaining alternative. |

## Results

The [paper argument](PROOF.md) passed [independent review](../../reviews/V044.jsonl).
Every support in the connected case has rank at least three on each
input side, hence at least five rows. The pure block at thirteen has
four rows of rank two per side and fails the necessary tight count.
At five the eight-unit example has two supports of size five, each
with rank three per side.

An additional deduction using interaction independence gives an actual
neuron mixing the chosen pair with another on each side. These witnesses
need not have the same index. The registered test concerns ranks. There
were no misses or random trials. Width twelve remains open.
