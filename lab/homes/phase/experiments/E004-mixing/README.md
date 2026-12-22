# E004: Must a minimum-width adder mix frequencies inside a neuron?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

Can a compact exact solution still be explained one neuron at a time, with
one frequency for both input tables? This asks about the architecture in
[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md)
using the single-frequency definition in
[MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md).
E001 covers the initial literature search. The lab had no prior result on
mixing. The proof idea predates registration. This record audits that argument.

## From hunch to test

Complex multiplication separates the two conjugate pairs of fifth roots of
unity. Squaring in one frequency plane produces a term in the other. A
width-eight network would have little freedom to cancel these terms while
keeping each unit in one plane.

## Design

Allow arbitrary shifts of the real tables. Separate the centered mixed
coefficients, which identify an input frequency unambiguously, from the
marginal coefficients, which can cancel across the two blocks. Derive
necessary real dimensions. Check every partition of at most eight units
by inequalities, including any constant neurons and single-input terms.
Reconstruct the standard width-nine Fourier fit as a boundary check.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Derive necessary dimensions for every frequency partition | pass |
| 1 | Can all one-input coefficients vanish at width eight, and does the nine-unit control survive? | varies | No feasible eight-unit case and a direct nine-unit check | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:12:33Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can every unit in a width-eight exact adder use one common frequency for its two input tables?

**Kill criterion:** An all-single-frequency exact fit at width eight refutes the claim. Unhandled zero, one-sided, offset or rank cases invalidate the proof.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C3 | Zero exact all-single-frequency fits exist at width eight for modulus five. This audits a previously developed proof outline. | 0.94 | 2026-12-18T21:12:33Z |
<!-- /lab:prereg -->

## What would make this run worthless

Ignoring cross-block cancellation, omitting degenerate units or assuming
that complex linear independence follows from real independence would
invalidate this test.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | The single-frequency minimum is nine | Compare with E002 |
| Fails | Eight units can remain pure | Inspect the counterexample |
| Mixed / inconclusive | A case survives the audit | Isolate a sharper lemma |

## Results

The [proof](PROOF.md) excludes all single-frequency circuits through width
eight and verifies the known nine-unit fit by trigonometric identities.
Section 4 adds a deduction beyond the original audit. Even allowing different
frequencies on opposite sides of a unit leaves width eight impossible if
each table uses only one frequency. This is a paper proof.

After the paper review, [Cubic.lean](Cubic.lean) checked the four-direction
argument from Section 3. The matrix in `sqMap` represents an arbitrary
real-linear map on complex numbers. `Q` is the determinant of the image
of the square and the original direction. Four pairwise nonparallel zeros
force every matrix entry to vanish. This leaves the block reductions and
the individual-table strengthening on paper.
