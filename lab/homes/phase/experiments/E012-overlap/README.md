# E012: Can Lean exclude precisely one or two common mixed neurons?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

K10 and [E011](../E011-count/PROOF.md) give a paper argument. One
part uses only the rank of four row classes and the interaction
coefficients. This experiment checks that part in Lean. Its conditional
statement is exploratory so it cannot by itself support the full count.

## From hunch to test

The positive-overlap paper proof predates registration. Arithmetic
identities for the interaction products and kernel restrictions were
considered during design. The verification is prospective.

## Design

Use the real network equation and definitions in [E007](../E007-sides/BothSides.lean).
For arbitrary exact fits, prove that any nonempty set of all active
common mixed neurons contains at least three distinct indices. An
equivalent statement excludes a common count of one or two. Prove all
support and Fourier reductions internally. Rebuild the local proof
modules cleanly, inspect the axioms and ask for independent type review.
Replay the exact fits in E002 and E007, checking common counts from
their explicit tables. For the eight-unit control also prove in Lean
that exactly the indices 5, 6, 7 are active with both tables mixed.
This checks the upper bound in C5. The zero case at width eight is
outside this registration.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Specify positive count as an explicit premise or exclude exactly one and two. Include arbitrary real weights. | pass |
| 1 | Does the exact implication compile with all Fourier and rank steps proved? | varies | A clean build with only propext, Classical.choice and Quot.sound, no warnings, both boundary control replays and an independent statement check. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:22:53Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can an exact eight-unit circuit at five have precisely one or two active neurons with both tables mixed?

**Kill criterion:** A fit with exactly one or two common units refutes the implication. Unchecked assumptions, axioms, warnings or incomplete proofs leave verification inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | exploratory | Lean excludes all exact width-eight fits modulo five containing precisely one or two active neurons with both tables mixed. | 0.71 | 2026-12-18T22:22:53Z |
| H2 | N01.C5 | Lean verifies that the exact width-eight construction has precisely three active neurons with both tables mixed, giving the upper half of the count claim. | 0.96 | 2026-12-18T22:22:53Z |
<!-- /lab:prereg -->

## What would make this run worthless

Leaving dimension or product assumptions on the final theorem, assuming
a stronger notion of nonempty overlap, or counting inactive units would
leave the intended implication unchecked.

## What each outcome would mean

A clean check verifies the positive-count step. A counterexample
undermines E011. A partial formalization leaves the paper audit intact
unless it reveals an actual deduction error.

## Results

**The positive count is at least three.** [Overlap.lean](Overlap.lean)
proves this with the nonempty premise visible in `positive_three`.
[CountWitness.lean](CountWitness.lean) verifies the network equation and
the exact set of active mixed indices 5, 6 and 7 for the same weights.

[FullFourier.lean](FullFourier.lean) derives the coefficients and the
overlap predicate from arbitrary real tables. [JointRank.lean](JointRank.lean)
gives the seven-dimensional span. [Exclusive.lean](Exclusive.lean)
uses [ProductLines.lean](ProductLines.lean), [Crossing.lean](Crossing.lean)
and [Sampling.lean](Sampling.lean) to bound the coordinates needed to
determine its restriction to each exclusive block. If a coordinate outside
both supports supplies another dimension, [Remainder.lean](Remainder.lean)
forces a saving of one coordinate on an exclusive block. With only one
or two common rows this leaves at most six coordinates determining a
seven-dimensional space.

[V027](../../reviews/V027.jsonl) independently replayed all modules
and checked finite counts. E012 alone leaves zero at width eight open.
The pure nine-unit construction gives zero at the larger width.
