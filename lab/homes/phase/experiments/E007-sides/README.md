# E007: Can Lean verify both sides need mixing at width eight?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

[E004](../E004-mixing/PROOF.md) leaves a gap between the paper proof and
its formal cubic obstruction. [E005](../E005-minimum/README.md) supplies the
real Fourier basis. E006 tests a broader paper conjecture. This experiment
is an independent formal verification of a special case of that conjecture.

## From hunch to test

Exploratory arguments before registration suggested a proof using the
projection of the readout kernel to the two frequency blocks. The question
here is whether that argument follows in Lean from just the network equation.

## Design

Specify purity using the exact paired tables from E002. Prove from the
one-hot equations that every exact width-eight fit has a mixed left table
and a mixed right table. They need not be the same witness. Inactive terms
must be handled explicitly or shown impossible by minimality. As controls,
replay the exact mixed solution and construct a width-nine fit with a shared
frequency per unit. The target is exact equality on every coordinate.
Require a clean rebuild with only the three standard axioms used by E005.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | A pair of exact endpoint statements, including the unrestricted opposite side. | pass |
| 1 | Do Lean and independent replay certify both endpoints under the intended quantifiers? | varies | Both boundary fits and the unrestricted implication checked using only standard axioms, without warnings. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:49:22Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Must an exact width-eight network mix frequencies on each input side at modulus five?

**Kill criterion:** An exact one-sided pure width-eight solution refutes the statement. Any assumed rank or Fourier hypothesis at the endpoint, unhandled units or failure to compile leaves verification incomplete.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C3 | Lean certifies zero width-eight exact fits at five with all tables pure on either side, and certifies a fully single-frequency width-nine fit. | 0.79 | 2026-12-18T21:49:22Z |
<!-- /lab:prereg -->

## What would make this run worthless

An assumed purity condition on the opposite side, an unproved conversion
from tables to coefficients, or omitting offsets would change the statement.

## What each outcome would mean

A complete verification establishes a restriction on optimal circuits.
A pure counterexample would undermine the corresponding paper claim.
An incomplete proof records the outstanding lemmas without declaring a
mathematical counterexample.

## Results

[BothSides.lean](BothSides.lean) proves that every width-eight solution
has an active mixed table on each side. The two witnesses are quantified
separately. The minimum with all active left tables pure is nine even if
right tables are arbitrary. [Nine.lean](Nine.lean) attains nine with a
common pair per neuron and a paid constant. Swapping inputs gives the
same minimum on the right.

[SideFourier.lean](SideFourier.lean) derives the block equations from
the fit. [SideRank.lean](SideRank.lean) counts dimensions inside the
three-dimensional kernel of the readout, using the local direction
lemmas in [Directions.lean](Directions.lean). The cancellation of the
doubled harmonics would force a nonzero image in two disjoint output
planes. The [independent review](../../reviews/V015.jsonl) covers the
registered statements and both boundary constructions.

As a supplementary check, [Characters.lean](Characters.lean) proves that
the algebraic definition of purity coincides with an affine combination
of the two components of any one complex group character. The clean
replay with `lab/proofs/verify.sh` includes this equivalence. The default
evidence rule still expects random seeds, which these proofs do not use.
