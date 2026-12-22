# E002: Can eight neurons compute addition modulo five exactly?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

The public progress report gives approximate parameters. Our target is a finite exact identity. No prior local failure covers this construction.

## From hunch to test

Identify algebraic structure in the supplied tables, with particular attention to the two complex Fourier planes. A balanced circuit may share the cost of cancelling unwanted univariate terms.

## Design

Use public approximate weights only as discovery material. Construct eight pairs of real tables and eight real output vectors. Expand the squares and require the exact one-hot target on the entire domain. Check a destructive perturbation.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | a number or shape that data can check | pass |
| 1 | Check it against data | varies | the registered match criterion | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:06:44Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can eight neurons compute all one-hot sums modulo five?

**Kill criterion:** Any nonzero residual invalidates the proposed witness. Failure to construct one leaves existence open.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C1 | There exist eight real quadratic units giving zero mismatches across all 125 output coordinates. | 0.92 | 2026-12-18T21:06:44Z |
<!-- /lab:prereg -->

## What would make this run worthless

Rounding a small residual to zero, applying argmax, or discarding the constant output would invalidate the check.

## What each outcome would mean

A witness reduces the upper bound to eight. A failed candidate says nothing about the minimum.

## Results

[The construction](PROOF.md) gives all weights and derives the three shifted squares. [Eight.lean](Eight.lean) proves the witness for all 125 scalar equations. With only the constant column deleted, coordinate zero differs from the target by one fifth on every input pair. The independent thesis review is V007. Run `lab/proofs/verify.sh` from the repository root.
