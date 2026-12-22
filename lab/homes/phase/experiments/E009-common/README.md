# E009: Must one neuron mix both input tables at once?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

K06 and [E007](../E007-sides/BothSides.lean) require a mixed table on
each side. Their witnesses may be different. This is a test of the
stronger quantifier using the same network and Fourier conventions.
The [local survey](../../../../SCOUT.md) reviews the original width
question. We make no priority claim for the strengthening.

## From hunch to test

A subsession proposed an exploratory proof before registration. This
run is a prospective paper audit of that sketch. Assuming disjoint
mixed sets separates two supports on which the intended products occur.
Can the remaining inputs and offsets still cancel?

## Design

Take arbitrary real input tables and output columns at modulus five.
Require exact one-hot outputs with eight squared units. Count fits with
no active index whose two tables each have both nonconstant pairs. Try
to rule out all such fits by a kernel restriction argument, followed by
a cubic count and merging of proportional units. Check positions that
use only one input or have no matching frequency. Audit the constructive
example at eight and the all-pure example at nine independently.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Pin a single shared index, real weights, all table shapes and the two boundary controls. | pass |
| 1 | Does the disjointness assumption force a contradiction under every support pattern? | varies | Derive all rank statements and cover active, inactive, mismatched, constant-side and repeated directions. Recheck both controls. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:05:12Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can an optimal five-residue adder keep its mixed left and right units disjoint?

**Kill criterion:** A width-eight fit with disjoint sets of mixed input tables refutes the claim. A missing case or an unproved rank assertion makes the proof incomplete.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C4 | Zero exact width-eight modular adders at five lack an active neuron whose left and right tables each have both nonconstant Fourier pairs. | 0.81 | 2026-12-18T22:05:12Z |
<!-- /lab:prereg -->

## What would make this run worthless

Conflating two existential witnesses with one, assuming generic weights
or ignoring mismatched and constant rows would invalidate the audit.

## What each outcome would mean

A complete proof implies simultaneous mixing. A counterexample confines
the implication to separate witnesses. An incomplete argument leaves the
stronger claim unresolved.

## Results

[The argument](PROOF.md) proves a lower bound of one common mixed
neuron. It rules out disjoint sets of mixed tables. Only under that
contradiction hypothesis do the two kernel restrictions have rank two.
The [independent review](../../reviews/V020.jsonl) checked the ranks,
the two applications of the cubic obstruction, all leftover rows and
both control circuits. The eight-unit example has three common mixed
neurons and the nine-unit example has none. The exact least number
of common mixed neurons at eight is unresolved by this argument.

This is a paper result. The E007 Lean theorem gives separate witnesses.
