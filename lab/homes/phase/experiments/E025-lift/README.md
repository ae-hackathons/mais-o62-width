# A verified construction for vector addition

## Why this runs

[E024](../E024-vectors/PROOF.md) proposes exact widths and an interpretability theorem for vector addition. This follow-up targets the upper bound and the behavior of the attaining example. The [scalar proof](../../../../proofs/Scope.lean) supplies a building block.

## From hunch to test

This is a verification task. The paper construction, count and ablation were known before this design. The proposed induction on linear forms also precedes registration. The new test is a quantified Lean proof over the real numbers for every dimension. Neither an empirical fit nor verification of the scalar circuit by itself settles this test.

## Design

Let $q=(5^r-1)/4$. Use all vectors of length $r$ with entries in the five-element additive group. For each of $q$ directions take a linear map to five residues with an additive section back to vectors. Try extending a family by one coordinate using the new coordinate itself and every old map plus a scalar multiple of the new coordinate. The number of directions is then $1+5q$. Compare projections of the sum with those of the output vector. The number of matching projections should recover the indicator of equality by an affine rescaling.

Each projection calls the same scalar circuit with one constant and seven other units. Fold all constant coefficients and the affine correction into the readout of a single neuron whose activation is one. Charge every other neuron individually. Require actual tables and output vectors, a finite index type with proved cardinality, and a universal one-hot equality for their weighted sum. Use exactly these weights also for the count and ablation.

A simultaneous mixer contributes a nonzero summand somewhere and both of its tables fail the single-character test. A table passes that test if it is constant plus a real linear combination of both components of one complex character, normalized at zero and multiplicative under addition. Pulling a table back along a projection should preserve and reflect this property by composition in the two directions. Check activity independently of frequency support.

Require a single general proof covering dimension zero (one output, one paid constant, no mixers), one (the scalar case) and two (43 units, 18 active simultaneous mixers, shift $-1/25$). Replay from source with the pinned environment, reject warnings and any theorem depending on axioms beyond propext, Classical.choice and Quot.sound. Seek independent statement and proof review.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the general formulas and the dimension-two specialization before Lean verification. | pass |
| 1 | Does Lean verify one indexed network with the required output, activity count, width and ablation for all dimensions? | varies | Require clean pinned replay under the stated axioms and independent review. Record partial coverage explicitly. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:28:51Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can Lean check the full vector construction, shared constant, and mixer count in all dimensions?

**Kill criterion:** A counterexample refutes its prediction. Missing proof, extra axioms, circular assumptions or dimension-specific checking leave the affected prediction inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C8 | For all r≥0, Lean verifies an exact real one-hot vector adder modulo five of width 1+7q where q=(5^r−1)/4. | 0.94 | 2026-12-18T23:28:51Z |
| H2 | N01.C8 | Lean verifies that the same circuit has exactly 3q active neurons whose left and right tables each fail the single-character test. | 0.88 | 2026-12-18T23:28:51Z |
<!-- /lab:prereg -->

## What would make this run worthless

An unproved incidence hypothesis, a free constant, separate witnesses for the fit and count, treating neuron labels as proof of mixing, or checking only a bounded set of dimensions invalidates the affected conclusion.

## What each outcome would mean

| Outcome | Consequence |
|---|---|
| Holds | The stated upper construction has a replayable proof in all dimensions. |
| Fails | Pinpoint the counterexample and revisit the paper formulas. |
| Partial or inconclusive | Record exactly which claims remain unverified. |

Ablation concerns only the displayed circuit. None of these tests proves the vector lower bound.

## Results

[VectorFive.construction](VectorWitness.lean) proves both predictions for the same tables and readout. [VectorGrid](VectorGrid.lean) builds the directions and their sections, [VectorCircuit](VectorCircuit.lean) proves the width, fit and deletion formula, and [VectorMix](VectorMix.lean) counts the active simultaneous mixers. The witness starts at one paid square in dimension zero. At dimension two it has 43 rows, including 18 simultaneous mixers. Deleting the shared square changes coordinate zero by $-1/25$ for every input.

[V056](../../reviews/V056.jsonl) independently replayed the pinned [verification script](../../../../proofs/verify.sh), checked the eight named vector results and audited the dimension-two statement. These are upper bounds by construction. The matching lower bounds depend on [E024's paper argument](../E024-vectors/PROOF.md).
