# Can two active pairs or disconnected supports survive at seven?

## Why this ran

The December 18 check of [MAIS-O62](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and the [progress note](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) left the case at seven unresolved. The [E016 argument](../E016-deficit/PROOF.md) excludes eleven. Searching the lab for singleton and support arguments found no exclusion at twelve. No claim of priority.

## From hunch to test

A three-row singleton cannot kill its own doubled harmonic. With enough external rows cancellation might become possible. A collaborator derived candidate exclusions in the exploratory seven-residue notes before registration. This is a retrospective paper audit with no new trials.

The [full exploratory draft](../../../../../.proof-cache/seven-original.md)
of both exclusions predates registration. No Lean verification or priority
is claimed.

## Design

Use the E016 projection on an arbitrary real width-twelve one-hot fit at seven without free output bias. Choose any minimizing nonzero pair of subspaces as in E016, counting a row if either input slope survives. A frequency pair is active if its readout uses at least one retained row. Join pairs whose retained readout supports overlap. Distinguish exactly two active frequency pairs from all three active in a disconnected graph. The lone active case belongs to E018. A connected three-pair graph is outside both predictions.

Count all possible component sizes and remainder sizes. Prove a local obstruction for at most four rows when one side is pure in the chosen pair and the support saturates the E016 rank inequality. Check whether a dependence on remainder products can supply a correction. In a joint two-pair component, check missing input coefficients as well as full columns. Do not impose symmetry, generic coefficients or a specific helper dictionary.

The four-row pure Fourier circuit should evade any tight-support obstruction. Check also why the exact eight-unit fit at five evades the missing-frequency proof. A verified counterexample requires all outputs on all pairs and the claimed support pattern. A proof gap is inconclusive.

Before using minimality, check that shortening any projected list would
give an eleven-unit one-hot fit by adjoining one constant, in conflict
with E016. Keep the actual projection unchanged throughout.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Specify both forbidden cases, the definition of active and the positive controls before the check. | pass |
| 1 | Do the case counts, cancellation arguments and positive controls survive the audit? | varies | Confirm each exclusion only if every subcase has a proof, the positive controls pass and independent review finds no unresolved blocker. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:57:19Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can a smallest deficient pair of subspaces leave exactly two active pairs, or three with a disconnected graph of output supports?

**Kill criterion:** A verified fit with an excluded pattern refutes that exclusion. A gap in a rank, zero-set or offset step leaves the affected conclusion open.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C6 | Zero width-twelve exact fits at seven admit an E016 projection and minimizing subspace pair with exactly two active frequency pairs. | 0.84 | 2026-12-18T22:57:19Z |
| H2 | N03.C6 | Zero width-twelve exact fits at seven admit three active frequency pairs with disconnected supports under an E016 projection and minimizing subspace pair. | 0.92 | 2026-12-18T22:57:19Z |
<!-- /lab:prereg -->

## What would make this run worthless

Discarding rows with zero interactions, assuming a full column on both inputs without proof, or confounding active frequencies with active neurons would invalidate this audit.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | Both patterns are excluded. | Combine with separate evidence on one and three connected pairs. |
| Fails | A narrower circuit exists with a listed pattern. | Replay the fit independently. |
| Mixed or inconclusive | One or more cases remain open. | Record the precise gap and retest that case. |

## Results

The [paper proof](PROOF.md) excludes both patterns and passed
[independent review](../../reviews/V041.jsonl). For two active pairs
in a connected group, seven rows carry them and the other four cannot
correct the relevant marginals. After accounting for missing input
coefficients, the same weighted product would have to be both zero and
one. For three pairs in separate groups, each isolated triple needs
corrections on both inputs and there are too few rows to supply them.

There were no registered misses. One active pair and three connected
pairs are separate questions. There is no Lean verification here.
