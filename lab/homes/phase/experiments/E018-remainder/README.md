# E018: Can eight rows cancel a lone active pair at seven?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

The [E016 argument](../E016-deficit/PROOF.md) introduces a pair of
subspaces on which too few rows survive. The proof at width eleven
leaves room for an extra row at width twelve. This paper audit asks
whether that row permits exactly one active conjugate pair, as defined
by the readout on the surviving indices. That is the scope of N03.C5.

Local searches for seven, purity, mixing and remainders on 18 December
2026 found E003, E006, E008, E015 and E016. E008 and E015 use specific
helpers. E006 allows arbitrary slopes on one side under a purity
restriction on the other. Here both tables may mix frequencies. No
literature priority is claimed.

## From hunch to test

The hunch is that eight remaining rows cannot carry the other two
frequency planes and cancel both single-input errors of a pure triple.
The earlier sketches and a [full exploratory draft](../../../../../.proof-cache/seven-original.md)
precede registration. The audit tests the deduction against the exact
Fourier identities. Its prior reflects confidence after those sketches.
This verification is exploratory. There is no empirical replicate,
seed or family exception, Lean verification, or novelty claim.

## Design

Start with any exact twelve-unit real lookup-table adder for the seven
one-hot targets, without a free output bias. Remove any readout column
of nonzero sum by the E003 projection. Choose any pair of real input
subspaces of least positive dimension sum with fewer surviving rows
than this sum, counting a row if either slope survives. Assume exactly
one conjugate pair has a nonzero output coefficient on these rows.

First check whether the survivors must be a pure triple, and whether
both resulting marginal errors force the interaction rank on the
remainder to be six or seven. Then audit the proposed contradictions
for rank six, separated supports, pure classes and dense coefficients.
Check polynomial degrees, nonzero residues and repeated parameters
explicitly. The exact prediction is zero configurations. A complete
deduction must cover every branch, including both sides of each
marginal. Request independent review of the proof.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | What are the exact rank and support alternatives for the eight remaining rows? | hours | Derive the triple, the required correction on both sides and the rank-six or rank-seven split. | pass |
| 1 | Does every remainder alternative contradict the full Fourier equations? | varies | Complete an auditable paper proof covering all supports and repeated nodes, or supply a valid counterexample. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:57:36Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** After eliminating any nonzero-sum output column from an exact twelve-unit adder at seven, can a smallest deficient pair of subspaces activate exactly one frequency pair?

**Kill criterion:** A valid projected counterexample refutes the exclusion. Any unresolved rank, repeated-node, or support case makes the exclusion inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C5 | Zero projected width-eleven configurations from exact twelve-unit real adders at seven have a minimum-dimension deficient pair with exactly one active frequency pair. | 0.78 | 2026-12-18T22:57:36Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming generic slopes, discarding offsets, or using the two-input
product alone would invalidate the audit. A missed zero pattern or
unjustified cancellation at a repeated node also invalidates it.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | The chosen subspaces must activate at least two pairs. | Study the other support patterns. |
| Fails | An exact counterexample permits a single active pair. | Verify the original one-hot network. |
| Mixed / inconclusive | A deduction or support case is unresolved. | Isolate the missing argument. |

## Results

The [paper proof](PROOF.md) excludes a single active frequency pair in
every projection covered by H1. Such a pair would force a three-row
block with a nonzero error on each input. The other eight rows would
have interaction rank six or seven. Sections 4–9 exclude each rank and
support pattern, including repeated real parameters. Section 10 checks
why the standard thirteen-unit example escapes this argument.

The [independent results review](../../reviews/V042.jsonl) passed the
exploratory proof. The boundary check now states the two projection
dimension inequalities explicitly. The step-zero records preserve the
digest of Sections 1–3 as first written. The latest fact versions use
the complete corrected proof with unchanged values.

For a hypothetical twelve-unit fit, every minimum deficient pair of
subspaces must therefore retain at least two frequency pairs in its
collective readout. This leaves the existence of such a fit open. The
proof has no Lean verification.
