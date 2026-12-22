# Coloring the marked errors

## Why this runs

The [E023 minor](../E023-minor/PROOF.md) gives one independent row per four markers, with an improvement at equality. A stronger fraction could determine the optimum for arbitrary vectors over seven elements using [Owen’s reported circuit](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666). The lab search for marker arguments found E023. The December 21 search for directed Brooks located [Aboulker and Aubian](https://arxiv.org/abs/2109.01600). We have no priority assessment.

## From hunch to test

This is a retrospective verification. The idea to lift the order-seven result came from the scout. Before registration we sketched the three-color argument and its proposed bound. A bidirected clique on four valid labels or a failure of the local two-pair argument on noncyclic groups would threaten the prediction.

## Design

Use finite abelian groups of odd size $2m+1$ with arbitrary real tables, linear readout of squared sums and no free bias. Count dual subgroups of orders three, five and seven by $f,g,h$. Set $U=1+4m-f-g$ and $d=m-f-2g$. Test the marked matrix on every induced vertex set, both degree directions in a critical subgraph, the bidirected clique exception and the passage from an acyclic class to rank. Audit E021–E023 for cyclic dependencies. Test the proposed interval $[U-⌊d/3⌋,U-h]$ using one paid square across all disjoint character families. Require E027 for the upper bound when $h>0$.

The controls are the all-ones matrix of size four, cyclic orders 3, 5, 7, 9, 15, 23, 25, 49 and 343, and vector spaces over five and seven with those sizes. Check dimension one and the general count independently. Distinguish the earlier E023 estimate from the proposed one.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the rank fraction, cyclic and vector predictions before the full audit. | pass |
| 1 | Can degree, signed-label and lifting arguments prove these bounds? | varies | Require a complete paper proof and independent audit, including the controls and a check of E027 before relying on the external witness. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-21T12:35:07Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Does a three-color argument improve the bound for all odd orders and make it sharp for vectors over seven elements?

**Kill criterion:** A valid counterexample refutes the corresponding bound. A missing reduction, degree argument, real construction or support hypothesis leaves that conclusion inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | exploratory | For the E023 selected scalar minor on any odd abelian group, rank is at least one third of its size. | 0.91 | 2026-12-21T12:35:07Z |
| H2 | N03.C8 | For odd cyclic p, H is at least U−floor(d/3), implying the lower estimate in C8. | 0.88 | 2026-12-21T12:35:07Z |
| H3 | exploratory | For every finite abelian group of odd order, U−floor(d/3) ≤ H ≤ U−h with f,g,h counting dual subgroups of orders three, five and seven. | 0.82 | 2026-12-21T12:35:07Z |
| H4 | exploratory | For every positive dimension r, vector addition over seven elements needs exactly 1+11(7^r−1)/6 real quadratic neurons. | 0.84 | 2026-12-21T12:35:07Z |
<!-- /lab:prereg -->

## What would make this run worthless

Treating average degree as maximum degree, assuming a cyclic generator for the general group, or using an unpaid constant invalidates the affected derivation.

## What each outcome would mean

A proof improves the general estimate and may settle an infinite family. A counterexample identifies the failed prediction. Keep partial results separate if transfer or attainment is unresolved.

## Results

All four predictions passed [independent review V061](../../reviews/V061.jsonl). The [paper proof](PROOF.md) extracts a triangular submatrix on at least a third of the marked rows. It gives $U-\lfloor d/3\rfloor\le H\le U-h$. The bounds meet for vectors over seven elements, giving $1+11(7^r-1)/6$ neurons. In dimension two this is 89. Cyclic order 49 is still between 89 and 96.

The upper bound uses [Owen’s certificate](../E027-certificate/PROOF.md). The group extension and rank argument have no Lean verification. The case of cyclic order 23 raises the lower estimate from 41 to 42. [Try other odd orders](../../../../widths.html).
