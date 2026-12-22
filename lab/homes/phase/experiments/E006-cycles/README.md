# E006: What width buys single-frequency lookup tables on just one input?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

[E004](../E004-mixing/PROOF.md) excludes pure tables everywhere at width
eight. It leaves open whether mixing can be confined to a single input
side. The [problem map](../../../../SCOUT.md) distinguishes the width
problem from the separate conjecture on learning coefficients.

## From hunch to test

The two exploratory subsessions on cycles and one-sided purity, and
the supervising session, found overlapping proof sketches before this
audit was registered. We are testing those sketches. No claim of a blind
prediction or a prior literature gap for the strengthened question follows.

## Design

Use one common real kernel for all neurons. Inside a left frequency
block, track only the matching coefficient of the arbitrary right
table. At every nontrivial doubling edge, count the cancellation of
the second harmonic. Test for dependence around closed cycles and
handle the possible fixed point separately. Verify the converse by
an explicit readout including a paid constant. At five also remove
the input restriction to check that E002 is still admitted.
Require an independent audit of both inequalities.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | A formula covering the fixed point and every nontrivial doubling cycle. | pass |
| 1 | Does the rank count survive cancellation and agree with an exact construction? | varies | Proof covers all cases, critical review passes and controls give widths 4, 9, 13, 16 at moduli 3, 5, 7, 9. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:48:10Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** What is the least width if only the left input tables must be single-frequency?

**Kill criterion:** A smaller admissible exact fit or impossibility at the claimed threshold refutes it. A failed construction alone or any proof gap leaves that case open.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C3 | At modulus five, nine neurons are necessary and sufficient if only the left input tables are single-frequency. At width eight each side must therefore have a mixed table. | 0.94 | 2026-12-18T21:48:10Z |
| H2 | exploratory | For every odd p at least three the left-pure minimum equals 2p minus one minus the indicator that three divides p. | 0.82 | 2026-12-18T21:48:10Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming purity on both sides, counting complex ranks as real ranks,
or counting every edge of a closed cycle as automatically independent
would invalidate the argument.

## What each outcome would mean

A matching pair of bounds settles the restricted width. A counterexample
locates a cheaper cancellation mechanism. If only the two-plane argument
passes, report the larger moduli as unresolved.

## Results

The [paper proof](PROOF.md) gives a minimum of nine at five and the
general formula $2p-1-\mathbf 1_{3\mid p}$. The [independent review](../../reviews/V014.jsonl)
accepted the two inequalities and checked the controls. A common image
line is the only way a nontrivial doubling cycle could lower the count.
The cubic obstruction and the independence of different Fourier planes
exclude that possibility.

H1 strengthens the registered interpretation claim. At width eight,
both input sides must contain a mixed table. These witnesses may be
different neurons. H2 is exploratory, concerns a restricted minimum
and has a paper proof. The exact unrestricted minimum at seven remains
unresolved here.
