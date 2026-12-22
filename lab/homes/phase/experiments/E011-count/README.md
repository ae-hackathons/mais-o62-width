# E011: How many neurons must mix both inputs at optimum?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

K08 and [E009](../E009-common/PROOF.md) give a common witness. The
[known circuit](../E002-eight/PROOF.md) has three. The open issue here
is the sharp lower bound. The original width question is described in
the [survey](../../../../SCOUT.md). There is no priority claim.

## From hunch to test

An exploratory subsession proposed a rank proof before registration.
This experiment audits that proof, with a prior informed by the sketch.
It must handle zero, one and two shared rows independently of E009's
conclusion. A solution with either one or two such rows would separate
the common-index theorem from the stronger prediction.

## Design

Assume an exact real width-eight network at five. Split neurons by
whether they carry each desired frequency product. The common rows
are precisely those carrying both. Track the dimension of the span
of unwanted and desired coefficients on each part. Include every
possible rank of the kernel restrictions and use no genericity
assumption. Verify sharpness with E002 and compare to E007 at nine.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | State the exact count and identify the independent target columns and kernel dimensions. | pass |
| 1 | Can seven independent columns fit on the four row classes with fewer than three common rows? | varies | Exclude each smaller count without genericity assumptions and verify both examples. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:16:59Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can fewer than three neurons simultaneously mix both tables in an exact width-eight adder modulo five?

**Kill criterion:** An exact fit with zero, one or two common mixed rows refutes the proposed minimum. Any omitted rank or support case leaves the audit incomplete.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C5 | The minimum number of active neurons with both tables mixed in an exact real width-eight fit at five is three. | 0.84 | 2026-12-18T22:16:59Z |
<!-- /lab:prereg -->

## What would make this run worthless

An assumption that a frequency is present whenever its opposite-side
coefficient is present, or treating the two overlapping bad products
as disjoint, would invalidate the audit.

## What each outcome would mean

A proof closes the gap. A counterexample lowers the upper bound on the
minimum. An unresolved rank case retains only the E009 guarantee.

## Results

The [paper proof](PROOF.md) gives a sharp minimum of three. Separating
the matching products into four support classes excludes one or two
common rows. The zero case uses the cubic separately. The eight-unit
solution attains three, while the nine-unit pure example has none.

[V024](../../reviews/V024.jsonl) independently checked all three cases
and verified both examples with exact arithmetic. This count has no
end-to-end Lean verification. It gives a lower bound met by one
construction, leaving the full set of possible counts open.
