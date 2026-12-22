# E008: Can five shifted squares implement the three cyclic corrections?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

[E002](../E002-eight/PROOF.md) extracted two cyclically corrected squares
with three affine squares. At seven the frequency pairs form a three-cycle.
Does the same saving survive? This asks about a specific mechanism. A
2026-12-18 search for simultaneous Waring rank of systems of quadrics
found the [general framework](https://www.mdpi.com/2227-7390/6/12/314).
Here we allow a shared constant and prescribe the entire output space
modulo constants. There is no claim of priority.

## From hunch to test

An exploratory subsession sketched the rank bounds before registration.
The runner proposed the finite-grid application before registration too.
This experiment prospectively audits those arguments. A five-square
realization of the three-cycle would give a different outcome.

## Design

For real variables $u_i$ indexed cyclically and arbitrary nonzero real
$\lambda_i$, minimize the number of squares of real affine forms whose
span together with the constant contains all $u_i^2+\lambda_i u_{i+1}$.
Compare polynomial coefficients for unrestricted real variables. Check
the two-cycle signs $(-1,+1)$ from E002 as a positive control. For a
second control construct a paired upper bound for the three-cycle.

At seven take $k_i=1,2,4$ in that order and let $C_i+iS_i$ denote the
corresponding character. The six fixed helpers are the squares of
$S_i(a)+S_i(b)$ and $C_i(a)-C_i(b)$. Pay for one constant. Allow five
squares of arbitrary affine forms of
$Z_i=C_i(a)-S_i(a)+C_i(b)-S_i(b)$. The readout is arbitrary and linear.
To apply a polynomial lower bound, prove that every exact fit on the
finite input grid forces the required polynomial identities modulo a
constant. Test the same dictionary with six adjustable squares.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | State exact bounds and the helper restriction, plus a control where a saving occurs. | pass |
| 1 | Do all polynomial cases and the seven-residue reduction survive an independent proof audit? | varies | Proofs without genericity assumptions, both controls and a justified restriction to the fixed dictionary. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:02:22Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** How many affine squares recover cyclically corrected quadratics, and what does this imply for the fixed helpers at seven?

**Kill criterion:** Any counterexample falsifies the relevant bound. An unproved conic case or possible grid relation leaves the corresponding exclusion inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N02.C1 | For all d at least two with nonzero real corrections, affine extraction modulo constants requires 2d−1 to 2d squares inclusive. | 0.97 | 2026-12-18T22:02:22Z |
| H2 | N02.C2 | For d equal to three and any nonzero real corrections the exact minimum is six. | 0.82 | 2026-12-18T22:02:22Z |
| H3 | N02.C3 | At seven no exact width-twelve solution uses the six specified helpers, a constant and five affine squares in the three prescribed projections. | 0.76 | 2026-12-18T22:02:22Z |
<!-- /lab:prereg -->

## What would make this run worthless

Ruling out only generic slopes, silently assuming a polynomial identity
from finitely many evaluations, or treating the helpers as free would
invalidate the respective conclusions.

## What each outcome would mean

A proof constrains this construction. A counterexample reopens the
saving. An unresolved case leaves its bound open. Report each separately.

## Results

[The paper proof](PROOF.md) gives $2d-1\le r_d\le 2d$ and $r_3=6$.
With two variables the E002 signs attain the lower bound. At seven the
prescribed dictionary costs thirteen neurons. The grid argument rules
out a hidden polynomial relation with the helpers by comparing all
cross-input cosine-sine coefficients.

The [independent review](../../reviews/V017.jsonl) passed. This paper
audit leaves unrestricted widths eleven and twelve at seven open. The
earlier exploratory sketches and the later verification are separate.
