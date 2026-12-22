# E003: Can equality in the tensor rank bound survive the square terms?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md)
asks for the least width of a real quadratic network computing exact one-hot
addition. The [August progress report](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/O62/MAIS-O62-progress-1.md)
gives a lower bound of seven for modulus five. Failed numerical searches leave
open the possibility of an exceptional exact fit. E001 covers the novelty
search. The lab search for modular addition and tensor rank found no prior
negative result here.

## From hunch to test

Complex characters split addition into independent real planes. If minimizing
the number of real multiplications forces neurons into these planes, squaring
may produce an additional frequency that cannot be cancelled.

## Design

Take the full real architecture in MAIS-O62 at modulus five. Double-center
each hidden matrix over both input indices. Use the constant sum of target
outputs to eliminate one centered term. Determine what equality in the
remaining tensor-rank bound would force. Return to the uncentered network
and compare its single-input averages to the known target Fourier coefficients.
Allow arbitrary offsets, repeated directions, mixed frequencies and neurons
with a constant table. Check the obstruction against modulus three, where
a width-four fit exists. All comparisons are exact, with no statistical sample.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | A testable harmonic obstruction for every candidate | pass |
| 1 | Does the obstruction contradict every case while allowing modulus three? | varies | Zero feasible cases by exhaustive algebra and no spurious rejection of three | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:07:17Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Must exact quadratic addition modulo five use at least eight units?

**Kill criterion:** A verified seven-unit exact fit refutes the bound. Any unhandled mixed-frequency or one-sided unit leaves it open.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C2 | Exactly zero real width-seven fits exist at modulus five, including mixed frequencies and degenerate units. | 0.87 | 2026-12-18T21:07:17Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming a preferred Fourier decomposition without deriving it would invalidate
the test. A contradiction also excluding the known width-four fit at modulus
three would flag a mistake.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | All seven-unit fits are impossible | Combine with E002 |
| Fails | An exact fit survives | Audit its mechanism |
| Mixed / inconclusive | A case remains open | Isolate the gap |

## Results

The [proof](PROOF.md) excludes every width-seven fit for modulus five.
The extension to every odd modulus at least five is a deduction beyond
the registered instance. Section 4 checks the exceptional modulus three.

[Obstruction.lean](Obstruction.lean) verifies the last algebraic step of
Section 3. In that file the input numbers are the pairs of real and imaginary
parts of the three complex coefficients. The four vanishing sums are the
two output coordinates applied to the real and half-imaginary parts of the
squares. Run `lean Obstruction.lean` here with Lean 4.24.0 and the standard
library. The theorem reports only `propext`, `Classical.choice` and
`Quot.sound`. The Fourier and tensor-rank reductions are on paper.
