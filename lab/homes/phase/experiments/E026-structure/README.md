# What the sharp number of mixers forces

## Why this runs

The [scalar example](../E002-eight/PROOF.md) has a particular pattern. Four neurons use the same single pair on both sides. Three others mix on both sides and repeat certain directions. One square is constant. The [sharp scalar count](../E013-sharp/README.md) and [vector theorem](../E024-vectors/PROOF.md) leave a question about the universality of this pattern.

## From hunch to test

A separate stress test of E024 proposed the three conclusions below and sketched a route through the [E011 restriction argument](../E011-count/PROOF.md). This is a retrospective audit of that reasoning. It uses the paper result in E024 as a premise. Counting the same mixers here gives no independent confirmation of that premise.

## Design

Take any exact minimum-width adder over vectors of positive dimension $r$ with $q=(5^r-1)/4$. Allow arbitrary real input tables, including offsets. Assume at most $3q$ active neurons each have two or more conjugate frequency pairs on both inputs. Use the E024 projection for every original column of nonzero coordinate sum. The surviving neurons on each line are the actual original neurons with changed readout. Only the centered input tables are used in the interaction. Keep the sum of the two means when testing marginal constraints.

On one projected line write $x,y$ for the two complex input coefficients on the left and $u,v$ for the corresponding coefficients on the right. Test the cases of exclusive supports of $xu$ and $yv$, including empty sets and rows with neither product. Prove every restriction of the seven-row coefficient space has full dimension on its coordinate set. Check ranks one and two of the restricted readout kernel separately. For each pair test whether exactly two rows are pure at that pair on both sides, both coefficients nonzero, with zero sum of means.

For the three mixed rows, test whether $x_j\otimes v_j=d_j D_0$ and $y_j\otimes u_j=d_j E_0$ with the same nonzero real list $d$ and two fixed nonzero real tensors, possibly different. Treat complex numbers as real two-vectors. Finally compare different eliminations and test whether the total constant output could use more than one readout column. Check the example in E002 and its E024 lift, including the dimension-one boundary. Change a preactivation from constant to a single-input varying sign to guard against claiming too much.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the projection, sharp count, offset, alignment and constant predictions before the detailed paper audit. | pass |
| 1 | Can the rank argument force these features in every sharp circuit? | varies | Require a complete paper argument and independent review. Check both example families and the sign control. Judge each conclusion separately. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-21T12:28:50Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** At the minimum mixer count, which rows must be pure and must there be one constant square?

**Kill criterion:** An exact sharp example violating a registered property refutes that property. An unproved rank, direction or projection reduction leaves it inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C7 | At minimum width with at most 3q simultaneous mixers, each projected line has exactly three and two rows pure on both sides per pair with zero sum of means. This is attained. | 0.87 | 2026-12-21T12:28:50Z |
| H2 | exploratory | In every such circuit exactly one readout column has nonzero coordinate sum. Its squared activation is constant. | 0.82 | 2026-12-21T12:28:50Z |
| H3 | exploratory | On the three mixed rows of each projected line, both cross tensors factor through the same nonzero real coefficient list, with separate fixed tensors. | 0.85 | 2026-12-21T12:28:50Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming that the eliminated column is a constant neuron, assuming all singly mixed rows vanish, or carrying results about a recombined readout back to actual rows without justification would make the test circular.

## What each outcome would mean

| Outcome | Consequence |
|---|---|
| Holds | A circuit that attains both minima must have specified pure rows and a recognizable pattern among its mixed ones. |
| Fails | Verify the counterexample and identify the free directions or alternative implementation of the constant. |
| Partial or inconclusive | Retain only the conclusions with proofs and list the failing reductions. |

This does not seek a classification when the simultaneous mixer count is higher.

## Results

All three predictions passed [independent review V058](../../reviews/V058.jsonl). The [paper proof](PROOF.md) uses E024's decomposition. Every direction has three simultaneous mixers sharing one list of cross-term multipliers. Each pair has two pure rows with perpendicular directions on each input and zero combined mean per row. Exactly one column has nonzero sum. Its square must be constant, even though its sign before squaring can vary.

The constant and alignment tests were exploratory. [Owen’s earlier examples](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6132277820) also exhibit a mixed triple. The result here concerns every circuit attaining both minima. This necessity argument has no end-to-end Lean verification.
