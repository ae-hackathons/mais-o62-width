# Can eleven neurons add modulo seven?

## Why this ran

The December 18 recheck of [MAIS-O62](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and [the progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) located a numerical search at seven. Failure to find weights cannot exclude them. The [local lower bound](../E003-seven/PROOF.md) permits eleven. The [dictionary argument](../E015-signed/PROOF.md) uses specified helpers. Searching the lab for seven and purity found no unrestricted exclusion at eleven. We make no claim of priority.

## From hunch to test

After projecting away one output, a smallest deficient pair of subspaces should force either uncancelled harmonics or purity on one side. The support argument, including a collaborator’s preliminary case notes for twelve and a proposed shorter argument for eleven, preceded this registration. This run audits those ideas on paper. It is a retrospective proof check with no random trials.

## Design

Allow arbitrary real input and output tables, absorb offsets into the two inputs, and require the entire one-hot target on every input pair with no separate output bias. After deleting one column by the [projection in E003](../E003-seven/PROOF.md), retain both marginal identities. Choose a minimal pair of subspaces on which fewer rows survive than their total dimension. Check that restricting one argument at a time preserves both ranks on each active readout support.

Count the row cost of every connected component of overlapping supports. Treat the inactive remainder on the full input space even if it has interaction dependencies. Check whether a rank-minimal basis there forces all nonzero dependent products to stay in one matched frequency plane per row. If invoking [E006](../E006-cycles/PROOF.md) after projection, justify its use for a smaller output space. Include zero-product rows, unused neurons and degenerate choices of offsets.

The primary threshold concerns eleven units at seven. The extension asks for the same improvement at every odd modulus from seven onward coprime to three. Check that the argument permits the [eight-unit fit at five](../E002-eight/PROOF.md) and the thirteen-unit construction at seven.

For the extension check composite moduli, including the distinct cycles at twenty-five. Track exactly why the endpoint at five escapes the argument. Give the seven-only claim its own verdict if a step depends on a single cycle.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Freeze the two exclusion criteria and the tests at five and seven before the paper audit. | pass |
| 1 | Do projection, rank transfer, all possible remainders and both controls survive a full proof check? | varies | GO on the main claim requires a complete proof at seven, correct controls and independent review. Judge the extension separately. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:48:29Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can any eleven real squares implement the entire one-hot output at seven?

**Kill criterion:** An exact fit at eleven refutes the exclusion. Missing cases, unjustified rank transfer or failed controls require an inconclusive verdict.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C1 | There are zero exact width-eleven real quadratic adders modulo seven with unrestricted tables and no free output bias. | 0.91 | 2026-12-18T22:48:29Z |
| H2 | exploratory | For every odd p=2m+1 at least seven coprime to three, exact quadratic addition requires at least 3m+3 real neurons. | 0.79 | 2026-12-18T22:48:29Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming that an eliminated neuron was a constant, that every remaining interaction was independent, or that each table already had a single frequency would invalidate the check. A gap gives an inconclusive result. A verified fit at the excluded width refutes the corresponding prediction.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | The lower bound at seven reaches twelve. | Test the last possible saving separately. |
| Fails | A smaller unrestricted fit exists. | Verify the weights independently. |
| Mixed or inconclusive | State the surviving quantifiers and identify the missing case. | Narrow the claim or seek a counterexample. |

## Results

Both exclusions passed [independent paper review](../../reviews/V036.jsonl).
The [proof](PROOF.md) leaves **twelve or thirteen** at seven. If all
three pairs belong to one connected group of readout supports, it takes
at least eleven projected rows and an eleven-unit circuit has only ten.
In every other case at this width, either a triple cannot cancel its own
doubled frequency or the projected network would have a pure side.

For odd $p=2m+1\ge7$ coprime to three the proof gives $3m+3$ as a lower
bound. This improves E003 by one. At twenty-five the resulting interval
is thirty-nine through forty-eight. At five the argument allows one
connected group and gives no improvement over E003. There were no
registered misses or random trials. No Lean verification is claimed.
