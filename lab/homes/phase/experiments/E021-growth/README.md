# The cost of connected groups of products

## Why this ran

The [MAIS-O62 statement](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and [progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) were checked on December 18. Local searches for odd moduli found [E003](../E003-seven/PROOF.md), [E006](../E006-cycles/PROOF.md), [E015](../E015-signed/PROOF.md) and [E016](../E016-deficit/PROOF.md). The latter raised a lower bound by a single neuron. Here we ask about an improvement growing with the modulus. No priority claim.

## From hunch to test

Within a connected group of independent interactions one may save at most one row. An isolated triple still needs to get rid of its doubled frequency. The proposed outline, including the component decomposition, the correction rank and the equality test using [E019](../E019-split/PROOF.md), predates registration. This is a retrospective paper audit.

## Design

Let $p=2m+1$ be odd and at least three. Use unrestricted real lookup tables and the exact one-hot target for every input pair with no free output bias. Project out any readout column of nonzero sum. Select a basis of the resulting interaction tensors from the rows. Use their unique coefficients in the interaction expansion, dropping terms with zero readout there. Join output frequency pairs when their readout supports in this expansion intersect.

For each connected component compare its size with the two ranks on a minimal pair of subspaces. Work with full inputs when transferring ranks. Recover the original single-input cancellations by bounding the rank of the error made by compression. Distinguish a dependent product from a basis product unused by the outputs. Check fixed points, paths and cycles of doubling, and retain the offset terms. For the stronger equality test examine every two-pair group, including missing input coefficients and unexpected collisions of signed frequencies at composite moduli.

Compare the predicted thresholds with the exact minima at three and five and the bounds at seven, nine, eleven, thirteen, fifteen and twenty-five. Check against the E015 construction as an upper bound for unrestricted networks. No stochastic data, external approval or Lean verification are part of this test.

The first registration attempt stopped at the lab's three-narrative
limit. Its command batch still logged a step-start marker and the three
design predictions before the registration file existed. No observation
or proof check occurred then. The director merged the proposed extension
into N03. [V046](../../reviews/V046.jsonl) rechecked the assignment and
the log. The primary test is H2 on N03.C8. H1 and H3 are exploratory.
The [first review](../../reviews/V045.jsonl) preceded the failed attempt.
No thresholds or priors changed.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Fix the three inequalities, the boundary cases and the comparison moduli before the paper audit. | pass |
| 1 | Can every inequality be proved including unused products, complete doubling cycles and the two-pair equality case? | varies | Judge each statement separately. Require every needed case, matching controls and independent review for a positive conclusion. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:07:57Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can the gap between the unrestricted lower bound and the four-neuron construction per pair be reduced for every large odd modulus?

**Kill criterion:** A fit below a proposed bound or a smaller connected realization refutes the corresponding prediction. Missing rank, marginal or equality cases are inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | exploratory | Every connected component on h output pairs in the specified independent interaction expansion uses at least 4h−1 rows. | 0.93 | 2026-12-18T23:07:57Z |
| H2 | N03.C8 | For odd p=2m+1 at least three, unrestricted width is at least 1+4m−floor((m+f)/2), with f indicating divisibility by three. | 0.88 | 2026-12-18T23:07:57Z |
| H3 | exploratory | For even m and p=2m+1 at least five coprime to fifteen, unrestricted width is at least 2+4m−m/2. | 0.77 | 2026-12-18T23:07:57Z |
<!-- /lab:prereg -->

## What would make this run worthless

Treating the interaction expansion as if it still supplied the full marginals, or applying an argument for prime order without checking composite moduli, would invalidate the result.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | A general cost restriction follows without individual-neuron assumptions. | Study leakage in larger connected components. |
| Fails | A smaller component or network violates a proposed count. | Check it exactly and revise the savings estimate. |
| Mixed or inconclusive | Some inequalities remain unproved. | Keep the valid statements separate. |

## Results

The [proof](PROOF.md) passed [independent paper review](../../reviews/V047.jsonl).
The reviewer verified the three inequalities and eight comparisons.
H1 bounds the saving in each connected component of an independent
interaction expansion by one row. H2 gives the unrestricted lower bound
$1+4m-\lfloor(m+f)/2\rfloor$, with $f$ indicating divisibility by
three. H3 adds one unit for even $m$ when $p$ is coprime to fifteen.
The estimate gives twelve at seven, nineteen at eleven and twenty-three
at thirteen. No registered predictions failed.

These are bounds on exact one-hot fits. The supports of the recombined
readout can differ from those of the actual network. The proof accounts
for the resulting single-input errors by their joint rank. No Lean
verification is claimed.
