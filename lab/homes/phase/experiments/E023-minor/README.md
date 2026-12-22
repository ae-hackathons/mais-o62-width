# A triangular minor for sparse frequency errors

## Why this ran

The December 18 check of [MAIS-O62](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and [its progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) set the target of unrestricted width. The lab search for marginal costs found [E022](../E022-leakage/PROOF.md). It uses at most five marked frequencies per row. The proposed improvement exploits the two input pairs of each group being disjoint from those of the other groups.

## From hunch to test

The triangular selection, counting argument, and candidate equality obstruction for sets of four were explored before registration. This is a retrospective audit on paper. The prior for each claim reflects that work. No novelty or Lean verification is claimed.

## Design

Use the same generality as E022, including arbitrary row bases and all signs. On the marked frequencies remaining after its projection take one nonzero real entry from each originating component at its own label. Use these rows and columns as a square matrix. Check average off-diagonal support, triangular selection, empty matrices and index permutations. Averaging all orders is a finite counting proof and involves no random trials.

Verify the cost of all exceptional singletons and cycles before considering equality. In an equality case check whether constancy under permuting indices forces disjoint complete four-vertex graphs. Test the signed arithmetic of their labels at composite moduli as well as prime ones. Use a four-by-four matrix of ones as a control in which the rank argument alone permits equality.

Compare with E022 and [E015](../E015-signed/PROOF.md) at three, five, seven, nine, eleven, thirteen, fifteen, seventeen, twenty-five, thirty-one and thirty-three. Show the basic formula implies N03.C8 independently of the stricter conditional prediction.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the quarter, width formula and extra-unit condition separately before proof audit. | pass |
| 1 | Does the rank estimate imply the floor bound, and can the proposed exceptional equality be ruled out? | varies | Require complete proof and independent review of each claim. Check the block-of-ones control, small moduli and E022 comparison. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:18:39Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can the disjointness of component input labels improve the rank estimate from one fifth to one quarter, and prevent equality when no short cycles remain?

**Kill criterion:** A smaller rank for an eligible marker matrix or an exact fit below the stated thresholds refutes that prediction. A gap or failed control gives an inconclusive result for the affected case.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | exploratory | The scalar matrix selected after the singleton projection has real rank at least one quarter of the surviving marker count. | 0.94 | 2026-12-18T23:18:39Z |
| H2 | N03.C8 | For every odd p=2m+1 from three, unrestricted width is at least 1+4m−floor((3m+5f+2g)/8), with f,g indicating divisibility by three and five. | 0.9 | 2026-12-18T23:18:39Z |
| H3 | exploratory | When m−f−2g is a positive multiple of eight, the width bound in H2 increases by at least one. | 0.76 | 2026-12-18T23:18:39Z |
<!-- /lab:prereg -->

## What would make this run worthless

Counting row and column choices independently, treating the graph as undirected without proof, or identifying a marker with the wrong group's source would invalidate the test.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | The new rate controls unrestricted width. | Examine near equality and remaining small cases. |
| Fails | A counterexample violates one prediction. | Audit the example and keep only valid inequalities. |
| Mixed or inconclusive | The thresholds have different support. | Report the justified part and its exact limits. |

## Results

All three tests passed [independent paper review](../../reviews/V051.jsonl).
The [proof](PROOF.md) selects a triangular minor of size at least a
quarter of the remaining marker count. The all-ones block attains the
rank estimate. Equality in the width bound would force a collection
of forbidden four-element sets of frequency pairs in the stated
exceptional case.

With $d=m-f-2g$ and $U=1+4m-f-g$ the resulting interval is
$U-\max(0,\lfloor(3d-1)/8\rfloor)$ through $U$. All eleven original
and three extra comparisons passed. At eleven only twenty and
twenty-one remain. These are paper bounds and no random trials or
Lean verification are claimed.
