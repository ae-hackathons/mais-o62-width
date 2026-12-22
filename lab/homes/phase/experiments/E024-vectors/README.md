# Vector addition over the five-element field

## Why this ran

The December 18 [MAIS-O62 recheck](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) concerns cyclic addition. This is a related problem about a different group law. The local search for abelian and character results found the [signed upper bound](../E015-signed/PROOF.md) and the [sharp local theorem](../E013-sharp/README.md). The vector problem asks whether a joint network can save more and how much mixing remains mandatory. Priority is unassessed.

## From hunch to test

Every nonzero character lies on one line over the five-element field. Its four nonzero multiples form two conjugate pairs interchanged by doubling. The [component count](../E021-growth/PROOF.md) suggests it might be possible to characterize equality when all orbits are swaps. The proposed arguments for width and rigidity, including excluding discarded products by their marginal rank, preceded registration. This is a retrospective paper audit. Only the invoked scalar results at five have Lean checks.

## Design

Give a single neuron access to arbitrary lookup tables on whole vectors, including offsets. Require every coordinate of the one-hot output to equal its target for every input pair. A neuron is active when its original readout column is nonzero. A simultaneous mixer has at least two nonconstant conjugate character pairs on the left and also at least two on the right.

Check the independent-product projection on an arbitrary vector space of positive finite dimension over the five-element field. Distinguish the recombined readout from the actual one, including unused basis terms, zero products, dependent products and possible cancellations on each input. For the separation claim require every elimination of an output column of nonzero sum to leave actual groups of seven rows with their centered inputs and projected readouts confined to a single dual line per group.

Verify that the local scalar projection can be inverted by a single added constant and that it preserves the definition of mixing. Exhibit a common-constant construction over all lines. For the restricted threshold require only that every active table on one specified input side uses at most one nonconstant character pair. Verify the transfer of the scalar purity count or give a separate proof.

Check dimensions one through three and contrast the cyclic group of order twenty-five. A control deletes the constant from the exhibited mixed circuit and checks failure on every pair. A smaller circuit in the cyclic group would be a separate question.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record all four predictions, the input convention and the comparison controls. | pass |
| 1 | Does equality force an actual separation of the projected neurons, and do all counts and controls follow? | varies | Confirm each statement only with a full proof, matching controls and independent review. Judge the lower bound separately from the structural conclusions. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:22:48Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Must optimal vector adders modulo five split after projection into seven rows per line, with at least three simultaneous mixers there? Is that count attained?

**Kill criterion:** A counterexample at smaller width or a minimum solution violating a proposed restriction refutes that prediction. Any unproved reduction leaves the corresponding claim inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C6 | For every r≥1 the exact two-input one-hot adder on (Z/5)^r has minimum real quadratic width 1+7q with q=(5^r−1)/4. | 0.94 | 2026-12-18T23:22:48Z |
| H2 | N01.C7 | At that minimum the least number of active neurons whose two input tables both mix is 3q. | 0.86 | 2026-12-18T23:22:48Z |
| H3 | exploratory | After every nonzero-sum column elimination, the remaining neurons of an optimum split into q groups of seven with centered inputs and projected outputs supported within the same character line per group. | 0.84 | 2026-12-18T23:22:48Z |
| H4 | exploratory | Requiring pure active tables on either one fixed input side raises the minimum to 1+8q. | 0.89 | 2026-12-18T23:22:48Z |
<!-- /lab:prereg -->

## What would make this run worthless

Assuming that character lines are independent circuits from the outset, applying a cyclic-only proof to the vector group without justification, or counting a mixed projected readout as a mixed input would invalidate the audit.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | Minimum networks realize the scalar computation many times. | Present the exact comparison of group laws and verify the transfer formally where feasible. |
| Fails | Some circuits share work across lines or avoid the mixing cost. | Verify the counterexample and locate the failed implication. |
| Mixed or inconclusive | Some statements remain open. | Report only the verified quantifiers. |

## Results

All four predictions hold in the [paper proof](PROOF.md). The [result review](../../reviews/V053.jsonl) checked the argument, source hashes and controls. For $q=(5^r-1)/4$ the minimum is $1+7q$. Equality forces the seven surviving rows per line after any nonzero-sum column elimination. At least $3q$ original active neurons each mix both input tables. One example meets that count, and requiring purity on a specified input side gives minimum $1+8q$.

At size 25 this gives 43 units, 18 simultaneous mixers at minimum in the example, and 49 units with a pure side. The cyclic problem needs at least 45 units. The bias control gives a shift of −1/25 at output zero for all input pairs in the vector example. The general proof is on paper, with Lean checks for the scalar results it uses. Priority and implications for training remain unassessed.
