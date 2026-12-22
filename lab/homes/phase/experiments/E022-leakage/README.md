# How many doubled-frequency errors can be repaired together?

## Why this ran

The [question](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/MAIS-O62.md) and [progress report](https://raw.githubusercontent.com/Math-for-AI-Safety/MAIS/main/open-problems/O62/MAIS-O62-progress-1.md) were rechecked on December 18. The local [E021 argument](../E021-growth/PROOF.md) counts errors from isolated triples. It considers two-pair errors only in one equality case. This is a follow-up to that paper argument. Priority is unassessed.

## From hunch to test

A saving component on two pairs has seven rows. If neither pair is fixed and the two together are not a complete doubling cycle, the E021 argument suggests that at least one of the two doubled labels carries a nonzero marginal error. In the union of all such errors, one can mark only one of the two doubles per component. A candidate row might thus touch at most five chosen labels even though it can use up to six frequency pairs. This argument and tentative formula predate registration. The audit is retrospective and on paper.

## Design

Use any projected independent interaction expansion as in E021. Count paired real input marginal columns for both input sides with one common frequency label. Only one side of one output needs to be nonzero to earn a marker. The output coefficients are those of the recombined expansion. All claims about the actual network must pass through the rank inequality in E021.

Verify the local two-pair proof uses only vanishing of the two doubled marginals. Handle offsets, missing columns, composite-order coincidences and the case where the doubled pair remains in the group. For saving singleton components account separately for directed paths, fixed points and complete cycles. When discarding columns covered by singleton contributions, bound the number of markers lost. Prove that any rank bound from the remaining columns adds to the singleton bound even if the two blocks share some original columns.

Check the formula at three, five, seven, nine, eleven, thirteen, fifteen, seventeen, twenty-five and thirty-one. Compare the rounded values with E021 and the [E015 constructions](../E015-signed/PROOF.md). Check that it implies the C8 bound at every order. Preserve the distinction between a proved lower bound and an exact minimum.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the local test, covering threshold, width formula and boundary moduli before auditing. | pass |
| 1 | Does the local argument require only the doubled marginal equations, and do marker counting and cycle costs imply the formula? | varies | Check both predictions separately by explicit proof, matched controls and independent review. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T23:14:02Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can one sparse marginal error direction repair every saving two-pair group, or must the correction rank grow with the number of groups?

**Kill criterion:** A component contradicting the local lemma kills that mechanism. A verified fit below the new inequality refutes it. An unresolved support or rounding step gives an inconclusive check.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | exploratory | Every saving two-pair component without fixed pairs or a complete swap has a nonzero marginal at one of its doubled pairs. Each output row there touches at most five marked pairs. | 0.91 | 2026-12-18T23:14:02Z |
| H2 | N03.C8 | At every odd p=2m+1 from three, unrestricted width is at least 1+4m−floor((2m+3f+g)/5) where f and g indicate divisibility by three and five. | 0.88 | 2026-12-18T23:14:02Z |
<!-- /lab:prereg -->

## What would make this run worthless

Counting both sides independently, assuming different groups have disjoint marginal supports, or charging a correction twice would invalidate the argument.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | The lower bound improves for a growing sequence of moduli. | Study equality in the support count. |
| Fails | A component or circuit disproves the prediction. | Inspect its exact tables and weights. |
| Mixed or inconclusive | Some proof steps lack support. | Retain E021 as the established bound. |

## Results

Both predictions passed [independent paper review](../../reviews/V049.jsonl).
The [proof](PROOF.md) marks one error for each eligible two-pair
component. At most five markers appear on one row of the recombined
readout. Removing the columns touched by isolated triples can lose at
most one marker per path of triples. These two counts give the lower
bound $1+4m-\lfloor(2m+3f+g)/5\rfloor$. Here $f$ indicates
divisibility by three and $g$ by five.

At fifteen the minimum is between twenty-six and twenty-seven. At
twenty-five the lower bound increases to forty-four. All ten comparison
cases passed. The proof does not use a prescribed helper dictionary
or claim that any of the new lower endpoints are attained. It has no
Lean verification.
