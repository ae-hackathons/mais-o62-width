# E015: Which odd moduli save neurons with signed doubling corrections?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

K07 shows that a particular projection family at seven needs thirteen
neurons, and K09 determines the number of squares for individual
cyclic corrections. The [restricted minimum](../E006-cycles/PROOF.md)
can differ from the unrestricted minimum by a neuron. This audit asks
where the signed construction reaches a smaller width.

## From hunch to test

The supervisor sketched this application after seeing an exploratory
multi-cycle proof, before registration. Verify the deduction and check
all signs and the cost of the helpers. A general character argument
for finite abelian groups of odd order is an exploratory extension.
No priority claim is intended.

## Design

On an odd cyclic group choose one $k$ in each pair $\{k,-k\}$ and
write $C_k+iS_k$ for the character at $k$. Let $2k=\epsilon_k h$,
where $h$ is the chosen representative and $\epsilon_k\in\{1,-1\}$.
Set $Z_k=C_k(a)-S_k(a)+C_k(b)-S_k(b)$. Pay one constant and the
following two squared helpers at each pair.

| Sign | First preactivation | Second preactivation |
|---|---|---|
| Positive | $S_k(a)+S_k(b)$ | $C_k(a)-C_k(b)$ |
| Negative | $C_k(a)+C_k(b)$ | $S_k(a)-S_k(b)$ |

Allow any additional real squares of affine forms of all $Z_k$,
with arbitrary linear readout. Show that exact one-hot equality
forces simultaneous polynomial extraction. Check both signs, including
the possibility of a self-correction. For the lower bound use a
global argument allowing arbitrary sharing. A verified instance of the
[E014 graph theorem](../E014-graphs/README.md) would suffice. The upper
bound must give a real network even if the graph proof is incomplete.

Controls include the order-three fixed pair, order-five swap, three-cycle
at seven, and composite cases nine, fifteen and twenty-five. Seventeen
has two distinct long cycles. For the general group version use characters
of the product of cyclic groups and check repeated factors. $G[q]$
means elements annihilated by multiplication by $q$.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | State all fixed projections, signs and exact counts, including a two-cycle and multiple long cycles. | pass |
| 1 | Does the network reduction yield both bounds with no per-cycle independence assumption? | varies | Verify both signs and arbitrary readouts on the entire grid, the global polynomial bound and the boundary cases. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T22:39:50Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** With fixed sign-adjusted pure helpers and arbitrary squares of mixtures of the projected pairs, which odd moduli save a unit?

**Kill criterion:** A smaller dictionary fit or a failure of attainment refutes the formula. Without a justified global lower bound and grid reduction, report only independently verified parts.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N02.C6 | For every odd p at least three the specified dictionary has exact minimum 2p−1−[3 divides p]−[5 divides p], furnishing an unrestricted upper bound. | 0.92 | 2026-12-18T22:39:50Z |
| H2 | exploratory | For finite abelian groups of odd order n at least three the analogous minimum equals 2n−1−(\|G[3]\|−1)/2−(\|G[5]\|−1)/4. | 0.87 | 2026-12-18T22:39:50Z |
<!-- /lab:prereg -->

## What would make this run worthless

Charging the constant more than once, failing to charge a helper,
assuming no sharing across cycles, or using a finite grid identity as a
polynomial identity without justification invalidates that part.

## What each outcome would mean

A construction gives an unrestricted upper bound. Necessity here only
concerns this dictionary. A failed extension leaves the cyclic theorem
to be judged on its own.

## Results

For cyclic groups of odd order $p$, the [paper proof](PROOF.md)
gives an exact width of $2p-1-\mathbf1_{3\mid p}-\mathbf1_{5\mid p}$
within this dictionary. The same construction gives an upper bound
for arbitrary real quadratic adders. The formula for an odd finite
abelian group replaces each indicator by the number of corresponding
short cycles in its character group. This extension was exploratory.

The [independent review](../../reviews/V033.jsonl) passed both arguments
and all nine controls. At five the [count argument](../E011-count/PROOF.md)
and [unconditional Lean proof](../E013-sharp/Sharp.lean) establish a
stronger claim about arbitrary optimum-width solutions. At seven the
[unrestricted lower bound](../E003-seven/PROOF.md) is eleven. This audit
leaves eleven and twelve open outside the dictionary.
