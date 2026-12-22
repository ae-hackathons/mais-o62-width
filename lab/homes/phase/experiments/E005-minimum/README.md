# E005: Can Lean exclude arbitrary seven-unit fits modulo five?

The prose record. The page people read is [PAGE.md](PAGE.md); the machine record is [card.json](card.json). Everything above **Results** is written before the run.

## Why this ran

[E003](../E003-seven/PROOF.md) gave a paper proof and a Lean theorem about
three directions. The latter assumes the determinant and cancellation
conditions. A derivation of those hypotheses from arbitrary lookup tables
would settle the remaining core verification question in N01. This is
a prospective check of a known argument. The prior literature search is
[E001](../E001-lit-width/README.md). Priority is outside this test.

## From hunch to test

At five there are just two complex coordinates. Three real linear forms
always have a common nonzero kernel vector in four dimensions. If that
vector has two nonzero coordinates, multiplication by it is invertible.
Three remaining products cannot realize such a map. Use this observation
to test whether the projected decomposition has to split into triples.

## Design

Negate the existence statement in [Eight.lean](../E002-eight/Eight.lean)
with width changed to seven. Derive all intermediate hypotheses inside
Lean, allowing arbitrary constants, zero terms and mixed tables. Check
the final type against the quantifiers of the original architecture.
Allow only propext, Classical.choice and Quot.sound. Replay the positive
witness and the coordinate-zero error after dropping its constant.
The criteria are exact. Statistical sampling does not apply.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | An exact impossibility statement matching E002 at width seven. | pass |
| 1 | Does Lean check the entire lower bound and both controls? | varies | Zero fits proved from the given architecture with standard axioms only and successful controls. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-18T21:32:32Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Can Lean rule out every real width-seven network computing exact addition modulo five?

**Kill criterion:** An exact seven-unit fit refutes the claim. Any unproved reduction, additional assumption or unexpected axiom leaves the verification incomplete.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N01.C2 | There are zero exact width-seven fits under the E002 architecture, certified end to end by Lean with only standard axioms. | 0.83 | 2026-12-18T21:32:32Z |
<!-- /lab:prereg -->

## What would make this run worthless

A proof assuming a frequency restriction or an unverified reduction would
leave the core question unresolved. The same applies to a replay that
accepts a proof hole or omits a control.

## What each outcome would mean

| Outcome | Reading | Next step |
|---|---|---|
| Holds | Formal lower bound at five | Combine with the witness |
| Fails | Exact counterexample | Locate the failed paper step |
| Inconclusive | A proof obligation remains | Record the missing lemma |

## Results

**H1 holds.** [Lower.no_seven](Minimum.lean) rules out unrestricted real
width-seven fits. The lower and upper bounds combine in `Lower.minimum`.
For a natural number $n$, the real quadratic network in
[MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/f5f8b929714a117397be5d38b2777107733b8e3f/open-problems/MAIS-O62.md)
computes one-hot addition modulo five exactly if and only if $n\ge 8$
hidden units are available. A unit with a zero output column pads a fit
by one. The theorem therefore includes width zero and every width above
the minimum.

### How the verification works

1. [Fourier.lean](Fourier.lean) uses the exact tables from E002. Write
   $X(a)=(\omega^a,\omega^{2a})$ for a primitive fifth root of unity.
   The augmented grid vectors $(1,X(a))$ form a real basis by the
   one-hot reconstruction identity. Thus every real table is affine
   in $X(a)$ and the grid differences span both complex planes.
2. [Reduction.lean](Reduction.lean) uses the constant sum of the output
   coordinates to eliminate a whole neuron. Take the difference of the
   four evaluations at $(a,b),(0,b),(a,0),(0,0)$ with signs $+,-,-,+$.
   This leaves a sum of six products. Linearity in each argument turns
   this into an identity for multiplication on $\mathbb C\times\mathbb C$.
3. [Rigidity.lean](Rigidity.lean) treats the two planes directly. A
   nonzero vector in the common kernel of three distinct left forms
   must have a zero coordinate. Otherwise multiplying by it has real
   rank four while at most three outputs survive. A mixed left form
   would have a kernel line in each plane. Choose another form nonzero
   on the first line and a distinct third form nonzero on the second.
   At least two forms survive at any nonzero point in either plane, so
   these choices exist. The common kernel would miss both planes, a
   contradiction. Each plane then needs three forms, since annihilating
   one must leave two independent outputs. This also proves the
   determinant conditions used in the last step.
4. [Harmonics.lean](Harmonics.lean) fixes the right input to zero. Its
   table entries become arbitrary offsets. In the first output plane,
   the target has no second harmonic. The sine and cosine components
   of that harmonic must both vanish under both real readout rows.
   [Phase.noThreeDirections](../E003-seven/Obstruction.lean) derives a
   contradiction from these four equations and the determinants.

### Replay and scope

From the repository root run `lab/proofs/verify.sh`. Add `--prepare`
once to populate or update the pinned mathlib cache. The script rebuilds
the local modules in a fresh directory. It checks the witness, deletion
control, algebraic lemmas and both endpoint theorems with warnings treated
as errors. Only `propext`, `Classical.choice` and `Quot.sound` were reported.

This proof specializes the lower bound to five. The general odd-modulus
argument in E003 and the frequency restriction in E004 remain separate
paper results. The exact width theorem makes no assumption about training.
