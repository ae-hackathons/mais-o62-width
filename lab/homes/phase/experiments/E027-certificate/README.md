# A reported twelve-unit adder at seven

## Why this runs

The lab's [lower bound](../E016-deficit/PROOF.md) is twelve. The [fixed helper obstruction](../E008-cycle-three/PROOF.md) only covers its own family. A single arbitrary real adder of width twelve would settle the remaining endpoint and disprove N03.C2.

## From hunch to test

On December 21 the scout located [Mitchell Owen's October report with Claude Opus 5.5](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666) and [corrected archive](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6281260096). The claims, including the reported Lean result, and the archive listing were known before registration. This is an audit of their construction. They represent a group of five neurons by evaluation at five roots of a polynomial. Interpolation should recover their combined contribution exactly.

## Design

Identify the archive by digest and inspect the certificate and proof checker. Require a common real choice of the defining parameters, five distinct real roots and justification of all denominators. Check how the weighted sum over roots becomes a remainder coefficient. Count all twelve squares including any constant. Verify every output for every input pair using exact arithmetic, including all zeros. Deliberately change one target or the readout of a constant square and require an exact mismatch. Audit the scope of the external Lean statement and report which checks were replayed locally. Obtain independent review.

## Baby steps

<!-- lab:ladder (written by lab.py; edit with lab.py, not by hand) -->
| Step | Question | Cost | Go if | Outcome |
|---|---|---|---|---|
| 0 | Derive the prediction | hours | Record the expected width and exact count before the local audit. | pass |
| 1 | Does the exact certificate realize the claimed real adder? | varies | Require all 343 identities, real parameters and roots, justified divisions, a rejecting negative control and independent review. | pass |
<!-- /lab:ladder -->

## Pre-registration

<!-- lab:prereg (written by lab.py; edit with lab.py, not by hand) -->
Frozen 2026-12-21T12:31:12Z by `lab.py register`, before any data. The registered wording below never changes; amendments add new hypotheses with their own time.

**Question:** Does the reported certificate give a real width-twelve exact adder on seven residues?

**Kill criterion:** One verified unequal coordinate or an impossible real embedding defeats this witness. Missing validation or a failed control leaves it inconclusive.

| Hyp. | Claim | Registered statement | Prior | Registered at |
|---|---|---|---|---|
| H1 | N03.C2 | Owen’s certificate realizes a width-twelve real adder modulo seven satisfying all 343 one-hot identities exactly. | 0.97 | 2026-12-21T12:31:12Z |
<!-- /lab:prereg -->

## What would make this run worthless

An unchecked real embedding, a hidden bias, a test of the winning class alone or a non-rejecting control would prevent a positive verdict.

## What each outcome would mean

A pass supplies an upper bound. A verified mismatch challenges this particular witness. An incomplete check leaves the audit inconclusive. Neither of the latter outcomes establishes a universal impossibility.

## Results

The [exact audit and replay instructions](PROOF.md) explain why all twelve units are real. The [local verifier](verify.py) checked all 343 one-hot equations in a ring with rational coefficients. Changing the target at $(0,0,0)$ from one to zero gave a residual of exactly $+1$. The verifier reads the certificate as data and executes no external code.

This is a replication of Mitchell Owen's construction with Claude Opus 5.5. The witness refutes the impossibility in N03.C2. The [paper lower bound](../E016-deficit/PROOF.md) supplies the other half of the exact minimum. The external Lean statements were inspected. We did not rebuild that project.
