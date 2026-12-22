# Outline: How many neurons must addition use?

*N01 · stage converging · built 2026-12-21T12:37 from the ledger. Rebuild with `lab.py paper outline N01`.*

**Thesis.** The complex multiplication tensor and the unwanted square terms together pin down the minimum width for exact addition modulo five.

**Why it matters.** A width limit can make mixing mandatory, so a search for one interpretable frequency in each hidden unit can miss a correct and optimal circuit.

## Sections

1. Introduction: why it matters, the objective, related work (from the scout).
2. **C1** (section, supported): Eight real quadratic neurons suffice for exact addition modulo five. Evidence: E002. Figure: no figure planned.
3. **C2** (section, weak): Seven real quadratic neurons cannot compute exact addition modulo five. Evidence: E003, E005. Figure: no figure planned.
4. **C3** (supporting result, weak): Every exact width-eight fit at five uses a neuron outside the single-frequency form. Evidence: E004, E006, E007. Figure: no figure planned.
5. **C4** (supporting result, weak): In every exact width-eight adder at five, one active neuron mixes both frequency pairs on both input sides simultaneously. Evidence: E009, E013. Figure: no figure planned.
6. **C5** (supporting result, weak): The minimum number of neurons mixing both input tables in an exact width-eight fit at five is three. Evidence: E011, E012, E013. Figure: no figure planned.
7. **C6** (supporting result, weak): For q=(5^r−1)/4, exact addition in the vector group of dimension r over five elements requires exactly 1+7q neurons. Evidence: E024. Figure: no figure planned.
8. **C7** (supporting result, weak): At the minimum width for those vector groups, the minimum number of active neurons mixing both input tables is exactly 3q. Evidence: E024, E026. Figure: no figure planned.
9. **C8** (supporting result, weak): For every dimension r over five elements, Lean verifies a one-hot vector adder of width 1+7q with exactly 3q simultaneous mixers, where q=(5^r−1)/4. Evidence: E025. Figure: no figure planned.
10. What didn't hold: cut and refuted claims, registered misses by id, thesis history.
11. Limits: the claims' scopes and each experiment's "What doesn't it show?".
12. Methods appendix: templates, pre-registrations, ladders, instruments.

## Open gaps

- C2 is weak: Lean verified the lower bound in E005. The default rule requires three random seeds. Deductive proofs use none.
- C3 is weak: E007 verifies the stronger two-sided result in Lean. The default evidence rule still requires three seeds.
- C4 is weak: E013 verifies the common witness in Lean. The empirical seed rule expects three random seeds. The proof uses none.
- C5 is weak: E013 verifies the sharp count in Lean, including the zero case and matching example. The empirical rule expects three seeds.
- C6 is weak: V053 audited the paper lower bound. The matching construction has Lean verification. Full vector optimality awaits formalization.
- C7 is weak: V053 and V058 audited the paper lower bound and the equality case. Lean verifies attainment. The empirical seed requirement remains unchanged.
- C8 is weak: V056 independently rebuilt the Lean proof for all dimensions. The default seed rule still applies to the ledger.

## Related work (from the scout)

- L001: MAIS-O62. Minimal network width for exact modular addition (2026). The original target is the least width for each odd modulus. We focus on five.
- L002: A Width Bound for Quadratic Network Modular Addition (2026). Opus and Iris Shi give the lower bound seven at five and numerical width-eight candidates. We seek an exact proof.
- L003: CSLib Frontier. ModularAddition.Fourier (2026). The exact construction uses four units per frequency plus one. Our target saves a unit by mixing.
- L004: MAIS-O6. Does geometric simplicity force a legible mechanism? (2026). This concerns local learning coefficient minimizers. Width alone cannot answer it.
- L005: Owen and Claude Opus 5.5 on exact width eight and frequency patterns (2026). October 12. Reports a width-eight certificate, two pure pairs, one bias and an aligned triple in examples. E013 and E026 ask what every minimizer must do.
- L006: Owen and Claude Opus 5.5 on exact widths at five and seven (2026). October 16, corrected archive October 20. Reports Lean minima eight and twelve, plus a general lower bound. Predates the lab. The seven-unit exclusion in E008 concerns a restricted dictionary of helpers, not arbitrary networks.
- L007: Seinari on composite modular addition and a stronger lower bound (2026). December 21. Reports a Lean lower bound of (3p+3)/2 for odd p at least seven and savings from coprime divisors sharing a constant. Overlaps E015, E016 and the E023 interval at nine.
- L008: Composing Global Solutions to Reasoning Tasks via Algebraic Objects in Neural Nets (2025). Tian constructs quadratic networks on finite abelian groups with zero-mean projection. E024 and E026 address full one-hot minima, including the unit supplying the constant.
- L009: Owen's corrected Lean archive and certificates for addition modulo five and seven (2026). Correction to L006. E008 excludes width twelve at modulus seven for specific helpers. The archive gives an unrestricted twelve-unit example. Inspected Hmin_five_eq_eight and Hmin_seven_eq_twelve statements only. Archive SHA256 0d5f086b9c36fa4690153aea3f19549f26f0b669f4438addef2486426ba95c20.
