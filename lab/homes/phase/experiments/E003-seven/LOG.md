# E003 log

Append-only. One line per event, written by `lab.py log`.

- 2026-12-18 21:06Z · Note · Created: Can equality in the tensor rank bound survive the square terms? [by director-phase]
- 2026-12-18 21:07Z · Registered · H1 registered with priors 0.87. Kill: A verified seven-unit exact fit refutes the bound. Any unhandled mixed-frequency or one-sided unit leaves it open. [by runner-E003]
- 2026-12-18 21:07Z · Launch · step 0 started: Derive the prediction [by runner-E003]
- 2026-12-18 21:07Z · Note · V003 P1 handled by projecting the entire readout along one column before centering. Its contribution vanishes for both inputs, and the correction to the target is constant. [by runner-E003]
- 2026-12-18 21:07Z · Fact · E003:predicted = 0 · source PREREG.json [by runner-E003]
- 2026-12-18 21:07Z · Step · step 0 pass: All terms must split into triples. The first block would need three distinct real lines whose complex squares share one real line. [by runner-E003]
- 2026-12-18 21:07Z · Launch · step 1 started: Does the obstruction contradict every case while allowing modulus three? [by runner-E003]
- 2026-12-18 21:08Z · Result · PROOF.md sections 1–3 rule out width seven. The same argument extends to every odd p≥5. Section 4 constructs the resonant control at p=3. [by runner-E003]
- 2026-12-18 21:08Z · Fact · E003:observed = 0 · source PROOF.md [by runner-E003]
- 2026-12-18 21:08Z · Note · validity assumptions_stated pass: The proof starts with all real lookup tables and arbitrary output vectors. The projection removes the entire extra unit. Modulus three passes the negative control. [by runner-E003]
- 2026-12-18 21:08Z · Step · step 1 pass: Both signed second harmonics vanish only if three distinct real directions occupy two lines. Modulus three allows the offset to cancel the harmonic. [by runner-E003]
- 2026-12-18 21:09Z · Result · Lean 4.24.0 checked Obstruction.lean, theorem Phase.noThreeDirections for the final algebraic contradiction. The basis argument and Fourier reduction remain on paper. [by runner-E003]
- 2026-12-18 21:09Z · Result · H1 holds (Zero feasible fits) · Deductive proof, final obstruction checked in Lean ▸ N01.C2 [by runner-E003]
- 2026-12-18 21:09Z · Result · Finding: Seven neurons would force three directions in each complex plane. Their squares cannot cancel the second harmonic. This proves the lower bound of eight on paper. [by runner-E003]
- 2026-12-18 21:09Z · Done · GO: At modulus five, seven units are impossible. The same reasoning gives a stronger lower bound for all odd moduli above three. [by runner-E003]
