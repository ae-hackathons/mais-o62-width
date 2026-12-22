# Rules for proving a lemma in this project

This Lake project formalizes Theorem A of the MAIS-O62 paper (`../PAPER.md`): exact modular addition by
quadratic networks needs `H ≥ 1 + 4m − ⌊(m+f)/2⌋` neurons. The mathematical plan is `BLUEPRINT-A.md`.
The original paper proof is `../lab/homes/phase/experiments/E021-growth/PROOF.md`.

## Setup

- Lean 4.37.1 through elan: run `export PATH=$HOME/.elan/bin:$PATH` first.
- Mathlib is pinned at `58f6e1a` (v4.37.1) and prebuilt. Its source is in `.lake/packages/mathlib/Mathlib`.
  Search it with `grep -rn` to find lemma names; names changed a lot in 2025–2026, so check before using one
  from memory.
- `Upper.lean` imports `MAIS.O62.O62Upper` from the pinned `mais-lean` dependency.
  For the exact-fit predicate and Fourier lemmas, import `Philos.MAIS.O62LowerBound` from `Owen/`.
  See `Owen/README.md` for the namespace and dependency details.

## Checking your file

From this directory: `lake env lean O62Width/<YourFile>.lean`. This checks one file using the built dependencies
and writes nothing, so several people can run it at once. **Never run `lake build`** or anything that writes to
`.lake`. Other files may still contain `sorry`. That is expected and is not your concern.

## Rules

1. Edit only the file you were given. Do not create or edit other files in this project. Scratch files belong in
   a scratch directory outside the project.
2. **Never change the statement of the given theorem**: not its name, binders, hypotheses or conclusion. You may
   add definitions and helper lemmas above it in the same file, and change the docstring.
3. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, or `set_option` that disables checks.
   `set_option maxHeartbeats N in` on a single declaration is fine when needed.
4. When you finish, temporarily append `#print axioms <theorem>` and confirm the output is exactly
   `[propext, Classical.choice, Quot.sound]` (a subset is fine). Then remove that line.
5. If you come to believe the statement is false or not provable as stated, stop. Report a concrete
   counterexample or the exact missing hypothesis. Do not weaken the statement or work around it.
6. Prefer readable proofs: short helper lemmas with docstrings that say what they prove in words.

## Report

When you finish, report: done or not done, the final line count, the names of the helper lemmas, the output of the
`#print axioms` check, and anything a reviewer should look at.
