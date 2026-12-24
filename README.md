# MAIS-O62: a general lower bound for exact modular addition

How many squared neurons does a network need to output the exact one-hot vector of $a+b \bmod p$? This is open problem [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md). The best published lower bound is about $1.5p$, and the best known circuits use about $2p$. This repository raises the lower bound to about $1.75p$, with a proof checked in Lean 4, and to about $1.83p$ if one more lemma holds.

**[Read the paper](PAPER.md)** · **[Interactive explainer](site/index.html)** ([live](https://mais-o62-width-production.up.railway.app)) · discussion on [MAIS #94](https://github.com/Math-for-AI-Safety/MAIS/issues/94)

## What is claimed, and how it is checked

Write $p=2m+1$, and let $f$ be 1 if 3 divides $p$, otherwise 0.

| Result | Status |
|---|---|
| **Theorem A.** $H(p)\ge 1+4m-\lfloor (m+f)/2\rfloor\approx 1.75p$ for every odd $p$ | **Lean 4**: `O62Width.width_lower` in [lean/](lean/), using Owen's `IsExactFitP` as in #94, standard axioms only. No human referee yet. |
| **Theorem B.** $U-\lfloor d/3\rfloor\le H(G)\le U-h\approx 1.83p$ for every odd abelian group; exact for $\mathbb F_7^r$ (89 at $r=2$) | **Upper bound, cyclic $p$: Lean 4** (`O62Width.width_upper`, standard axioms only). **Lower bound, cyclic $p$: complete paper proof, not yet in Lean.** Its key lemma E022 now has a self-contained proof ([lean/BLUEPRINT-B-E022.md](lean/BLUEPRINT-B-E022.md)), found sound by an independent review ([R3](reviews/R3-E022.md)). Non-cyclic groups need E022 restated. |
| **Theorem C.** At $p=5$, single-frequency tables on one side force width 9, and every 8-neuron circuit has at least 3 neurons mixing both frequency pairs on both inputs | **Lean 4**, standard axioms only |
| **Theorem D.** For every odd $p$, single-frequency left tables force $H\ge 2p-1-f$. So when 5 or 7 divides $p$ ($p=5,7,15,21,25,35,\dots$), every minimum circuit has a neuron mixing frequencies on each input | **Lean 4** (`O62Width.Pure.pure_width`, `mixed_of_minimal`, `mixed_indispensable` in [lean/O62Width/Pure/](lean/O62Width/Pure/)), standard axioms only. Added December 23; the paper proof (E006) was in the first release. Rebuilt and checked again in a separate Codex session. |

Exact values $H(3)=4$, $H(5)=8$, $H(7)=12$ and the earlier general bounds are due to Iris Shi and Opus, Mitchell Owen and Claude Opus, and Seinari ([MAIS #2](https://github.com/Math-for-AI-Safety/MAIS/issues/2), [#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94)). Sai Arun Gunuganti proved $H(9)=16$ in Lean ([#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102)); our bounds give 15 there. Theorem A generalizes the method of Owen and Claude Opus's proof that $H(7)=12$, and its component lemma is a special case of Lovitz and Petrov's splitting theorem (arXiv:2103.15633, Theorem 6). Credits are in Section 2 of the paper.

## Where things are

| Path | Contents |
|---|---|
| [PAPER.md](PAPER.md) | Theorems, proof outlines, verification status, credits, provenance |
| [lean/](lean/) | Lean 4 proofs of Theorem A ([Main.lean](lean/O62Width/Main.lean); [BLUEPRINT-A.md](lean/BLUEPRINT-A.md) maps each module to the paper proof) of Theorem B's upper bound ([Upper.lean](lean/O62Width/Upper.lean), using Owen's width-12 fit vendored in [lean/Owen/](lean/Owen/)) and of Theorem D ([Pure/](lean/O62Width/Pure/), plan in [BLUEPRINT-E031.md](lean/BLUEPRINT-E031.md)). [REPLAY.log](lean/REPLAY.log) is a from-scratch build. Blueprints for Theorem B's lower bound are in `lean/BLUEPRINT-B-*.md` |
| [lab/homes/phase/experiments/E021-growth/PROOF.md](lab/homes/phase/experiments/E021-growth/PROOF.md) | Paper proof of Theorem A |
| [E022-leakage](lab/homes/phase/experiments/E022-leakage/PROOF.md), [E023-minor](lab/homes/phase/experiments/E023-minor/PROOF.md), [E028-colors](lab/homes/phase/experiments/E028-colors/PROOF.md) | Full proof of Theorem B |
| [lab/proofs/Scope.lean](lab/proofs/Scope.lean), [lab/proofs/verify.sh](lab/proofs/verify.sh) | Lean statements of Theorem C and the replay script |
| [numerics/](numerics/) | The falsification test for E022, with logs |
| [reviews/](reviews/) | The independent referee reports: R1 (the lab's E022), R2 (E021, E028), R3 (the self-contained proof of E022), with their scripts |
| [lab/](lab/) | The lab's whole record: 28 registered experiments (some, including E021 and E028, as retrospective audits), their logs and 62 internal reviews |
| [site/](site/) | The explainer page and three interactive demos |

## Replay

Both replays use Lean and Mathlib 4.37.1. The main project imports the upper-bound constructions from
`mais-lean` at `a06426c`. The [vendored Fourier lemmas](lean/Owen/README.md) keep Owen’s exact-fit
definition and the declaration names used in #94. The separate modulus-five replay keeps its own
versioned cache under `.proof-cache/`.

```sh
# Theorems A and D and the upper bound of Theorem B
cd lean
lake exe cache get               # once
./replay.sh                      # rebuild the project and check axioms, writing REPLAY.log
lake env lean AxiomsCheck.lean   # print both bounds, fitsConst_seven, Theorem D and their axioms
cd ..
```

```sh
# Theorem C and the other p=5 results
lab/proofs/verify.sh --prepare   # once
lab/proofs/verify.sh             # rebuilds every module, warnings are errors, checks axioms
```

Main declarations: `PhaseAudit.width`, `PhaseAudit.pure_width`, `PhaseAudit.sharp` in `lab/proofs/Scope.lean`, plus `Lower.minimum`, `Sides.pure_minimum`, `Sharp.sharp_count` and `VectorFive.construction` in the experiment folders. The script fails unless each depends only on `propext`, `Classical.choice` and `Quot.sound`.

```sh
# Numerical test of Lemma E022 (Python 3 with numpy and scipy)
python3 numerics/twopair.py 11 1 3 7 2,6 40 0   # E022 case: expect no numerical hit (residual < 1e-9)
python3 numerics/twopair.py 11 1 3 8 2,6 40 0   # control, one more neuron: expect hits
```

## Provenance

The mathematics was produced by AI. A Codex lab (GPT-6.3 Astra), directed by Lorenzo Vella, ran for December 18–21, 2026. Claude Opus 5.5 audited it, ran the numerical test, commissioned the independent reviews, wrote the paper and explainer, formalized Theorem A in Lean with Claude Opus 5.5 subagents, and wrote a self-contained proof of Lemma E022 that a separate subagent refereed. On December 23 the lab, now run by Claude Opus 5.5 with Codex as a second checker, formalized Theorem D; a separate Codex session rebuilt and checked it. No human has refereed the proofs yet.

Credit line: Lorenzo Vella, with GPT-6.3 Astra (Codex) and Claude Opus 5.5.

## License

Copyright 2026 Lorenzo Vella.

- Our code, meaning the Lean, Python and shell files and the build files, is under [Apache 2.0](LICENSE), the licence of Lean and Mathlib.
- Everything else (the paper, this README, the explainer site, the reviews, the lab record, data and logs) is under [CC BY 4.0](LICENSES/CC-BY-4.0.txt), matching MAIS.
- Mitchell Owen's files in [`lean/Owen/`](lean/Owen/README.md) stay under CC BY 4.0, as described there.
- [`lean/O62Width/Pure/Defs.lean`](lean/O62Width/Pure/Defs.lean) contains a short proof adapted from Seinari's `fit_swap`, under CC BY 4.0 (see the file).

[`REUSE.toml`](REUSE.toml) maps every path to its licence. Until commit `8bd7549` this README put the whole repository under CC BY 4.0, and copies taken from those commits keep that licence.
