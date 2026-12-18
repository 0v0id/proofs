# proofs

[![CI](https://github.com/0v0id/proofs/actions/workflows/ci.yml/badge.svg)](https://github.com/0v0id/proofs/actions/workflows/ci.yml)

Papers whose results are machine-checked. Each folder is one self-contained
paper: the LaTeX source and compiled PDF, a formalisation of its theorems, and
scripts that reproduce every computational claim it makes. Nothing in a paper
here is meant to be taken on trust.

## Papers

| | Paper | What it shows | Formalisation |
|---|---|---|---|
| [`causal-speed-limit`](causal-speed-limit) | *Anticipation Is Bounded by Reach* | In a deterministic local system, a device cannot know a region's future before that future arrives, unless it reaches spatially beyond that region, and then only by exactly as much as it reaches. The obstruction is finite propagation speed, not computational complexity. | Lean 4, no Mathlib; plus independent SMT and exhaustive checks |

## Layout

```
<paper>/
  paper/          LaTeX source and compiled PDF
  lean/           Lean 4 formalisation (its own Lake package)
  verification/   independent checks, with their last recorded output
  notes/          working notes, informal, superseded by the paper
```

## Continuous integration

One workflow covers the repository. For each paper it runs three jobs:

- **Lean** rebuilds the formalisation from scratch with the toolchain pinned in
  `lean-toolchain`, so the kernel rechecks every proof. Nothing is taken from a
  local build.
- **Verification** reruns the SMT and enumeration scripts. They exit non-zero on
  any failed check, so the job is red if a single one fails.
- **Paper** compiles the LaTeX in a clean TeX Live container and uploads the PDF
  as a build artifact, which also confirms the source needs no local package.

The Lean job is the one that matters: when it is green, the theorems of the
paper have been verified by a proof kernel on a machine that is not mine.

## Reproducing a paper's results

```sh
cd <paper>/lean && lake build                 # recheck the formalisation
cd <paper>/verification                       # rerun the independent checks
pip install -r requirements.txt
python verify_smt.py
python verify_rule110.py
cd <paper>/paper && latexmk -pdf main.tex     # rebuild the PDF
```

Lean installs itself through [elan](https://github.com/leanprover/elan); the
toolchain version is pinned per paper.

## Licensing and citation

Papers and notes are under [CC BY 4.0](LICENSE-CC-BY-4.0.txt); Lean sources and
verification scripts are under [MIT](LICENSE-MIT.txt). See
[`CITATION.cff`](CITATION.cff) for how to cite.
