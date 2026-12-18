# Anticipation Is Bounded by Reach

[![Lean](https://github.com/OWNER/causal-speed-limit/actions/workflows/ci.yml/badge.svg)](https://github.com/OWNER/causal-speed-limit/actions/workflows/ci.yml)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](LICENSE-CC-BY-4.0.txt)
[![Code: MIT](https://img.shields.io/badge/code-MIT-blue.svg)](LICENSE-MIT.txt)

> *Finite propagation speed, not computational complexity, is what prevents a
> deterministic system from predicting itself.*

A machine-checked proof that in a discrete, deterministic, local system, a
device embedded in the system cannot know the future of a region before that
future arrives, unless it reaches spatially beyond that region, and then only
by exactly as much as it reaches.

---

## The result in plain language

Take a universe made of cells that update in lockstep from their neighbours: a cellular automaton. Put an observer *inside* it, made of the same cells,
running on the same physics. Can it know the state of some region $n$ ticks
from now, *before* those $n$ ticks have elapsed?

The classical answer appeals to self-reference (build a device that reads its
own forecast and does the opposite) or to computational irreducibility (some
systems have no shortcut). Neither is what settles it.

What settles it is signalling delay:

1. By locality, the state of a target region $R$ at time $n$ depends on cells up
   to $n$ steps away: the causal cone. That much is standard.
2. In most systems the cells at the **edge** of that cone genuinely matter:
   flipping one of them changes the answer. Call such a system **saturated**.
3. A predictive device is itself a physical object inside the same dynamics, so
   its own state at time $m$ depends only on cells within $m$ steps of itself.
4. Therefore every cell that matters must lie within reach of the device.

Writing $a = n - m$ for the anticipation gained and $j$ for how far the device
extends beyond its target, this yields

$$a \le j$$

**To gain $a$ steps of advance warning, a device must reach at least $a$ cells
further out. One cell of reach buys at most one step of warning, never more.** A
device contained in the region it predicts ($j = 0$) can never answer early.

The bound cannot be tightened, since for the shift it is met exactly, but reach is
*necessary, not sufficient*: whether a given system lets a device convert its
reach into actual foreknowledge is a computational question, left open here.

No computability assumption is made on the device: the theorem holds for a
massively parallel machine, for an oracle machine, and for a readout that is not
a computable function at all.

### Three findings that reframe the problem

| Finding | Why it matters |
|---|---|
| **Turing-completeness is not the relevant hypothesis.** Declare a wider neighbourhood for Rule 110 and the dynamics, and hence the computational power, is unchanged, yet saturation is lost. | The property that does the work is geometric, and can be read off two entries of the transition table. |
| **Anticipation ≠ computational shortcutting.** Rule 90 admits an $O(\log n)$ shortcut (when $n$ is a power of two, only *two* cells matter) yet permits no anticipation at all: those two cells sit at the extremities of the cone. | A shortcut saves *computation*, not *advance*. The two notions are measured by different quantities: the cardinality of the sensitive set versus its radius. |
| **Modelling the predictor as a Turing machine hid the mechanism.** That model smuggles in sequentiality, and the resulting bound vanishes for a parallel device. | Dropping it gives a theorem that is simpler *and* strictly stronger. |

### What is *not* claimed

This is a **speed limit**, not a **computation limit**. It is not computational
irreducibility in Wolfram's sense. A spatially extended device with reach
$j \ge n$ is geometrically permitted to anticipate; whether it can actually do
so is the question of $\mathsf{P}$-completeness of the cellular-automaton
prediction problem, and settling it would separate $\mathsf{P}$ from
$\mathsf{NC}$.

---

## Repository layout

```
paper/          LaTeX source and compiled PDF
lean/           Lean 4 formalisation (no Mathlib)
verification/   Independent SMT and exhaustive-enumeration checks
notes/          Working notes in French (informal, superseded by the paper)
```

## Results and where they live

| Result | Paper | Lean |
|---|---|---|
| Locality, causal cone | Def. 1–2 | `IsLocal`, `cone`, `coneSet` |
| Causal cone determines the future | Thm. 3 | `cone_determines`, `coneSet_determines` |
| Cone monotonicity and composition | Lem. 4 | `cone_succ`, `cone_mono`, `cone_trans` |
| Internal predictor | Def. 6 | `Predictor`, `Predicts`, `Anticipates` |
| **Information barrier** | **Thm. 8** | **`barrier`** |
| Non-predictability from a witness | Cor. 9 | `no_predictor`, `no_predictor_of_witness` |
| **Space–time trade-off** | **Thm. 12** | **`tradeoff`, `anticipation_le_reach`** |
| The bound is attained (shift) | Prop. 14 | `shiftPredictor`, `shift_attains` |
| Left-front lemma | Lem. 16 | `front_step_of`, `front_iter_of` |
| Rule 110 saturates its cone | Thm. 17 | `saturates_of`, `rule110_witness` |
| **No anticipation in Rule 110** | **Cor. 18** | **`rule110_no_anticipation`**, `rule110_reach_bound` |
| Rule 90 separates the two notions | Prop. 20 | `rule90_no_anticipation` (saturation half) |
| Turing-completeness ⇏ saturation | Prop. 21 | `phi110_local_wide`, `cone110_3_reach`, `phi110_influence_bounded` |
| The head must visit every sensitive cell | Lem. 23 | `run_agrees`, `head_must_visit` |
| **Sequential light cone** | **Thm. 24** | **`head_dist`, `seq_distance`** |
| Sequential cardinality bound | Prop. 25 | not formalised (pigeonhole) |

**Every theorem of the paper is machine-checked.** Distances are rendered
combinatorially in the Lean sources: "$q$ lies further than $k$ from $R$"
becomes `¬ coneSet N k R q`, and "the device reaches at most $j$ beyond $R$"
becomes `Reach N D R j`. This states the trade-off without suprema or a metric,
which is what keeps the development free of Mathlib.

Three supporting statements are left to exhaustive computation instead: the
$2^{\operatorname{popcount}(n)}$ cardinality formula for Rule 90 (it rests on
Kummer's theorem), the counting step of Prop. 25 (a pigeonhole argument on
finite sets), and the survey of the 256 elementary rules, which is a computation
rather than a theorem.

## Building

### Paper

```sh
cd paper && latexmk -pdf main.tex
```

### Lean formalisation

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean/lean-toolchain`. No Mathlib dependency, so the build is fast.

```sh
cd lean && lake build
```

### Independent verification

```sh
pip install -r verification/requirements.txt
python verification/verify_smt.py
python verification/verify_rule110.py
```

`verify_smt.py` encodes each cell's local rule as an **uninterpreted function**,
so Z3 establishes the theorems for *all* local rules simultaneously, including
non-homogeneous ones, and for all configurations. The readout of a predictor is
likewise uninterpreted. It also checks **sharpness**: weakening the cone to
$N^{(n-1)}(A)$, or the barrier to $N^{(m-1)}(D)$, makes the negation satisfiable,
so both bounds are exactly right rather than conservative.

`verify_rule110.py` performs complete finite enumeration, with no sampling, of the
local facts, the left-front invariant for $n = 1 \ldots 300$, the exact
sensitivity radius of all 256 elementary rules for $n \le 7$ (reported also up to the 88 reflection/conjugation classes), the
declared-neighbourhood counterexample, and the Rule 90 separation (sensitive-set
cardinality $2^{\operatorname{popcount}(n)}$ against sensitivity radius $n$, for
$n \le 12$).

The last recorded output is in `verification/verification.log`.

## Status

- **Paper**: complete, 15 pages.
- **SMT and enumeration checks**: 26 SMT instances and all enumeration checks
  pass; see `verification/verification.log` and the CI run.
- **Lean formalisation**: covers every theorem; self-contained, no Mathlib. It is compiled by CI on
  every push; the badge above reports the current state of that build.

## Citing

See [`CITATION.cff`](CITATION.cff), or:

> M. Guillemain d'Echon and Claude Opus 5.5, *Anticipation Is Bounded by Reach:
> Finite propagation speed, not computational complexity, is what prevents a
> deterministic system from predicting itself*, 2026.

## License

- Paper and notes: [CC BY 4.0](LICENSE-CC-BY-4.0.txt)
- Lean sources and verification scripts: [MIT](LICENSE-MIT.txt)

## References

- R. Courant, K. Friedrichs and H. Lewy, *Über die partiellen Differenzengleichungen der mathematischen Physik*, Mathematische Annalen **100** (1928); the continuous ancestor of the causal cone.
- G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical Systems Theory (1969), DOI `10.1007/BF01691062`.
- M. A. Shereshevsky, *Lyapunov exponents for one-dimensional cellular automata*, Journal of Nonlinear Science **2** (1992), 1–8, DOI `10.1007/BF02429850`; the asymptotic form of the sensitivity radius used here.
- D. H. Wolpert, *Physical limits of inference*, Physica D (2008), DOI `10.1016/j.physd.2008.03.040`; the self-reference route to impossibility.
- M. Cook, *Universality in Elementary Cellular Automata*, Complex Systems **15** (2004), no. 1.
- D. Griffeath and C. Moore, *Life Without Death is P-complete*, Complex Systems **10** (1996), 437–447.
- P. Kůrka, *Languages, equicontinuity and attractors in cellular automata*, Ergodic Theory and Dynamical Systems **17** (1997), DOI `10.1017/S014338579706985X`.
- N. Israeli and N. Goldenfeld, *Computational Irreducibility and the Predictability of Complex Physical Systems*, Phys. Rev. Lett. **92** (2004), 074105, DOI `10.1103/PhysRevLett.92.074105`.
- H. Zwirn and J.-P. Delahaye, *Unpredictability and Computational Irreducibility*, `arXiv:1111.4121`; irreducibility formalised purely as computational cost.
- S. Wolfram, *A New Kind of Science*, Wolfram Media, 2002, ch. 12.
