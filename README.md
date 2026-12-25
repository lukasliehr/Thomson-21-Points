# The Thomson problem for 21 points

This repository contains a computer-assisted proof that the Coulomb energy

```math
E(x_1,\ldots,x_{21})=\sum_{1\le i\lt j\le21}\frac1{\lVert x_i-x_j\rVert},\qquad x_i\in S^2,
```

of 21 points on the unit sphere has **a unique global minimizer up to orthogonal transformations and relabelling**. It is the known numerical candidate.

**Status, 25 December 2026.** Every case is closed, and all programs pass from a clean clone. The mathematics has not been independently reviewed, and there is no Lean verification yet.

[The whole proof, step by step](PROOF.md) · [Running the programs](VERIFY.md) · [What a Lean verification needs](LEAN.md) · [Handoff](HANDOFF.md)

## The minimizer

| | |
|:---|:---|
| Energy | 167.641622399270441007391589342289631252… (100 decimals in [theorem/minimizer.json](theorem/minimizer.json)) |
| Symmetry group | $C_{2v}$, of order four: a rotation by $\pi$ about an axis through one of the points, and the reflections in two planes through this axis |
| Convex hull | 57 edges and 38 triangular faces |
| Coordinates | up to $10^{-94}$ in the same file |

## How the proof works

1. **Contact graph.** Two points are in contact if their inner product is at least $.44$. Force balance and positive kernels show that the contact graph of a minimizer is a plane map with few crossings, few quadrilaterals and degrees 4 to 7. It can be completed to a 4-connected triangulation.
2. **Enumeration.** There are 36,356,611 candidates for this triangulation. Inequalities on the faces exclude all but 25.
3. **Contact assignments.** For these 25 triangulations, all possible sets of contacts are bounded together. 390, then 63, then 50 possibilities remain, each with an interval for every one of the 210 inner products.
4. **The last 50 boxes.** Exact certificates with sums of squares on four points at a time show that a configuration in such a box with energy at most that of the candidate lies in one of ten explicit balls.
5. **The balls.** In each ball the energy is larger, or the configuration equals the candidate. Around the candidate this is a local uniqueness theorem.

All certificates were found numerically and are checked with integers, rational numbers or interval arithmetic. For part of the leaves in item 3 these are intervals of machine numbers with explicit error bounds ([LEAN.md](LEAN.md), Section 4).

## Repository guide

| Location | Contents |
|:---|:---|
| [PROOF.md](PROOF.md) | All steps with statement, written proof, data and program |
| [theorem/](theorem/) | Explicit description of the minimizer, with a checker |
| [structure/](structure/PROOF.md), [geometry/](geometry/PROOF.md), [cover/](cover/COMPLETION.md), [push/structure/](push/structure/PROOF.md) | Properties of minimizers |
| [advance/](advance/README.md) | Enumeration. [advance/stored/](advance/stored/README.md) has one integer vector for each of 256,386 excluded triangulations |
| [continuum/](continuum/PROOF.md), [dual21/](dual21/README.md), [prune/](prune/README.md), [coupled/](coupled/README.md), [joint/](joint/README.md) | From 25 triangulations to 63 contact graphs |
| [core/](core/README.md), [necessary/](necessary/README.md), [flux/](flux/README.md), [strict/](strict/README.md), [crown59/](crown59/README.md), [bend/](bend/README.md) | From 63 contact graphs to 50 boxes |
| [local/](local/PROOF.md), [bridge/](bridge/README.md), [classification/](classification/README.md), [push/stationary/](push/stationary/README.md), [extend21/](extend21/README.md), [gate/](gate/README.md) | Local theorems |
| [fourpoint/](fourpoint/PROOF.md) | The last 50 boxes and the balls |
| [prior/](prior/README.md) | Notes of the 15- and 18-point proofs that are cited |
| [verification/](verification/README.md) | Logs of the replay from a clean clone |

`CHECKPOINT-*.md` and `HANDOFF-*.md` are the front pages and handoffs of earlier stages. They, and many notes in the folders, were written while the problem was open and say so. [SOURCES.md](SOURCES.md) describes the origin of methods and data.

The proof, the programs and the notes were developed with AI assistance.
