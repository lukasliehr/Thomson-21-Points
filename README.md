# The Thomson problem for 21 points

This repository contains a computer-assisted proof of the solution of the Thomson problem for $N=21$ points on the sphere $S^2$. The Coulomb energy has a minimizer, and it is unique up to orthogonal transformations and relabelling of the points. The proof also determines its symmetry group, its convex hull, its coordinates up to $10^{-94}$ and the minimal energy up to $10^{-100}$.

**Status, December 2026.** The proof is complete, and all programs pass in a fresh clone. The mathematics has not been reviewed independently. **There is no Lean code yet.** The folder [LeanCode](LeanCode) contains a plan for the formalization.

## Theorem

For a configuration $Y=(y_1,\ldots,y_{21})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{1\le i\lt j\le21}\frac1{\lVert y_i-y_j\rVert} .
```

**Theorem.** There is a configuration $X$ of 21 distinct points on $S^2$ with the following properties:

1. Every configuration $Y$ of 21 distinct points on $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an orthogonal transformation and a relabelling of the points.
2. The symmetry group of $X$ is the group $C_{2v}$ of order 4: the identity, a rotation by $\pi$ about an axis through one of the points, and the reflections in two perpendicular planes through this axis.
3. The convex hull of $X$ is a polyhedron with 21 vertices, 57 edges and 38 triangular faces.
4. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$, where

```math
\begin{aligned}E_0=167.&64162239927044100739158934228963125246933433104243\\&14980087730945531568645011905940392227771479956583 .\end{aligned}
```

In a frame in which the axis is the third coordinate axis and the two mirrors are coordinate planes, the points form nine orbits. The table shows one point of each orbit, rounded to 12 decimals. The other points of the orbit arise by changing the signs of the first and of the second coordinate. [minimizer.json](Certificates/minimizer/minimizer.json) contains all points with 95 decimals, the symmetries, the edges and the faces.

| Points of the orbit | Coordinates of the first one | Neighbours |
|---|---|---:|
| 17 | $(0,\ 0,\ 1)$ | 4 |
| 6, 16 | $(0,\ 0.698671358423,\ 0.715442753070)$ | 6 |
| 7, 20 | $(-0.701270820307,\ 0,\ 0.712894968832)$ | 6 |
| 8, 10, 11, 19 | $(0.661186267359,\ 0.664159269034,\ 0.348891365918)$ | 5 |
| 13, 15 | $(0,\ -0.997606792567,\ -0.069142515322)$ | 6 |
| 12, 14 | $(-0.997339307415,\ 0,\ -0.072899285908)$ | 6 |
| 3, 4, 9, 18 | $(-0.654490761281,\ -0.637391821426,\ -0.406661418599)$ | 5 |
| 0, 2 | $(0,\ 0.568384282847,\ -0.822763214426)$ | 5 |
| 1, 5 | $(0.528881528985,\ 0,\ -0.848695662943)$ | 6 |

## How the proof works

1. **Properties of minimizers.** Two points are in contact if their inner product is at least $.44$. The balance of forces and positive definite kernels show that the contact graph of a minimizer is a plane graph up to a few crossings, with degrees 4 to 7. It can be completed to a 4-connected triangulation of the sphere.
2. **Enumeration.** There are 36,356,611 such triangulations. A lower bound for the energy, a sum of minima over the faces and pairs, excludes all but 25.
3. **Contact graphs.** For the 25 triangulations the possible inner products are divided into boxes. After this 63 contact graphs are left, then 55, each with an interval for every one of the 210 inner products.
4. **Cells.** Exact certificates with sums of squares on up to four points show that a configuration in one of these 55 boxes with at most the energy of the candidate lies in one of nine explicit balls.
5. **Balls.** In each ball the energy is larger, or the configuration is close to the candidate. There a local theorem gives the uniqueness.

All certificates were found with numerical optimization. The programs in this repository only check them, with integers, rational numbers and interval arithmetic.

## Repository layout

| Path | Contents |
|---|---|
| [AnalyticArguments](AnalyticArguments) | The complete mathematical argument in six parts. [AnalyticArguments/README.md](AnalyticArguments/README.md) has the outline, a table of all steps and the list of what is trusted |
| [Certificates](Certificates) | The data of all computations and the programs that verify them. [Certificates/README.md](Certificates/README.md) describes the formats and the running times |
| [LeanCode](LeanCode) | The plan for a Lean verification: the target, the list of statements, reusable code of the proof for 18 points |
| [AGENTS.md](AGENTS.md) | Working rules for this project |

## Verification

```sh
cd Certificates
pip install -r requirements.txt
WORKERS=16 bash check.sh
```

This needs Python 3.12 and g++ with C++20. The complete run took 40 minutes with 8 processes on a server. The parts can also run separately, see [Certificates/README.md](Certificates/README.md). The files in [Certificates/logs](Certificates/logs) show the output of a complete run.

## Earlier work

The programs that searched for the certificates and the notes from the time when the problem was open are not part of the current tree. They are in the history of this repository up to commit `4085761`:

```sh
git worktree add ../thomson-21-search 4085761
```

The method extends the proofs for [15](https://github.com/lukasliehr/Thomson-15-Points), [16](https://github.com/lukasliehr/Thomson-16-Points) and [18 points](https://github.com/lukasliehr/Thomson-18-Points). It uses positive definite kernels for three points as in [Cohn and Woo, *Three-point bounds for energy minimization*](https://arxiv.org/abs/1103.0485). The candidate is the known configuration of the [Cambridge Cluster Database](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html). The enumeration uses [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) by Gunnar Brinkmann and Brendan McKay (Apache License 2.0). The proof, the programs and the texts were developed with AI assistance.
