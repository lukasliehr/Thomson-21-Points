# The proof

This folder contains the complete mathematical argument. Finite computations are stated as *steps*. Each step has a program and data in [Certificates](../Certificates), and [Certificates/README.md](../Certificates/README.md) describes the formats and how to run the programs.

## The theorem

For a configuration $x=(x_1,\dots,x_{21})$ of unit vectors in $\mathbb R^3$ let

```math
E(x)=\sum_{1\le i\lt j\le21}\frac1{\lVert x_i-x_j\rVert}=\sum_{1\le i\lt j\le21}f(x_i\cdot x_j),\qquad f(t)=(2-2t)^{-1/2},
```

where $E(x)=\infty$ if two points are equal.

**Theorem.** There is a configuration $X_\ast$ with the following properties.

1. $E(x)\ge E(X_\ast)$ for all configurations $x$, with equality if and only if $x$ arises from $X_\ast$ by an orthogonal map and a relabelling of the points.
2. The symmetry group of $X_\ast$ has order 4. It consists of the identity, a rotation by $\pi$ about an axis through one of the points, and the reflections in two perpendicular planes through this axis ($C_{2v}$).
3. The convex hull of $X_\ast$ is a polyhedron with 21 vertices, 57 edges and 38 triangular faces.
4. $E_0\lt E(X_\ast)\lt E_0+10^{-100}$ for

```math
\begin{aligned}E_0=167.&64162239927044100739158934228963125246933433104243\\&14980087730945531568645011905940392227771479956583 .\end{aligned}
```

The file [minimizer.json](../Certificates/minimizer/minimizer.json) contains the coordinates of $X_\ast$ up to $10^{-94}$ in a frame where the symmetries are changes of signs, the four relabellings, the edges and the faces.

## Outline

Let $x$ be a global minimizer. It exists, and $E(x)\lt U:=167.6416224$.

1. [**Properties of minimizers.**](part1_minimizers.md) Two points are *in contact* if their product is at least $.44$. The balance of forces and positive definite kernels give bounds for the products, the number of contacts and the degrees. The contact graph is a plane graph up to a few crossings. After deleting the diagonals of crossings and dividing the remaining quadrilaterals it becomes a 4-connected triangulation $T$ of the sphere with degrees 4 to 8, the *completion*.
2. [**The completion is one of 25 triangulations.**](part2_enumeration.md) There are 36,356,611 such triangulations. For each of them the energy is bounded from below by a sum of functions of single products and of functions of the three products in a face. This *family inequality* excludes all but 25, for all possible contact graphs at once.
3. [**From 25 completions to 63 contact graphs.**](part3_contact_graphs.md) The set of possible products is divided into boxes. On each box a similar inequality gives $E\gt U$. In suitable labels all remaining contact graphs contain the same 54 contacts.
4. [**From 63 contact graphs to 55 boxes.**](part4_boxes.md) The intervals are sharpened, and eight contact graphs are excluded. The result (I1): the 210 products of $x$ lie in one of 55 boxes.
5. [**The minimizer and nine balls.**](part5_balls.md) Near the trial configuration $P$ the energy has a unique minimum $X_\ast$. The result (I2): a configuration in one of nine explicit balls has $E\gt U$, or $E\ge E(X_\ast)$ with equality only for copies of $X_\ast$.
6. [**The cells.**](part6_cells.md) The 55 boxes are covered by 19 cells. In each cell an exact certificate with sums of squares shows: if $E(x)\le U$, then $x$ lies in one of the nine balls. Together with (I2) this proves the theorem.

Parts 5 and 6 are statements about all configurations in a region. They use nothing from Parts 1 to 4 except (I1) in the last step.

## All steps

| Step | Statement | Program |
|---|---|---|
| 1.1 | The trial configuration has $E(P)\lt U$ | `energy_bound.py` |
| 1.2 | All products are below $.7915$. Two points without a common contact have no product in $[.11,.60]$ | `separation.py` |
| 1.3 | No triple with products $\ge.786,.779,.44$ | `forbidden_triple.py` |
| 1.4 | Crossing contacts form a contact 4-clique, no contact 5-clique | `crossings.py` |
| 1.5, 1.7 | Degrees 4 to 7, and inequalities for the numbers of contacts, triangles and 4-cliques | `counts.py` |
| 1.6 | The plane map $R$ is 3-connected, its faces have length at most 5 | written argument |
| 1.8 | Every direction has a product above $.806$ with a point. Crowding. Nine products | `caps.py` |
| 1.9 | The completion $T$ | written argument, constants in `completion.py` |
| 1.10 | Bounds for the products of pairs that are no edges of $T$ | `power_sum.py`, `gap.py`, `transfer.py`, `isolated.py`, `span.py` |
| 1.11 | Two inequalities for the two faces at an edge | written argument |
| 2.1 | An inequality that depends only on the degrees | `degrees.py` |
| 2.2, 2.3 | Enumeration with plantri. 256,874 triangulations are left | `enumeration.py` |
| 2.4 | 256,386 of them are excluded by one vector each | `vectors.py` |
| 2.5 | 463 are excluded by several vectors each. 25 are left | `several.py` |
| 2.6 | Possible weak edges and crossings, no pentagon | `weak.py` |
| 2.7 | Intervals for all products | `cases.py` |
| 3.1, 3.2 | Rules for intervals, leaf inequalities | `kernels/` |
| 3.3 | Three completions are left | `completions.py` |
| 3.4 | 390 contact graphs are left | `assignments.py` |
| 3.5 – 3.7 | 63 contact graphs are left | `exclusions.py` |
| 3.8 | Products at a crossing | `crossings.py` |
| 3.9 | Common labels | `labels.py` |
| 4.1 – 4.4 | Sharper intervals, refined boxes | `bounds.py` |
| 4.5, 4.6 | Eight contact graphs are impossible, 55 are left | `exclusions.py`, `row_3_77.py` |
| 4.7 | Products at the crossings of 22 of them are below $.5$ | `crossing_sums.py` |
| 5.1 | Local theorem | `local.py` |
| 5.2 | Description of $X_\ast$ | `minimizer/check.py` |
| 5.3, 5.4 | Nine balls | `ball.py` |
| 6.1, 6.2 | Certificates and cells | `cells.py`, `certificate.py` |
| 6.3 | The cells cover the 55 boxes | `rows.py`, `cover.py` |

## Notation used in all parts

* $x_i\cdot x_j$ is called the *product* of the points $i$ and $j$. $t_{ij}$ is the product and $\sqrt{2-2t_{ij}}$ the *chord*, the distance of the two points.
* $U=167.6416224$ is slightly above the energy of the trial configuration. In Parts 1 to 4, $a=.44$ (contacts), $b=.7915$ (upper bound for all products) and $h=.806$ (step 1.8). Other letters have a meaning only within a part, as defined there.
* $P_l$ are the Legendre polynomials with $P_l(1)=1$, $T_n$ the Chebyshev polynomials. The number of contacts of a point is its *contact degree*.
* Decimal numbers are exact rational numbers. $\blacksquare$ marks the end of a proof.

## What is trusted

* **The enumeration.** plantri 5.8 is assumed to generate every 4-connected triangulation with 21 vertices. The programs compare the number of triangulations in five classes with stored counts, but this is no proof.
* **Programs and arithmetic.** The programs use integers, rational numbers and ball arithmetic (FLINT). 3,375 of the 28,454 leaves in Parts 3 and 4 use intervals of double precision numbers with explicit error bounds (Part 3, Section 2.2).
* **The written arguments** have not been reviewed independently, and no part has been verified in Lean yet.
