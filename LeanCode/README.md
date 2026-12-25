# LeanCode

**There is no Lean code yet.** This folder is the place for the verification in Lean 4. This file contains the plan: the statement, the list of what has to be proved, what can be taken from the [proof for 18 points](https://github.com/lukasliehr/Thomson-18-Points), and which steps are difficult.

Read first [AnalyticArguments/README.md](../AnalyticArguments/README.md) with the table of all steps, then the part on which you work. The programs in [Certificates](../Certificates) are the reference for every finite claim. They are short, and their first lines state what they prove.

## 1. The statement

The theorem should have the form of `thomson_18_points` in the showcase file for 18 points. Let $e_3$ be the axis of the minimizer and $x_1=0$, $x_2=0$ the two mirrors. A configuration with these symmetries and with the orbits of the minimizer depends on ten real numbers.

| Points | Form | Parameters |
|---|---|---|
| 17 | $(0,0,1)$ | |
| 6, 16 – 13, 15 – 0, 2 | $(0,\pm\sqrt{1-z^2},z)$ | one height $z$ for each orbit |
| 7, 20 – 12, 14 – 1, 5 | $(\pm\sqrt{1-z^2},0,z)$ | one height $z$ for each orbit |
| 8, 10, 11, 19 | $(\pm x,\pm y,\sqrt{1-x^2-y^2})$ | $x,y$ |
| 3, 4, 9, 18 | $(\pm x,\pm y,-\sqrt{1-x^2-y^2})$ | $x,y$ |

So the theorem states: there are ten real numbers within $10^{-90}$ of given decimal numbers such that the configuration is the unique minimizer up to orthogonal maps and relabelling, its symmetry group consists of the four maps $(\pm x_1,\pm x_2,x_3)$, its convex hull has the 57 edges and 38 triangles of the list, and $E_0\lt E(X)\lt E_0+10^{-100}$. All numbers and lists are in [minimizer.json](../Certificates/minimizer/minimizer.json), with 95 decimals.

## 2. Method

As for 18 points: a checker is a function with values in `Bool` on natural numbers or integers. A certificate is accepted by `check data = true := by decide +kernel`, and a soundness theorem turns this into a mathematical statement. No `native_decide`, no `sorry`, no further axioms. The repository for 18 points uses Lean 4.33.0. Suggested layout, the same as there:

| Path | Contents |
|---|---|
| `Showcase.lean`, `lakefile.toml`, `lean-toolchain` | statement and project files |
| `LeanCode/T21/` | definitions, analytic part, checkers, soundness theorems |
| `Certificates/T21/` | Lean modules with data, stored as `.lean.xz`, written by programs from the files that are already there |

## 3. Analytic statements

The last column names the files of `LeanCode/T18` for 18 points that treat the same or a similar statement.

| | Statement | Proof | 18 points |
|---|---|---|---|
| A01 | A minimizer exists and satisfies the equations of equilibrium | [Part 1](../AnalyticArguments/part1_minimizers.md), Setting | `Minimizer`, `Stationary`, directly |
| A02 | The matrices $(P_l(t_{ij}))$ are positive semidefinite. Degrees up to 20 occur | Part 1, §2 | `Thomson18.Zonal.C01_coefficients`, up to degree 24 |
| A03 | Rooted forms with the kernels $Q_k$, orders $k\le14$ | Part 1, §2 | the three-point bound in `CAP`, `Anchors…` |
| A04 | Force identities, multiplied by functions of the products | Part 1, §2 | `Anchors…`, `Marked…` |
| A05 | Two or three marked points: steps 1.2, 1.3, 1.10 | Part 1, §§3, 4, 10.3 | `Anchors…`, `Marked…` |
| A06 | The energy as a sum over triples in classes: steps 1.5, 1.7, 1.8, 1.10 | Part 1, §§6, 8, 10.1 | `GraphBounds…`, `DrawingCount…` |
| A07 | Crossing contacts: 4-cliques, inequality (4), the estimate with twelfth powers | Part 1, §§5, 6, 10.2, [Part 3](../AnalyticArguments/part3_contact_graphs.md), §7 | `Thomson18.Crossing…` in part |
| A08 | The plane map $R$: faces, Euler's formula, 3-connectivity | Part 1, §7 | `Drawing…`, `CountFinish` |
| A09 | The completion $T$, step 1.9 | Part 1, §9 | the completion of quadrilaterals in `Drawing…`. The normals and the bound for the added diagonals are new |
| A10 | Pairs that are no edges of $T$ | Part 1, §10 | new in most parts |
| A11 | The two inequalities at an edge | Part 1, §11 | new |
| A12 | Every 4-connected triangulation with 21 vertices and degrees 4 to 8 is in a generated list | [Part 2](../AnalyticArguments/part2_enumeration.md), §2 | `DrawingEmbed…`: generation from the octahedron by splittings of vertices |
| A13 | The family inequality | Part 2, §4 | the Legendre part in `Global…`, the rest is new |
| A14 | The rules for intervals | Part 3, §1 | `Strong…` in part |
| A15 | The leaf inequalities, with the quadratic form in the angles and the balance of forces | Part 3, §2 | new |
| A16 | The comparison near a table, the local theorem, the balls | [Part 5](../AnalyticArguments/part5_balls.md) | `Gap…`, `Matrix…`, `LocalResult` for one stationary configuration |
| A17 | The certificates of the cells | [Part 6](../AnalyticArguments/part6_cells.md), §1 | `Labelled…`, `CAP/Wsos`. Clusters of four points are new |
| A18 | Symmetry group, convex hull, decimal places | Part 5, §3.2 | `Geometry…`, `Height…`, `Candidate` |
| A19 | The conclusion from (I1) and (I2) | Part 6, §4 | `Equality`, `Conclusion` |

## 4. Finite claims

"Time" is the approximate processor time of the programs in this repository. They are compiled C++ or use FLINT, except for certificate.py. A checker that runs in the kernel of Lean is slower by several orders of magnitude, so the large entries need better certificates.

| Steps | What the checker computes | Amount | Time |
|---|---|---|---|
| 1.2, 1.3 | Signs of polynomials in two chords and one product | 8,267 boxes | 30 s |
| 1.4 | Positive definiteness of 3 matrices of order 4 and 3,072 of order 10 | | 1 s |
| 1.5, 1.7, 1.8, 1.10 (`power_sum.py`) | Polynomials of degree at most 24 in three variables on the domain with nonnegative Gram determinant | 581,263 boxes with up to $25^3$ coefficients | 2 min |
| 1.10 (`gap.py`) | The same with degree 59: five polynomials for all triples, and four for the triples with a marked pair | **27.7 million boxes**, and 13,258 boxes | 3 min |
| 1.10 (`transfer.py`) | Inequalities between five or six products, in integers | 9,372 boxes | 3 s |
| 1.10 (`isolated.py`, `span.py`) | Lower bounds for angles on a grid of products, and min-plus products of matrices | matrices of order up to 330 | 12 s |
| 2.1 | 35 minima in three variables with angles and square roots. The same on $20^3$ parts of the domain for all triples of degrees, for step 2.3 | table with $96^3$ nodes | 1 min |
| 2.2 | Enumeration | **36,356,611 triangulations** | with 2.3 |
| 2.3 | Minima of integer tables with $20^3$ entries for each face, four rounds | 535,799 triangulations | 6 min |
| 2.4 | For each triangulation 38 minima in three variables and 153 in one | **256,386 triangulations**, $1.4\cdot10^{11}$ nodes | 25 min |
| 2.5, 2.6 | The same with $96^3$ nodes and implications between contacts | 2,343 vectors | 27 min |
| 2.7, 3.9, 4.4 | Interval bounds in integers and relabellings | 25 cases, 63 rows | 1 min |
| 3.3 – 3.7, 4.1 – 4.7 | Tightening of intervals at the nodes of trees, one inequality at each leaf | 28,454 leaves | 92 min |
| 3.8 | An inequality in two variables, in integers | 22,196 boxes | 1 s |
| 5.1, 5.3, 5.4 | Polynomial matrices of order 57 in three variables, positive definite at the nodes of a grid. Norm bounds | 50,162 matrices of order 57 | 75 min |
| 5.3, 5.4 | Positivity of nine polynomials of degree 32 in three variables, with integers. The subdivisions are stored | 10,609 boxes | in the line above |
| 5.2 | Automorphisms of a graph, signs of determinants, one sum of 210 square roots | | 1 s |
| 6.1, 6.2 | Expansion of polynomials with rational coefficients, sums of absolute values | 17 certificates, 327 MB | 10 min |
| 6.3 | Comparison of rational end points | 55 boxes, 19 cells | 1 s |

## 5. Difficult points

1. **The enumeration (A12, 2.2).** plantri generates 136,610,879 4-connected triangulations with 21 vertices, and 36,356,611 of them have degrees up to 8. For 18 points the Lean proof generates 421,525 triangulations. 98.5 per cent of the 36 million are excluded by the inequality 2.1, which depends only on the degrees of the vertices of each face. A generation in Lean should use such a condition as early as possible.
2. **The minima over faces (A13, 2.4).** The table method visits $24^3$ nodes for each face. The vectors are complete certificates, so another method for the lower bounds may be used, for example an adaptive subdivision, or a cheaper inequality without angles that excludes most of the triangulations first. For 18 points a bound with five Legendre polynomials excluded 2.3 million graphs.
3. **`gap.py`.** 27.7 million boxes for five polynomials. A sum of squares certificate as in Part 6 or a finer choice of intermediate values $t_0$ would be smaller.
4. **Machine numbers.** The 3,375 leaves of the kinds Q, P and T are checked with intervals of double precision numbers ([leaf_interval.cpp](../Certificates/kernels/leaf_interval.cpp)). A formal proof has to repeat these inequalities with integers. The coefficients of the leaves are integers already. The smallest bounds are about $5\cdot10^{-8}$ above zero.
5. **Topology.** Steps 1.6 and 1.9 are written arguments about arcs on the sphere, plane maps and hulls.

## 6. What is computed by the programs and not stored

* The tables of nodal values for the family inequality and the leaves. [tables.py](../Certificates/kernels/tables.py) computes them. The table with $20^3$ entries for every triple of degrees, which step 2.3 uses, comes from [degrees.py](../Certificates/part2_enumeration/degrees.py). A formal proof has to show that all these numbers are lower bounds.
* The subdivisions of boxes in Part 1 and in the leaves of the kinds Q, P and T.
* The prices at the nodes of a leaf with a positive `cap`. They follow from 40 rounds of a deterministic integer program, `balance` in [leaf.cpp](../Certificates/kernels/leaf.cpp), and can be exported from it.
* The boxes at the nodes of the trees. They follow from the first box by `Domain.refine` in [boxes.py](../Certificates/kernels/boxes.py).
* Symmetries of graphs and the finite lists in steps 2.6 and 3.4.

None of this depends on the processor.

## 7. Shortcuts

* **Part 6 does not need the individual intervals of the 55 boxes.** Let $\mathcal D$ be the box of [envelope.json](../Certificates/part6_cells/envelope.json). It is enough to know that a minimizer has a labelling with all products in $\mathcal D$, with the 54 common contacts, with no other contacts than the six variable diagonals, with one of the 32 contact words of the rows, and with both products below $.5$ at a crossing. `cover.py --words` checks this for 45 of the 64 possible words.
* All 63 boxes of step 4.4 lie in $\mathcal D$, and their contact words are among the 45. So steps 4.5 and 4.6 would be superfluous if the bound $.5$ at the crossings were proved for the eight rows 3/40, 3/77, 3/123, 3/155, 7/2, 7/17, 7/57 and 8/71 as in step 4.7.
* The cells and balls (Parts 5 and 6) are statements about all configurations in a region. They need neither the completion nor the equations of equilibrium, so they can be verified first and independently of Parts 1 to 4.

## 8. Where to start

1. The statement and the definitions, from the files `Basic` and `Showcase` for 18 points.
2. Part 6: the soundness theorem A17 and a checker for the certificates. It is pure polynomial arithmetic with rational numbers, and [certificate.py](../Certificates/part6_cells/certificate.py) is a complete description.
3. Part 5: the comparison near a table. The integer test of the soft polynomials (`least` in [ball.py](../Certificates/part5_balls/ball.py)) can be taken over as it is.
4. Part 1 with the checkers for 18 points.
5. In parallel, a study of the enumeration, because it decides about the form of Part 2.

The programs that found the certificates are in the history of this repository, see [the main README](../README.md#earlier-work). They are useful if a formal proof needs certificates of another shape. The working rules are in [AGENTS.md](../AGENTS.md).
