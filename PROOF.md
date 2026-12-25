# The Thomson problem for 21 points: the whole proof

This file states every step of the computer-assisted proof in logical order. For each step it names the note with the written proof, the stored data and the program that checks it. [VERIFY.md](VERIFY.md) explains how to run the programs, and [LEAN.md](LEAN.md) lists what a formal
verification can take from here and what it has to compute itself. The mathematics has not been independently reviewed.

## Theorem

For 21-tuples $x_1,\dots,x_{21}$ of unit vectors in $\mathbb R^3$ let

```math
E(x)=\sum_{1\le i\lt j\le21}\frac1{\lVert x_i-x_j\rVert}.
```

There is a configuration $X_\ast$ with the following properties.

1. $E(x)\ge E(X_\ast)$ for every $x$, with equality if and only if $x$ arises from $X_\ast$ by an orthogonal transformation and a relabelling of the points.
2. The coordinates of $X_\ast$ in a suitable orthonormal frame agree with those of [theorem/minimizer.json](theorem/minimizer.json) up to $10^{-94}$.
3. The symmetry group of $X_\ast$ is $C_{2v}$, of order four: the identity, the rotation by $\pi$ about an axis through one of the points, and the reflections in two perpendicular planes through this axis. The orbits have the sizes 1, 2, 2, 2, 2, 2, 2, 4, 4.
4. The convex hull of $X_\ast$ is a polyhedron with 57 edges and 38 triangular faces. The lists are in the same file.
5. $E_0\lt E(X_\ast)\lt E_0+10^{-100}$ with
   $E_0=167.6416223992704410073915893422896312524693343310424314980087730945531568645011905940392227771479956583$.

**Notation.** $t_{ij}=x_i\cdot x_j$, $f(t)=(2-2t)^{-1/2}$, so $E=\sum f(t_{ij})$. $U=167.6416224$. Two points are *in contact* if $t_{ij}\ge.44$, and $G$ is the contact graph, drawn with short great-circle arcs. $P$ is the trial table [local/reference.txt](local/reference.txt) with normalized rows,
$Z$ the table [bridge/saddle.txt](bridge/saddle.txt), $T_2$ the table [push/stationary/second.txt](push/stationary/second.txt). $d(x,c)$ is the Frobenius distance to a table $c$ after the best orthogonal alignment and $\delta_c(x)$ the Euclidean distance of the 210 products. Labels start at 0. Decimal
constants are exact.

**Outline.** Parts 1 and 2 show that every global minimizer has one of 25 triangulations as a "completion" of its contact graph. Parts 3 and 4 cut the possible contact graphs and the intervals of the 210 products down to 50 boxes. Part 5 treats balls around ten tables
of the low-energy region: a configuration there has energy above $U$ or is compared with $X_\ast$ directly. Part 6 shows that every configuration in the 50 boxes with energy at most $U$ lies in one of these balls.

## 1. Properties of every global minimizer

A global minimizer exists, its points are distinct, $E\le E(P)\lt U$, and the forces balance: $\sum_{j\ne i}f(t_{ij})^3(x_j-t_{ij}x_i)=0$.

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 1.1 | $E(P)\lt167.6416224$ | [structure/PROOF.md](structure/PROOF.md), introduction | [advance/competitor.py](advance/competitor.py), integer square roots |
| 1.2 | $t_{ij}\lt.7915$ for all pairs. If two points have no common contact, $t_{ij}\notin[.11,.60]$ | structure/PROOF.md §1 | `structure/separation/`: `cert21.json`, `gap21_440.json` |
| 1.3 | No three points have products $\ge.786$, $\ge.779$, $\ge.44$ | §2 | `structure/angles/`: `two440.json`, `two440_hi.json` |
| 1.4 | No point lies on a contact arc or in a closed contact triangle of others. The end points of two crossing contact arcs are mutually in contact. There is no 5-clique in $G$ | §3 | `structure/geometry.py`, integer elimination |
| 1.5 | All degrees in $G$ lie between 4 and 7. With $m$ edges, $T_3$ triangles and $n_k$ points of degree $k$: $H:=T_3-2m+76\le1$, $m\ge50$, $n_4+n_7\le8$ | §5 | `structure/valence/`, `structure/counts/` with `H440`, `m440`, `v440` |
| 1.6 | Delete both diagonals of every 4-clique. The result $R$ is a simple 3-connected plane map of degrees 3 to 7. All triangles of $R$ are faces. The other faces are quadrilaterals ($q$ of them come from 4-cliques and are called marked) and $H\in\lbrace0,1\rbrace$ pentagons | §§4, 6 | no program |
| 1.7 | $m-2q\ge50$, $H+q\le5$, $m-3q\ge47$ | §7 | `structure/counts/`: `m2q`, `Hq`, `m3q`, `crossed.py` |
| 1.8 | Every unit vector $y$ has $\max_iy\cdot x_i\gt.806$. No point has nine products $\ge.299$ | [geometry/PROOF.md](geometry/PROOF.md) | `geometry/`: `cap806.json`, `pole.json`, `nine.json` |
| 1.9 | **Completion.** There is a 4-connected geodesic triangulation $T\supseteq R$ on the same points with degrees 4 to 8, all edges $\gt.299$. It adds the larger diagonal of every marked quadrilateral and further diagonals with products in $(.299,.44)$, which are called weak edges. Let $W$ be the number of weak edges and $M=q$ the number of crossings. Then $W+M\le7$, $W+2M\le10$, $M\le5$. A triangle in a hole of $R$ has a normal vector whose product with its corners is above $.806$ and at least as large as with the other corners of the hole | [cover/COMPLETION.md](cover/COMPLETION.md) | `cover/check_constant.py` (constants only) |
| 1.10 | Bounds for pairs that are not edges of $T$ in terms of their common neighbours, for example $t\lt.02$ without a common neighbour, $t\lt.398$ with an isolated one ($.388$ if $R$ has no pentagon), $t\lt.546$ always. Without a common contact, $t\lt.02$ or $t\gt.60$ | [push/structure/PROOF.md](push/structure/PROOF.md) §§1–6 | `push/structure/check.sh`: `power/`, `anchor/`, `marks.py`, `common.py`, `geom_power.py`, `angle_bound.py`, `span.py` |
| 1.11 | Let $uvx$, $uvy$ be the faces of $T$ at the edge $uv$, $R_x=(u+v)\cdot x-1-u\cdot v$ and $D_x$ the Gram determinant. If $uv$ is weak, $R_x/\sqrt{D_x}+R_y/\sqrt{D_y}\le0$. If $uv$ is a contact and $xy$ is opposite to no other edge, $R_x+R_y\le0$ | [push/tail/README.md](push/tail/README.md), "Proof" | no program |

The proofs of 1.2 to 1.5, 1.7 and 1.10 use identities of the 18-point proof and the ordered-anchor method of the 15-point proof. Copies of the cited notes are in [prior/](prior/README.md).

## 2. The enumeration: 25 completions

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 2.1 | One inequality for all triangulations: $E-U\ge$ constant + a number for each vertex degree + a number for each face, depending on its three degrees | [advance/degrees/PROOF.md](advance/degrees/PROOF.md) | `opt54.json`, `price.json`, `prices.py` |
| 2.2 | There are 36,356,611 4-connected triangulations of the sphere with 21 vertices and maximum degree at most 8. Step 2.1 excludes 35,820,812 of those with a vertex of degree 8 or two of degree 7 and leaves 516,288 | same, "Coverage" | plantri 5.8 ([census/plantri58.tar.gz](census/plantri58.tar.gz)), `advance/degrees/launch.sh` |
| 2.3 | Requiring equal products on the two faces of an edge leaves 237,444 of these and 19,430 of the 19,511 others | same, "Sharing edge lengths" | `cube.py`, `agree.cpp`, `census.py` |
| 2.4 | The family inequality with one integer vector per triangulation excludes 256,386 of them and leaves 79 + 409 | [advance/stored/README.md](advance/stored/README.md) (full statement) | `advance/stored/*.xz`, `check.py`, `advance/middle/verify.cpp` |
| 2.5 | With several vectors, prices at the nodes and forced contacts, 25 remain: [advance/compact/open.g6](advance/compact/open.g6) | [advance/difficult/README.md](advance/difficult/README.md), [push/force/README.md](push/force/README.md) | `advance/middle/high/cert.xz`, `advance/compact/cert.xz`, `advance/difficult/check.py` |
| 2.6 | On these 25 only 474 of 1,425 edges can be weak and only 547 can be retained diagonals of crossings. $R$ has no pentagon, so the added diagonals lie in disjoint pairs of faces | [advance/change/README.md](advance/change/README.md) | `advance/change/*.xz`, `verify.py`, `holes.py`, `seal.py` |
| 2.7 | For each of the 25 triangulations every product lies in a listed interval: [advance/final/frontier.json](advance/final/frontier.json) | [advance/final/README.md](advance/final/README.md) | `advance/final/frontier.py`, `chart.py` |

## 3. From 25 completions to 63 contact graphs

The exclusions of this part and the next are binary trees. A node cuts the interval of one product $t_{ij}$ at a number $v$. One child has $t_{ij}\lt v$, the other $t_{ij}\ge v$. If the current box has symmetries, the second child may assume $t\ge v$ for all images of the pair, because the first child covers the
rest after a relabelling. After every cut the 210 intervals are tightened by Cauchy–Schwarz and geometric rules (`continuum/domain.py`). A leaf is excluded by a version of the family inequality of 2.4 with a stored coefficient vector.

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 3.1 | On every face of $T$ the Gram matrix minus $.806^2$ times the all-ones matrix is positive semidefinite, also on faces of three contacts. Rules for tightening intervals | [continuum/PROOF.md](continuum/PROOF.md) §§1, 2 | `continuum/domain.py` |
| 3.2 | Leaf inequalities. Integer kernels (L, H), adaptive kernel (Q), with angular forms, with orders up to 11 (P), with the force identity (T) | continuum/PROOF.md §3, [coupled/README.md](coupled/README.md), [strict/README.md](strict/README.md) §1, [bend/FORCE.md](bend/FORCE.md) | see [LEAN.md](LEAN.md) |
| 3.3 | Only the completions 3, 7 and 8 of the 25 are possible | continuum/PROOF.md §4, [dual21/README.md](dual21/README.md) | `continuum/witness.xz`, `cover.xz`, `center.xz`, `dual21/case*.xz` |
| 3.4 | On them, 390 contact assignments (pairs of a completion and a contact graph, up to the symmetries of the completion): [continuum/open_patterns.json](continuum/open_patterns.json) | [continuum/CONTACTS.md](continuum/CONTACTS.md) | `continuum/incompatible.xz`, `contacts.xz` |
| 3.5 | 143 of the 390 are impossible | [prune/README.md](prune/README.md) | `prune/excluded.xz` |
| 3.6 | 159 more, 88 remain | coupled/README.md | `coupled/w4.xz`, `exact.xz`, `last.xz`, `extra.xz` |
| 3.7 | 25 more, 63 remain: [joint/live.json](joint/live.json) | [joint/README.md](joint/README.md) | `joint/batch1.xz`, `batch2.xz`, `batch3.xz` |
| 3.8 | At a crossing the four sides have products $\gt.4649$ and the diagonals are below $.6591$ and $.5458$. Sharper values for two crossings with a common side | [prune/RIM.md](prune/RIM.md) | `prune/rim.py` |
| 3.9 | **Common labels.** All 63 contact graphs contain the same 54 pairs. Only the six pairs 1–5, 0–2, 7–16, 11–17, 16–20, 17–19 vary. They are the diagonals of three quadrilaterals. The intervals of all products are listed for each graph: [joint/chart.json](joint/chart.json) | joint/README.md | `joint/geometry.py` |

## 4. From 63 contact graphs to 50 boxes

Rows are written case/index as in `continuum/open_patterns.json`.

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 4.1 | On all 63 rows: 28 of the fixed contacts have products at least $.545$, $.537$, $.540$, $.521$ or $.516$ according to their orbit under the eight relabellings. In case 3 one of the pairs of the last kind only has $.501$ | [core/GEOMETRY.md](core/GEOMETRY.md) §1 | `core/outer.xz`, `core/verify.py` |
| 4.2 | The ten possible diagonals of the common graph have products in $[0,.730)$, $[0,.741)$ or $[0,.728)$ | core/GEOMETRY.md §2 | `core/diagonal.xz`, `core/corners.py` |
| 4.3 | Bounds for the products at crossings and for eight further contacts. The values are the tables `retained`, `omitted`, `floors` in [necessary/bands.py](necessary/bands.py) | [necessary/README.md](necessary/README.md) | `necessary/bands.xz` |
| 4.4 | **Refined boxes.** The intersection of 3.9, 4.1, 4.2 and 4.3, tightened by the rules of 3.1, contains the products of every global minimizer of the row, in every labelling that realizes the row | [core/README.md](core/README.md), paragraph on `states.py` | `core/states.py` |
| 4.5 | 3/40, 3/123, 7/17, 7/57, 8/22 are impossible, 58 rows remain | [flux/README.md](flux/README.md) §1 | `flux/excluded.xz`, `flux/exclude.py` |
| 4.6 | 3/155, 8/70 are impossible, 56 remain | strict/README.md §1 | `strict/strict.xz`, `strict/check.py` |
| 4.7 | 8/71, 8/72 are impossible, 54 remain | strict/README.md §2, [bend/README.md](bend/README.md) §2 | `strict/maps.xz`, `bend/cross58.xz` |
| 4.8 | 3/77, 8/23 are impossible, 52 remain | [crown59/README.md](crown59/README.md), bend/README.md §2 | `crown59/cover.xz`, `polar.xz`, `bend/crown3.xz`, `crown8.xz` |
| 4.9 | 3/4, 7/2 are impossible, 50 remain: [bend/live.json](bend/live.json) | bend/README.md §2 | `bend/single.xz` |
| 4.10 | If the two diagonals of a quadrilateral are both contacts, their products $p\ge q$ satisfy $p+q\lt.940$, so $p\lt.5$ | bend/README.md §4 | `bend/sum.xz`, `bend/diagonals.py` |

**Theorem I1.** Every global minimizer has a labelling and a row of [fourpoint/certificates/rows.json](fourpoint/certificates/rows.json) such that

* all 210 products lie in the intervals of the row (in millionths, pairs in lexicographic order),
* the 54 common pairs are contacts, all pairs other than these and the six variable ones are not, and the six symbols `contacts` say which of the pairs 1–5, 0–2, 7–16, 11–17, 16–20, 17–19 are contacts (`1`) or not (`0`),
* if both diagonals 1–5, 0–2 or 7–16, 11–17 or 16–20, 17–19 are contacts, both products are below $.5$.

*Proof.* By 1.9 the minimizer has a completion, by Part 2 one of the 25, by Part 3 it realizes one of the 63 rows in suitable labels, and by 4.5 to 4.9 one of the 50. Its products lie in the box of 4.4, and 4.10 gives the last statement. [fourpoint/verify_rows.py](fourpoint/verify_rows.py) checks that `rows.json` contains
exactly the boxes of `core/states.py` for the rows of `bend/live.json`. ∎

There are 28 different contact words. 22 of the 50 rows have a crossing.

## 5. Balls around ten configurations

These results hold for **every** configuration of 21 unit vectors, without any assumption on its contact graph.

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 5.1 | There is a stationary configuration $X_\ast$ with $d(P,X_\ast)\lt10^{-99}$. If $d(x,P)\le.10199$ then $E(x)-E(X_\ast)\ge.0008\min\lbrace d(x,X_\ast)^2,d(\tau x,X_\ast)^2\rbrace$ with an explicit relabelling $\tau$ | [local/PROOF.md](local/PROOF.md) | `local/check.py`, `basis.txt` |
| 5.2 | Items 2 to 5 of the theorem | [classification/README.md](classification/README.md) | `classification/check.py`, [theorem/minimizer.py](theorem/minimizer.py) |
| 5.3 | The same estimate with $.0001$ if $d(x,P)\le.17399$ | [push/stationary/README.md](push/stationary/README.md), result 1 | `push/stationary/check.py candidate`, `witness.xz` |
| 5.4 | If $d(x,Z)\le.162$, then $d(x,P)$ or $d(\tau x,P)$ is below $.17399$ | [extend21/README.md](extend21/README.md) §1 | `bridge/check.py` (the distances $.05357$ and $.00251$ between $Z$ and the two copies of $P$) |
| 5.5 | $E(x)\gt U$ if $.162\le d(x,Z)\le.24499$ | [gate/README.md](gate/README.md), "Proof of the annulus" | `gate/annulus.py`, `transverse.xz`, `extend21/anchor.xz` |
| 5.6 | **I2.** If $E(x)\le U$ and $d(x,Z)\le.24499$ or $\delta_Z(x)\le.6462$, then $E(x)\ge E(X_\ast)$ with equality only for the copies of $X_\ast$ | 5.3 to 5.5; the passage from $\delta_Z$ to $d$ is in local/PROOF.md, "Alignment" | |
| 5.7 | Let $c$ be $T_2$ or one of eight further tables W1, W2, V1, …, V6 and $\delta_c(x)\le r_c$ with $r_c$ between $.5015$ and $.6195$. Then $E(x)\gt U$, or $d(x',Z)\le.24499$ for a relabelling $x'$ of $x$ | [fourpoint/PROOF.md](fourpoint/PROOF.md) §4 | `fourpoint/tball/` |

## 6. The 50 boxes

| Step | Statement | Written proof | Check and data |
|---|---|---|---|
| 6.1 | Exact certificates: a list of rational matrices proves a lower bound for $E(x)-\sum_c\lambda_c\delta_c(x)^2$ on a box | [push/entry/STATEMENT.md](push/entry/STATEMENT.md), fourpoint/PROOF.md §1 | `push/entry/check16.py`, `fourpoint/check4.py`, `independent_check.py` |
| 6.2 | 19 cells: a configuration in the cell with $E(x)\le U$ has $\delta_c(x)\lt r_c$ for a relabelled copy of $Z$, $T_2$, W1, …, V6 | fourpoint/PROOF.md §2 | 17 pairs of files in `fourpoint/certificates/`, `verify_cells.py` |
| 6.3 | The 50 boxes are covered by the cells and their images under eight relabellings | fourpoint/PROOF.md §3 | `cells.json`, `verify_cover.py` |

**Proof of the theorem.** Let $x$ be a global minimizer, so $E(x)\le E(P)\lt U$. By I1 its products lie in one of the 50 boxes, in suitable labels. By 6.3 and 6.2 some relabelling of $x$ is within $r_c$ of one of the ten tables. By 5.7 a relabelling is in the ball of 5.6 about $Z$. By 5.6, $E(x)\ge E(X_\ast)$, and equality holds because $x$ is a
minimizer. So $x$ is a copy of $X_\ast$. The other items are 5.2. ∎

## What the proof relies on

* The written arguments. Steps 1.6, 1.9 and 1.11 have no program behind them, only constants are checked.
* plantri 5.8 for the completeness of the enumeration in 2.2.
* The programs: Python with integers and rationals, Arb ball arithmetic (FLINT 3.3.0), C++ kernels with 64- and 128-bit integers, and for part of the leaves in Parts 3 and 4 a C++ kernel with rounded machine numbers and explicit error bounds.
* The search programs and optimizers are not part of the proof. Their results are stored and checked.

The folders not named above contain results that are not needed: earlier stages, lower bounds for the minimal energy, entry tests, reconstruction charts and theorems about the hull. [LEAN.md](LEAN.md) lists them.
