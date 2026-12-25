# Five exclusions and recovery from 33 products

**16 December 2026. Global optimality remains open.** Assume the [63-row result](../joint/README.md) with its [continuous and local refinements](../core/README.md). Write \(t_{ij}=Y_i\cdot Y_j\), \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\) and \(U=167.6416224\). The [trial energy](../advance/competitor.log) is below \(U\). We seek to prove uniqueness of the [isolated stationary solution](../local/PROOF.md) among global minimizers, up to permutations and orthogonal transformations.

[Live cases](live.json) · [Three-point recovery](RECOVERY.md) · [Hull theorem](../frame/README.md) · [Signed tests](../radii/README.md) · [Replay](verified.log) · [Handoff](../HANDOFF.md)

## 1. Removing five assignments

Each case and index has its original meaning in [the exact contact list](../continuum/open_patterns.json). A contact has product at least .44. The selected triangulation \(T\) uses the diagonal with the larger product at a crossing, allowing a tie. Use \(G\) for the contact graph and \(R\) for the uncrossed contacts. Denote the 52 fixed pairs of the exchange graph by \(C\).

| Case | Index | Map code for \((R,G)\) | Leaf comparisons | Strict lower excess over \(U\), rounded down |
|---:|---:|---:|---:|---:|
| 3 | 40 | 96 | 476 | .000001653917 |
| 3 | 123 | 145 | 456 | .000002222483 |
| 7 | 17 | 96 | 290 | .000000490681 |
| 7 | 57 | 145 | 232 | .000005068927 |
| 8 | 22 | 96 | 406 | .000002543507 |

[exclude.py](exclude.py) checks [five complete trees](excluded.xz) starting at the individual mandatory intervals in [states.py](../core/states.py). It maps all 210 intervals back to the original graph6 record, matches the record bytes and the digest of the endpoints, and verifies every split and terminal by the [coupled scalar comparison](../coupled/README.md). The 1,860 leaves use 1,210 integer grid comparisons, 646 adaptive comparisons and four angular quadratic comparisons. Each bound is strictly positive. Omitted labels and fitted candidate shapes play no role in this verification.

For coverage, the lower child of a split takes the strict upper cut on one product. The other child imposes the complementary lower cut on every image under record automorphisms preserving the current box. If some image violates the lower bound we can relabel to the first child. Every interval at an exact assignment already specifies a side of .44, so the permutation preserves the assignment. All old hinge and angle hypotheses remain valid on the relabelled tuple.

The [updated enumeration](front.py) gives the following counts. The 58 representatives are the exact complement of the exclusions in the earlier results and these five trees. They represent 129 labelled assignments.

| Case | Before | Remaining | Labelled remaining |
|---:|---:|---:|---:|
| 3 | 27 | 25 | 47 |
| 7 | 12 | 10 | 16 |
| 8 | 24 | 23 | 66 |

### A unique possible graph at 59 contacts

All appearances of code 96 have been excluded. There are 22 remaining map codes and two with double crossings, 92 and 145. In the main labels, if two crossings occur, both pairs 7–16 with 11–17 and 16–20 with 17–19 are crossed. **1–5 is always absent** in this situation. The last possible contact is 0–2.

* With 59 contacts, the [map code](../continuum/maps.json) must be 92. Its eight degree-five vertices induce two disjoint paths on four vertices each. This distinguishes it even as an abstract graph from code 96, whose corresponding paths have three and five vertices. Only representatives 3/77 and 8/23 remain.
* With two crossings and 58 contacts, deleting 0–2 from that same labelled graph gives code 145. The possibilities are 3/155, 8/70, 8/71 and 8/72.

Here a representative denotes an assignment on the selected completion. Survival proves neither realizability nor stationarity. Excluding these six assignments would eliminate every double crossing. The single-crossing and unmarked cases would still need proof.

**Strict order in 8/70.** In the main labels we have \(t_{7,16}>t_{11,17}\) and \(t_{16,20}>t_{17,19}\). To see this, observe that in code 145 the only unmarked quadrilateral has corners \(0,1,2,5\). The two vertices of degree four in \(R\) are 16 and 17. Among pairs consisting of one of these four corners and one of the degree-four vertices, only \(2,16\) have a common contact neighbor in \(G\), namely 13. This identifies 2 and 16 independently of the choice of diagonal at either crossing.

The weak diagonal in 8/70 is 1–5, which avoids 2. Of the four surviving rows with this contact graph, [the checker](front.py) finds that only 8/70 has a weak diagonal avoiding that distinguished corner. Both selected crossing diagonals there end at 16. In case of a tie the [completion rule](../cover/COMPLETION.md) permits switching the tied diagonal while leaving the weak diagonal alone. This would give another necessary row of the same kind with a selected crossing diagonal avoiding 16. None remains. This proves both strict signs.

## 2. Analytic reductions on the remaining cases

The [recovery theorem](RECOVERY.md) replaces the 35-input stationary search by **33 contact products and 33 scalar force equations**. Four comparisons prove one weighted lower bound, then a secant estimate for the tangential Coulomb force and a three-by-three matrix calculation prove unique recovery of points 4, 2 and 17 in the chosen order. The interval routines can reject boxes with a nonzero force residual. In these recovery labels, simultaneous deviations of at most .00070 from the 33 exchange products imply entry. The 39-product geometric reconstruction remains available when stationarity is unavailable.

The [hull proof](../frame/README.md) shows that at least 51 of the 52 fixed contacts are genuine edges of the convex hull. Every projected hull triangulation contains the 28 outer edges and at least 23 of the 24 spokes. The sum of the positive support residuals on \(C\) is less than .0245. Across the 58 rows at most 445 individual row and spoke choices for a possible omission remain before the next test.

The [new local comparisons](../radii/README.md) involve the four orbits of spokes of \(C\). Here and below \(B,A,D_1,D_2\) are the orbits of 8–14, 3–12, 0–15 and 6–15. In particular any one of the following sets of simultaneous lower bounds implies uniqueness at a global minimum on the relevant envelope.

| Test | \(B\) | \(A\) | \(D_1\) | \(D_2\) |
|---|---:|---:|---:|---:|
| [16 spokes](../core/README.md#2-a-smaller-exterior) | .619 | .648 | — | — |
| [20 spokes](../radii/thin.json) | .611 | .643 | .559 | — |
| [24 spokes](../radii/band.json) | .611 | .643 | .550 | .580 |

A dash retains the existing envelope on that orbit. There are also two signed tests, and a deficient spoke forces changes with prescribed directions at **two distinct other pairs**, one from the fan at each endpoint. [The endpoint lists](../radii/ends.json) and [the interval screener](../radii/screen.py) give the constants.

## 3. All 52 hull edges in a wider band

**Claim.** If the eight \(B\) products are at least .603 and the eight \(A\) products are at least .638, every edge of \(C\) is an edge of the actual convex hull.

Assume a projected hull triangulation omits an edge of \(C\). By [the unconditional result](../frame/README.md#1-a-weighted-comparison-at-the-end-of-a-crossing-hull-chord), it is a spoke of product \(p<.4498\), replaced by its unique opposite chord with \(.4268<q<.44\). The four sides have products between .523 and .7915. The spoke belongs to \(D_1\) or \(D_2\).

Let \(x_0,y_0\) be the Euclidean midpoints of the missing and replacing chords, and let \(X,Y\) be their respective half-differences. At the intersection of their radial projections,
\[
 y_0+dY=h(x_0+aX),\qquad h\ge1,\qquad |a|<|d|<.15147 .
\]
The bounds on the signed offsets are those of the unconditional calculation. We have \(x_0\perp X,\ y_0\perp Y\). Taking products first with \(x_0\) and then with \(Y\) gives
\[
 x_0\cdot y_0=h\frac{1+p}{2}-\frac{d^2}{h}\frac{1-q}{2}+ad\,X\cdot Y .
\]
The quantity \(4X\cdot Y\) is a signed sum of the four side products, two with each sign. Its absolute value is at most \(2(.7915-.523)\). The sum of all four side products is therefore
\[
 4x_0\cdot y_0 >
 2.88-2(.15147)^2(1-.4268)-2(.15147)^2(.7915-.523)>2.84.
\]

[wheels.py](wheels.py) takes every possibility in the [63-row omission list](../frame/atlas.json) and imposes the two orbit floors, the individual product bounds just derived and the bound on the opposite pair. Group the transported boxes by case, image of the spoke and original orbit. In case 8, slot 204 keep the six original rows separate. On each coordinatewise hull add a nonnegative multiple of \(2.84-\sum_{\rm sides}t_f\) to the lower comparison. [Fifteen strict comparisons](wheels.xz) cover all 204 placements left by the cuts. The [log](wheels.log) gives the margins.

For these comparisons and those in Section 1 of [the recovery proof](RECOVERY.md), the [integer modification](priced.py) checks its source digest before adding the affine terms. It keeps the original fixed-point units. The constant uses a wide accumulator. The linear part is included in the radial coefficient size test and all interpolation errors. Each added coefficient, including the constant, is bounded in absolute value by \(2^{24}\) in stored units. The directed tables are the earlier hash-checked ones. Each test is applied to an enlarged box, and the added term need be nonpositive only under the contradiction hypothesis.

Consequently no projected hull triangulation can omit an edge of \(C\). A diagonal inside a flat facet could be avoided by a different triangulation of that facet. This proves the claim for genuine edges. The unconditional [hull list](../frame/atlas.json) allows at most six triangulated hull graph types when \(C\) is intact.

## 4. Two remaining events

For a noncongruent global minimizer let
\[
  \theta=\max_{f\in A\cup B}\frac{M_f-t_f}{w_f},\qquad
  (M_B,M_A)=(.619,.648),\quad (w_B,w_A)=(.008,.005).
\]
Choose a maximizing edge and relabel as in the [earlier argument](../core/README.md#2-a-smaller-exterior). Then \(\theta>0\). Retain \(t_f\ge M_f+(w_f/w_e)(t_e-M_e)\) on all 16 spokes.

| Branch and pivot | Near, \(0<\theta\le1\) | Middle, \(1<\theta\le2\) | Outer, \(\theta>2\) |
|---|---|---|---|
| 0, \(t_{8,14}\) | [.611, .619) | [.603, .611) | [.44, .603) |
| 1, \(t_{3,12}\) | [.643, .648) | [.638, .643) | [.44, .638) |

Every near or middle event has all 52 hull edges. On either near event a counterexample must have a \(D_1\) product below .559. If all four \(D_1\) products are at least .550, it must also have a \(D_2\) product below .580. The [signed inequalities](../radii/README.md) apply simultaneously. The outer event retains the unconditional hull result.

Each branch has 464 transported rows. In this order there are 396 distinct pairs of selected triangulation and contact graph, with 123 strings on the ten variable slots. All 464 coordinatewise projections are still nonempty even after the indicated cuts on the pivot within each band. This count does not test all the simultaneous restrictions. [live.json](live.json) and [front.py](front.py) preserve the exact disjunction. Both events remain open, including the exterior part of the assignment containing the proposed optimum.

The energy interval remains
\[
       167.6300139608<E_{\min}<167.641622399270442 .
\]
The [previous lower-bound calculation](../core/README.md#5-optional-quantitative-improvement) still has its weakest position in case 8, index 27, which is among the survivors. Independent review of the geometric and arithmetic arguments and of the earlier enumeration is still necessary.
