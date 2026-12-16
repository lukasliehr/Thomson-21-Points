# Thomson N=21 reduced to 25 completion families

**16 December 2026.** The higher-degree census has now been run in full. Subject to the stated mathematical arguments and the plantri 5.8 enumeration, every global minimizer has a completion among [25 explicit graphs](advance/compact/open.g6). All 25 admit one common 39-coordinate description. The proof also rules out a pentagonal hole anywhere in the contact map. The remaining problem is continuous. Global optimality and uniqueness of the proposed solution are open.

[Proof replay instructions](advance/README.md) · [25 domains](advance/final/frontier.json) · [common coordinates](advance/final/chart.json) · [timings](advance/logs/times.tsv)

## The reduction theorem

For 21 distinct unit vectors set \(t_{ij}=x_i\cdot x_j\) and \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\). An [integer trial calculation](advance/competitor.log) gives a strict upper bound of 167.6416224 for the global minimum. Form the contact graph \(G\) at \(t_{ij}\ge .44\). For a global minimizer use the [proved completion](cover/COMPLETION.md) \(T\), which retains the larger-product diagonal of each crossed quadrilateral and triangulates unmarked holes by supporting triangles. This particular choice matters.

After relabelling, the following properties hold simultaneously.

1. The selected \(T\) has maximum degree six, or exactly one vertex of degree seven and no vertex of higher degree. There are **22 and 3** possible graphs respectively. The actual contact graph may be different.
2. Deleting the paired diagonals of crossed quadrilaterals gives a plane map with only triangles and quadrilaterals. All insertions that reconstruct \(T\) from this plane map form a **matching in the face dual**. The previously allowed exceptional two-link path is excluded.
3. For each of the 25 records, [allowed.json](advance/change/allowed.json) lists possible weak and marked links. A weak link \(e\) means deleting the corresponding edge of \(T\) in \(G\). A marked link means adding its opposite pair \(e^*\) in \(G\). There are at most seven selected links, at most five marks, and the number of weak links plus twice the number of marks is at most ten. No two marks can add the same pair.
4. A single set of labels per record yields a common graph with 49 edges and 22 triangular faces. All remaining edges of \(T\) are choices of one diagonal in each of **eight fixed quadrilaterals**. The [25 words](advance/final/chart.json) specify the choices. Each differs from the candidate's word in at most four bits. Alternatively, only two templates, records 14 and 30 of the earlier list, suffice with at most two flips per record.
5. The same 39 dot products reconstruct every configuration up to an orthogonal transformation. The remaining products, including ten more shared edges, are constraints on those variables. [The derivation](advance/final/README.md) verifies a common orientation and a seven-layer placement order. No independent sign choices at the 18 further vertices are needed.

The labels in the first common graph and the two-template representation can differ. The intersection above is an intersection of triangulation edge sets. It does not assert 49 forced contacts. The candidate is at zero-based index 8 in the new list, corresponding to record 14 of the old list.

## Complete accounting

| Stage | Maximum degree eight or at least two sevens | Maximum degree six or exactly one seven |
|---|---:|---:|
| Initial census | 36,337,100 | 19,511 |
| Degree and face table | 516,288 | deferred |
| Common neighbors and shared edge lengths | 237,444 | 19,430 |
| Short 24-node comparison | 4,751 | 2,275 |
| First 36-node comparison | 623 | 838 |
| Longer 36-node comparison | 205 | 409 |
| 60-node and 96-node refinements | 79 | passed directly to stored witnesses |
| Scalar verification of stored witnesses | **0** | **25** |

That is **36,356,586 excluded completion families** out of 36,356,611. All of these exclusions allow every admissible underlying contact assignment. There is no addition of the old exact-contact counts or of overlapping sample counts. The earlier conditional calculation on \(G=T\) left nine records. All nine occur in this final list. Their previous exclusions of other *exact* graphs remain useful for the branch with no changes.

[Regenerated partitions](advance/degrees/ledger.json) · [byte-level transitions](advance/logs/streams.log) · [scalar certificates and logic](advance/logs/cert.log)

## What made the difference

The first comparison turns the repeated optimization over millions of graphs into **one universal inequality**. Ten scalar Legendre coefficients, five degree-dependent angle weights and two nonnegative prices give a lower bound with one constant, five vertex costs and 35 face costs. It uses the spherical angle sum around every vertex and the supporting-plane inequality on each weak edge. The generator can apply this bound by integer additions. It eliminates 35,820,812 families before any individual fit.

The common part of the three angular coefficients on a face incurs zero interpolation loss. The sum of the three angles is separately concave throughout the relevant cube. The [proof](advance/degrees/PROOF.md) gives the derivatives and directed arithmetic. This also improves the later labelled comparisons. For shared edge lengths, partition each product range into 20 bins, add and subtract equal prices on the two faces, and minimize again. Three such updates remove 276,195 further cases after the common-neighbor test.

The [short labelled fits](advance/middle/README.md) start near an optimized shared inequality. A more expensive calculation is used only on survivors. For the last groups, the [stored factors](advance/compact/README.md) combine harmonic squares, hinge comparisons, signed prices at individual nodes and forced decisions. Every retained exclusion was checked against the actual integer inequality. A floating optimum or a solver's success flag cannot close a family.

## Why pentagons disappear

The remaining 25 labelled triangulations have 1,425 edge positions. Their automorphisms reduce these to 919 positions to test. Two rounds force **951 strong positions** across the original 25 records. A separate set of tests forbids **878 marked positions**. Only 474 possible weak positions and 547 possible marked positions remain.

A pentagonal hole would give two adjacent weak diagonals sharing a middle triangle. Just 158 such pairs remain up to graph automorphisms. Direct witnesses exclude 126, another 28 fall to conditional refinement, and six more integer vectors settle the last four. The [proof](advance/change/README.md) explains why one can forbid certain omitted diagonals in the last step. The proof of the earlier 25-family reduction still allows the pentagon. There is no circular dependence.

The optional [matching count](advance/change/count.log) decreases from 84,811,673,991 possible labelled assignments before the per-edge tests to 2,137,407,841 after them. The [contact-degree constraints](advance/change/degreecount.log) give the smaller upper bound of 1,516,285,857. These are counts in relaxations, with no assertion of geometric realizability. The next comparison can continue to bound whole classes of assignments together.

## Measured Worldstream cost

All compilation ran on Worldstream. The [stage timings](advance/logs/times.tsv) are measurements of actual runs, including the complete generator and all the integer verification stages. The higher-degree fit and all five of its output streams were reproduced on a second build. The new comparison does not require the earlier sample extrapolation.

| Replayed stage | Wall time |
|---|---:|
| Global structural premises | 7 min 10 s |
| Common tables and complete generator census | 2 min 3 s |
| Fitting kernels and additional tables | 22 s |
| Low-degree regeneration and short fits | 3 min 59 s |
| Higher-degree short fits and refinements | 13 min 12 s |
| Scalar certificates, edge and pentagon implications | 5 min 42 s |
| **Sum before rounding** | **32 min 27 s** |

The stages were timed separately with different numbers of workers on the shared machine. Their sum is 1,946.943 wall seconds and about 2.15 CPU-hours. It excludes numerical discovery, optional counts, packaging, the small chart export and the unresolved continuous proof. It is not a measurement of a complete proof of the Thomson conjecture. The older 9.4–21.9 hour range was a projection for a different algorithm.

## The remaining proof obligation

Every remaining competitor can now be put into **one chart**, and the diagonal information is a union of 25 short words. The graph status is known only after imposing the remaining inequalities. Neither the common chart nor the flip count proves that the points are metrically close to the candidate.

I would keep one interval search over the shared faces. Propagate the ten remaining shared edge constraints and the force equations, and keep a bit mask of the 25 words still compatible with a box. A word can be dropped when a required edge leaves its interval, an opposite-pair condition fails or no compatible matching remains. Apply the sharper \(H=0\) ranges in [the frontier](advance/final/frontier.json), including the singleton common-neighbor bound .388. Use the actual word for every face-dependent inequality. The common chart allows reconstruction and shared feasibility checks to be reused before making any split by graph.

The existing local comparisons supply sufficient terminal tests, including the two-copy Gram radius .4595 and the uniform product box of half-width .12 about the central exchange table. Transport their labels before using them. The branch containing the candidate requires entry to a local minimum theorem. On every other branch one needs a strict energy exclusion, a contradiction to necessary conditions, or a valid local exclusion. The time needed for those last 25 domains is still unmeasured.
