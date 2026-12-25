# Further exact-contact exclusions

The input is [the 390 representatives](../continuum/open_patterns.json) from the [three-family reduction](../CONTINUOUS.md). Keep the original zero-based indices throughout. The hypotheses here include all earlier geometry and energy bounds, in particular the choice of diagonal in the selected triangulation. No symmetry of the unknown points is assumed.

## Results

The [archived trees](excluded.xz) supplement the earlier [exact-contact trees](../continuum/CONTACTS.md). The [replay](replay.log) and [list of remaining indices](remaining.json) refer to this archive alone. The coverage of other archives must be combined by taking a union of the proved pairs of indices before counting survivors.

| Completion | Input representatives | Exclusions | Remaining representatives | Remaining labelled assignments |
|---|---:|---:|---:|---:|
| 3 | 214 | 74 | 140 | 274 |
| 7 | 83 | 29 | 54 | 96 |
| 8 | 93 | 40 | 53 | 167 |
| Total | 390 | 143 | 247 | 537 |

The remaining labelled assignments use at most 101 plane graphs and 115 pairs of plane and contact graphs. These are counts of possibilities under necessary conditions. No existence of a realization or global optimum is asserted on a surviving branch.

The archive contains 3,371 energy comparisons, 1,958 on the standard grid and 1,413 on the finer grid. On Worldstream with five workers, the contact comparison took 371.92 seconds and the full command took 374.99 seconds, including the finite and power checks. These timings assume the shared tables are already built and exclude numerical discovery. The longest path has 18 product cuts. Across the 143 excluded representatives, 67 have two weak links and one mark, 26 have three weak links and one mark, 22 have one weak link and one mark, and 5 have just one mark. Two marks occur in 14 exclusions with a weak link and 6 without. The remaining three exclusions have no marks.

## Consequences for a possible minimum

Use \(T\) for the selected triangulation. The actual contact graph \(G\) has an edge at product at least .44. The plane graph \(R\) is obtained from \(G\) by erasing both diagonals in each crossing. The integers \(W,M\) count weak links and marked links respectively, so \(R\) has \(W+M\) quadrilateral faces and \(G\) has \(57-W+M\) edges.

* Both graphs have at most two vertices of degree four. If there is a crossing, **all contact degrees are five or six**, and \(R\) has one or two degree-four vertices. All of these belong to marked quadrilaterals. Every unmarked quadrilateral then has four vertices of degree five in \(G\).
* Every vertex of \(R\) meets at most two quadrilaterals, and every degree-six vertex of \(R\) is surrounded by triangles. In the presence of a crossing, either all quadrilaterals are vertex-disjoint, or exactly one pair meets along a rim edge. In the latter case the endpoints are exactly the two degree-four vertices of \(R\). Consequently, whenever there is a crossing, every choice of one diagonal per quadrilateral leaves at most one vertex of degree four. A diagonal in either of the two faces sharing the edge necessarily meets one of its endpoints.
* There are at most four quadrilateral faces. Four are possible only with no crossings. The only two former five-change representatives, 3/212 and 3/213, are excluded. In particular \(G\) has at least 53 edges.
* With three quadrilaterals and a crossing, two quadrilaterals share the edge joining the two degree-four vertices of \(R\). The other is an unmarked quadrilateral on four separate degree-five vertices. There are no contacts between the four vertices of this third quadrilateral and the six vertices in the other two. Only **one plane graph** occurs in the list. Its two possible contact graphs are given by indices 145 and 146 in [maps.json](../continuum/maps.json).
* With two crossings the marked quadrilaterals share one rim edge. Their six vertices have degree six in \(G\). The shared endpoints are the two degree-four vertices of \(R\), and the other four have degree five in \(R\). Only map codes 92, 96 and 145 are needed.
* The previous bound \(W+2M\le5\) can still attain five in the list. Equality forces \(W=1,M=2\) and the single pair of graph lists at index 145. The six remaining representatives in this class have indices 123 and 155 in case 3, 57 in case 7, and 70, 71 and 72 in case 8. These deductions do not assert that this type has a minimizing realization.

The [power comparison](RIM.md) proves that each marked rim side exceeds .4649. With two marked quadrilaterals all rim products exceed .4695 and the shared rim product exceeds .5636. It gives sharper diagonal caps and a joint inequality for the two marks. These estimates are independent of the energy trees. The tighter bounds were not used to verify those trees.

## Verification

Run the earlier [incremental replay](../continuum/replay.sh) first. It builds and checks both scalar kernels and both table resolutions. From the repository root in the same Worldstream scratch directory, with the project Python environment active, run

```bash
WORKERS=5 python3 -B prune/verify.py
```

The [verifier](verify.py) reconstructs the family intervals from [remaining.json in the continuum folder](../continuum/remaining.json). Every row of the XZ-compressed JSON list contains the case, original representative index, set of changed pair slots, graph6 record without its final newline, digest of the family box and a complete tree. It checks the graph bytes and matches the exact list of changes. Slots are in the individual record's lexicographic order of unordered pairs. The digest covers all 210 pairs of signed little-endian 32-bit endpoints. No candidate-dependent label choices are made in replay.

Start each tree by calling [contacts.exact](../continuum/contacts.py) on the precise set of changes. Every contact is at least .44 and all other products are strictly below .44. Apply the common-contact and geometric restrictions to the resulting box. The [tree checker](../continuum/branches.py) then replays all cuts from that root, using the [interval and arithmetic proof](../continuum/PROOF.md). At a cut \((t,v)\), a product below \(v/10^6\) goes left, and equality goes right. Any relabelling at a split must preserve the whole current box, which also preserves the exact threshold assignment. Each terminal comparison requires a strictly positive integer lower bound for a positive multiple of \(E-167.6416224\), or an empty-domain certificate. The numerical fit and its stopping decisions play no part in this test.

[profile_after.py](profile_after.py) regenerates all images of every representative by verified permutations preserving the family box. The orbits are disjoint and their sizes sum to the original labelled counts. An exclusion removes precisely the corresponding orbit. For every remaining image, toggle the changed edge set in \(T\) to get \(G\). Remove the two crossing diagonals to get \(R\), using the unique permitted retained partner of each omitted contact. Degrees, link counts and incidences are checked directly. Each quadrilateral consists of a link's endpoints and the two opposite vertices from the incident triangles. Full edge lists of both \(R\) and \(G\) are compared after applying the permutation from the earlier map file. A grouping by these lists supplies an upper bound on the number of types, without any need to prove distinctness.

For combination with another verified archive, initialize `kernel.init()` and `kernel.init_fine()` once. The function `prune.verify.verify()` returns a set of original `(case, index)` pairs. Pass the union to `prune.profile_after.profile` for the combined count. In the exported JSON, `surviving_indices` is keyed by the original case number. Each row of `counts` gives \(W,M,n_4(R),n_4(G)\) and the number of labelled assignments.

### Additional check on a union of archives

Call `prune.profile_after.check_union(excluded)` after taking the union with the independently verified exclusions of the other unmarked cases. This optional function regenerates every labelled assignment in the remaining orbits and checks
\[
  \deg_R(i) + \#\{\text{quadrilateral faces incident to }i\} \le 6
\]
at all 21 vertices. The extra exclusions are necessary, since the archive here alone leaves eight unmarked representatives violating this inequality. With the union check, any choice of one diagonal per quadrilateral gives a graph of maximum degree at most six. Indeed the number of incident edges added at each vertex is at most the number of its incident quadrilaterals. No claim about supporting planes or the geodesic realization of such a new selection is needed.

## Numerical discovery

The [optional search code](search/README.md) used the [earlier proposal engine](../continuum/search/README.md) with the degree and link-budget prices switched off when all contact decisions were fixed. A separate diagnostic identified a discrepancy in the old numerical reporting function. A computed endpoint of .44 could round slightly high and attract an unwanted mark price in the displayed score. On 3/212, correcting just the cutoff test in that function changed a sampled value from about −.00763 to +.00120. The resulting integer bound using the fine table is about +.000227 after undoing the scale. The scalar comparison uses exact integer tags on both copies of .44, independently of this diagnostic.

For 3/213, fifteen out of sixteen initial branches were recovered from earlier scratch proposals. A further fit supplied the remaining branch. All 28 leaves were checked from the actual root. Other searches tried cuts near .50 or .535 on selected products outside the changed set, then additional refinements chosen from the constrained trial shape. The discovery runs depended on intermediate numerical arrays. The verifier uses only the stored integer witnesses and established inputs.
