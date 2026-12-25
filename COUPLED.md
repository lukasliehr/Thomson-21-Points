# The intermediate 88-representative checkpoint

[The subsequent reduction](joint/README.md) removes 25 more representatives and gives 54 common contacts.

**16 December 2026. Global optimality remains open.** This is a computer-assisted reduction from the [three-family checkpoint](CONTINUOUS.md). It retains the earlier geometric arguments and plantri 5.8 enumeration as premises. A global minimizer must satisfy one of **88 exact-contact hypotheses** up to verified relabellings. All 88 can be described on a single 4-connected plane graph with six quadrilateral faces.

For unit vectors \(x_i\) write \(t_{ij}=x_i\cdot x_j\), \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\). The [isolated stationary solution](local/PROOF.md) is denoted by \(X_*\), the [normalized trial](local/reference.txt) by \(P\), and the [normalized exchange table](bridge/saddle.txt) by \(Z\). Retain \(U=167.6416224\) for the comparison threshold.

## Global energy interval

\[
 \boxed{167.6280225723 < E_{\min} < 167.641622399270442.}
\]

The upper endpoint is the [earlier trial evaluation](advance/competitor.log). The new lower endpoint follows from 3,745 signed leaf comparisons on the exact complement of the exclusions. The interval width is less than .013600, down from .021492. The lower bound has increased by .0078912355. This reduces the previous gap by about 36.7%. The candidate energy starts with \(167.64162239927044100739158934228963\ldots\).

| Original case | Incoming representatives | Excluded | Left | Labelled left | Signed leaves | Strict lower endpoint | Weakest index |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 214 | 173 | 41 | 79 | 1,770 | 167.6280244213 | 79 |
| 7 | 83 | 63 | 20 | 34 | 377 | 167.6280263961 | 24 |
| 8 | 93 | 66 | 27 | 77 | 1,598 | 167.6280225723 | 2 |
| Total | 390 | 302 | 88 | 190 | 3,745 | 167.6280225723 | |

Each row's lower bound assumes that a global minimizer belongs to that row. The minimum over all three rows is a global lower bound because a minimizer exists and the earlier reduction covers all minimizers. The individual enclosures in [energy.json](coupled/energy.json) quantify the residual gap. Their ordering gives no evidence that one stationary point is energetically preferable to another.

## Contact graph theorem

Use \(G\) for the contact graph \(t_{ij}\ge.44\), \(R\) for the plane graph after erasing both diagonals in each crossing, and \(T\) for the [selected triangulation](cover/COMPLETION.md). A weak edge of \(T\) is absent from \(G\). A mark denotes an omitted contact crossing the retained partner. Write \(W,M\) for their counts. Earlier work left 887 labelled assignments in 390 orbits on the three triangulations. The [new list](coupled/live.json) restricts the 190 labelled possibilities to 88 representatives, 26 edge lists for \(R\) and 39 pairs \((R,G)\). The lists are upper bounds on possibilities.

1. **At most three quadrilaterals remain in \(R\).** Thus \(W+M\le3\), \(54\le|E(G)|=57-W+M\le59\) and \(M\le2\). Both graphs are 4-connected with degrees in \(\{4,5,6\}\) and at most two vertices of degree four.
2. **If two contacts cross, all degrees in \(G\) are five or six.** Then \(R\) has at least one vertex of degree four, and every such vertex belongs to a marked quadrilateral. The [new power bounds](prune/RIM.md) imply that every side of a crossed quadrilateral has product above .4649. With two crossings all such sides exceed .4695 and the shared side exceeds .5636.
3. **The quadrilaterals are vertex-disjoint unless \(R\) has two degree-four vertices.** In that case exactly two quadrilaterals meet, their intersection is a rim edge, and its endpoints are the two degree-four vertices. At every vertex the degree in \(R\) plus the number of incident quadrilaterals is at most six. For all 855 choices of diagonals across the labelled list, the resulting graph has maximum degree six and at most one vertex of degree four. These choices give at most eight triangulation edge lists up to relabelling. The calculation does not assume that an arbitrary flip is geometrically admissible.
4. **With three quadrilaterals, there is just one possible plane graph.** It is the common \(R\) of indices 145, 146 and 147 in [maps.json](continuum/maps.json). Two quadrilaterals share the edge described above. The third is unmarked and has four degree-five vertices. No contact joins those four to any of the six vertices in the other two. The three codes respectively give two, one and zero crossings. Among the 88 representatives they occur 6, 8 and 6 times. The inequality \(W+2M\le5\) can still attain five in this list, only for code 145.

[The incidence proof](prune/README.md), [all diagonal choices](coupled/completions.json), [graph checks](coupled/topology.py) and [the final map checks](coupled/residual.py) establish these assertions by recomputing the relevant graphs and verifying full adjacency, degrees and incidences. To see the last statement directly, \(W+2M=(W+M)+M\le3+2\). Equality requires both bounds tight.

## One common 51-edge graph

The [common graph theorem](coupled/SKELETON.md) gives a stronger simultaneous description. For every remaining assignment choose labels so that the same 51-edge graph \(H\) is contained in \(R\), hence in \(T\) and \(G\). This graph is 4-connected and has 26 triangular and six quadrilateral faces. The only possible other contacts are ten diagonals on those six quadrilaterals. Every point can be reconstructed from **39 actual contacts** along a tree of 19 common triangles. The full data and labellings are in [skeleton.json](coupled/skeleton.json). This reduces the geometric search to a single list of 39 input pairs, with ten labelled completion words across the original three families.

The number 51 is best possible for this finite list even if one asks only for a common abstract subgraph of \(G\). Any graph with 52 edges common to all surviving graphs would be obtained by deleting two edges from map 147. Of the 1,431 choices, 57 embed in map 14, six of those also embed in map 41, and none of those embed in map 52. This [obstruction](coupled/skeleton.log) is about the list. It does not assert that every member is realized. A later exclusion could make a larger common graph possible.

The separate [49-contact description](coupled/labels.json) keeps the original two-bit labelling of the three triangulations. It has 11 variable pairs. Its [domains](coupled/domains.json) and [helper](coupled/residual.py) are useful with the earlier comparisons. Never mix interval coordinates or split paths from different labellings without applying the given permutations.

## Entry and the unresolved exterior

The [new local certificates](stability/README.md) give two stopping tests involving only the 24 products on the six spokes at each of vertices 12 through 15 in the 52-edge graph of \(Z\). Put \(s_{ij}=Z_i\cdot Z_j\). The tests work in the three-family labels and also in the new 51-edge chart by [direct inclusion](coupled/entry.log).

* If \(|t_{ij}-s_{ij}|\le.020\) on all 24 products, then the Euclidean distance of the 210 unordered products from those of \(Z\) is below .355.
* Alternatively require just the lower bounds .587, .631, .641 and .662 on the [four groups](stability/README.md). Then that distance is below .524.

Both imply congruence to \(X_*\) for a global minimizer by the [exchange argument](extend21/README.md). Further tests use the maximum or sum of squared errors on the 52-edge graph. The one-sided tests give a [cover by 39 extremal branches](stability/branches.json) in the three original family labels, with 17, 14 and 8 representative edge choices. This cover is separate from the 39 inputs for Gram reconstruction. After fixing a particular contact assignment one has to transport its labels as well.

The exact candidate belongs to case 8, index 0. The remaining goal is to show that any noncongruent global minimizer outside the stopping regions is impossible, including in this case. Neither the finite graph list nor the local theorems alone show that. There is no estimate here for the cost of a complete proof.

## Proof methods and replay

The [coupled comparison](coupled/README.md) prices the exact identities that the angles about each vertex sum to \(2\pi\). Each face can transfer a signed quadratic in its three products and three corner angles. After identifying shared edges and eliminating one angle per vertex, a single 150-dimensional positive-definiteness test certifies the total sign. The implementation uses exact integer congruences and directed adaptive interpolation of the full face expression. The [crossing analysis](prune/RIM.md) instead controls the twelfth powers of the products on the rims, accounting for a shared side only once. The entry tests use labelled three-point inequalities with rational certificates, followed where needed by a rigidity estimate.

| Exclusion archive | Representatives | Verified comparisons |
|---|---:|---:|
| [Marked and extremal](prune/excluded.xz) | 143 | 3,371 |
| [Four weak edges](coupled/w4.xz) | 36 | 455 |
| [Other unmarked](coupled/exact.xz) | 93 | 1,322 |
| [Further subdivisions](coupled/last.xz) | 25 | 2,833 |
| [Final exclusions](coupled/extra.xz) | 5 | 1,217 |
| Total | 302 | 9,198 |

The [combined replay](coupled/combined.log) checks that the archives have disjoint IDs, reconstructs the surviving set, and checks all 3,745 signed leaves on that exact complement. It took 6 min 37 s with 11 workers using previously constructed, hash-checked tables. The [stability replay](stability/replay.log), [common graph check](coupled/skeleton.log) and [clean incremental replay](coupled/fresh.log) give the other execution records. These timings concern the present reduction. The reduction still requires independent review of the geometry, enumeration and numerical checkers.

Use a fresh Worldstream directory with assertions enabled and the configured project Python environment. The [handoff](HANDOFF.md) gives transfer commands. The [replay script](coupled/replay.sh) checks [the manifest](COUPLED.sha256) and the earlier [continuous manifest](CONTINUOUS.sha256).

| Command | Starting point |
|---|---|
| `WORKERS=14 bash coupled/replay.sh new` | Earlier three-family result and local theorems as inputs. Rebuild both resolutions of the directed tables. |
| `WORKERS=14 bash coupled/replay.sh cached` | Same inputs, reusing already constructed tables after hash checks. |
| `WORKERS=14 bash coupled/replay.sh previous` | Earlier 25-family reduction. Recheck the local and continuous stages, then the current proof. |
| `WORKERS=14 bash coupled/replay.sh all` | Include the older census and all subsequent stages. See [the census dependencies](advance/README.md). |

All proposal code is optional. [Search notes](coupled/SEARCH.md) explain the discovery models, the use of earlier Worldstream research on angular coupling, and restarting directly at a signed leaf. [Sources](SOURCES.md) and [the previous report](CONTINUOUS.md) document earlier dependencies.
