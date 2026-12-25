# Three quadrilaterals and four exterior tests

**16 December 2026. Global optimality is open.** Subject to the earlier geometric arguments, the plantri 5.8 enumeration and the computer-assisted comparisons, any global minimizer for 21 charges can be labelled so that it contains the same **54 uncrossed contacts**. Only six pairs can change their contact status, the two diagonals of each of three specified quadrilaterals. A noncongruent global minimizer would have to pass at least one of four explicit exterior tests after a further relabelling.

[Live indices](live.json) · [Common chart](chart.json) · [Exterior events](events.json) · [Energy endpoints](energy.json) · [Replay](extension.log) · [Next steps](../HANDOFF.md)

## Quantitative result

Write \(t_{ij}=x_i\cdot x_j\) for the products of unit vectors. Use the energy \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\) and comparison ceiling \(U=167.6416224\). The [trial](../local/reference.txt) is \(P\) after row normalization, and \(X_*\) is the [locally isolated stationary solution](../local/PROOF.md). The [exchange table](../bridge/saddle.txt) gives \(Z\) after row normalization.

The [signed proof](../coupled/README.md) and [trial calculation](../advance/competitor.log) give
\[
  \boxed{167.6280225723 < E_{\min} < 167.641622399270442.}
\]
The trial energy begins with \(167.64162239927044100739158934228963\ldots\). The gap between certified endpoints is below .013600. This improves the [previous 390-representative lower bound](../CONTINUOUS.md) by .0078912355, reducing its gap by about 36.7%. The [intermediate 88-representative proof](../COUPLED.md) already attains the new endpoint. The 25 exclusions here keep the same weakest leaf, case 8, index 2, path `1001110`.

| Case | Incoming representatives | Intermediate | Now | Labelled now | Signed leaves used | Strict lower endpoint |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 214 | 41 | 27 | 51 | 1,662 | 167.6280244213 |
| 7 | 83 | 20 | 12 | 18 | 342 | 167.6280263961 |
| 8 | 93 | 27 | 24 | 68 | 1,544 | 167.6280225723 |
| Total | 390 | 88 | 63 | 137 | 3,548 | 167.6280225723 |

The three case numbers refer to the [original 25 rows](../advance/compact/open.g6). Indices start at zero. Of the original 887 labelled possibilities, the two new stages together exclude 750. The remaining orbits use at most 13 plane graph lists \(R\) and 23 pairs \((R,G)\) under the [earlier adjacency comparisons](../continuum/maps.json). All of these counts describe possibilities under necessary conditions. No realization follows from survival.

## Excluding the exceptions

The input to this step is the exact complement of the [previous five exclusion archives](../COUPLED.md#proof-methods-and-replay). The [checker](finish.py) requires disjoint original representative IDs within this complement. It restores the family record, verifies the 210 initial endpoint pairs by digest, imposes all exact contact statuses, and checks every descendant by [the same covering and comparison rules](../coupled/README.md). Every nonempty leaf of a new exclusion needs a strictly positive lower bound on \(E-U\). No contact relabelling used later in this proof enters these comparisons.

| Additional archive | Exclusions | Leaf comparisons |
|---|---:|---:|
| [First group](batch1.xz) | 15 | 2,735 |
| [Second group](batch2.xz) | 9 | 2,753 |
| [Case 8, index 15](batch3.xz) | 1 | 919 |
| Total | 25 | 6,407 |

The two stages together remove 327 representatives by 15,605 strict comparisons. The earlier signed calculation verifies 3,745 leaves. Restrict its per-representative bounds to the 63 remaining IDs. Since a global minimizer exists and is covered, the least of these is a lower bound for every configuration. The case containing the candidate, 8/0, requires local entry or an equivalent equality argument.

The guiding search question was which assignments prevented a larger common graph. The [four-graph obstruction](../coupled/SKELETON.md#a-sharp-finite-obstruction-to-52-common-contacts) for the 88-representative list singled out useful targets. Removing 3/57 allows a 52-edge graph. The next targets 3/58 and 8/32 allow a 53-edge graph as well. The full set of 25 verified exclusions allows the graph below. The numerical priority and order of discovery play no part in the proof.

## The common plane graph

Use \(G\) for pairs at \(t\ge .44\), \(R\) for \(G\) with both diagonals erased at each crossing, and \(T\) for the [selected triangulation](../cover/COMPLETION.md). From the candidate's reference-labelled triangulation \(T_8\) delete the three first diagonals below to get \(H\). The second column of pairs gives the opposite vertices.

| Position | First diagonal | Second diagonal | Boundary in cyclic order |
|---|---|---|---|
| 1 | 1–5 | 0–2 | 0, 1, 2, 5 |
| 2 | 7–16 | 11–17 | 7, 11, 16, 17 |
| 3 | 16–20 | 17–19 | 16, 17, 20, 19 |

**Claim.** After a permutation, \(H\subseteq R\subseteq G\) and \(H\subseteq R\subseteq T\). The graph \(H\) is 4-connected with 32 common triangular faces and three quadrilateral faces. The second and third quadrilaterals share the edge 16–17. The only possible contacts outside \(H\) are the six diagonals in the table. The first quadrilateral never has both diagonals as contacts. The list still contains \(G=H\), so 54 is the largest possible number of common contacts for this list.

For each remaining \((j,i)\), [basis.json](basis.json) gives a proposed permutation from this chart to the original record. [geometry.py](geometry.py) verifies the permutation and reconstructs \(G\) by toggling the changed slots of \(T\). The [exact contact proof](../continuum/CONTACTS.md) gives the unique partner of every omitted contact. Erasing both crossing diagonals determines \(R\). Test both inclusions by the full edge sets. Test connectivity even after deleting any three or fewer vertices.

Each deleted edge has all four sides of its two incident triangles in \(H\). Thus the deletions join disjoint pairs of triangular faces along their common sides. For every relabelled \(T\) the checker verifies that it adds exactly one diagonal per quadrilateral, recovers all 38 faces, and checks agreement of the orientations on the 32 common triangles after one global choice of handedness. This proves the embedding statement for the actual geodesic triangulation. An arbitrary alternative diagonal need not furnish an admissible geometric completion.

The [chart](chart.json) has 63 rows in `domains`. The three bits in `word` select the first or second diagonal of \(T\), encoded by 0 or 1. The six bits in `contacts` give the two contact indicators in table order per quadrilateral. In a block `00` the selected edge is weak. In `11` the two diagonals cross and the selected one has the larger product, allowing a tie. A block `10` or `01` must give a single retained contact. The labelling here uses 17 distinct \(R\) edge lists and 33 distinct \(G\) edge lists. Allowing separate arbitrary isomorphisms gives the smaller counts above.

All eight abstract diagonal choices give one of the three known triangulation types. The [traversal checker](../coupled/topology.py) assigns vertex numbers from an ordered initial triangle by crossing each edge to the other incident triangle. It requires two common neighbors per edge and visits the entire graph. The sorted list of all edges after this labelling certifies any asserted match.

| Abstract choices | Case |
|---|---:|
| `000`, `100`, `111` | 8 |
| `001`, `010`, `101`, `110` | 3 |
| `011` | 7 |

Six words suffice for the stored rows. Independently the check of [663 diagonal selections](completions.json) across the 137 labelled assignments leaves just these three graph types. The [incidence restrictions](../COUPLED.md#contact-graph-theorem) and [crossing power inequalities](../prune/RIM.md) still apply. In particular any crossing forces all degrees in \(G\) to be five or six.

### Reconstruction and intervals

A tree of 19 common triangles starts with \(1,14,18\) and reaches all 21 points in six layers. Each new triangle has an already supplied base and determines one new point from two further products and the verified orientation. The [positive-root formula](../coupled/SKELETON.md#recovering-the-tuple) proves that the 39 inputs determine the entire tuple up to orthogonal maps. All inputs are genuine uncrossed contacts. The checker uses Arb to recover all 210 products of the three reference tables with error below \(10^{-95}\). The earlier width bounds for a different list of 39 inputs cannot simply be transferred to this one.

The intervals are half-open, in millionths, indexed by the 210 lexicographic unordered pairs of **this chart**. `to_record` sends chart indices into the original 25-case record. To obtain the intervals, the checker uses the previously selected 49-edge representative and the verified family permutation taking the original changes to it. It applies the same permutation to each record pair before looking up its interval. This transports the [refined crossing caps](../prune/RIM.md) as well as all contact decisions.

## From 63 representatives to four exterior tests

The essential difference afforded by the last exclusions is that **all 52 edges of the exchange graph are now uncrossed contacts simultaneously**. Write
\[
 C=\{ij:Z_i\cdot Z_j>.55\}=H\setminus\{(6,7),(6,20)\}.
\]
It has 28 triangular faces. Each of vertices 12, 13, 14 and 15 is incident to six of those triangles. Their 24 spokes form the set \(S\) of the [one-sided entry theorem](../stability/README.md). Every row's intervals satisfy the background hypotheses of that theorem and of the uniform .020 test, checked against the exact coefficient archives on all 210 pairs. In this labelling neither implication needs a vacuous case.

Let \(L_f\) be the one-sided floor for spoke \(f\). If a global minimizer is outside the congruence class of \(X_*\), the entry theorem implies that
\(\min_{f\in S}(t_f-L_f)<0\).
Choose an edge attaining this minimum. The eight checked automorphisms of \(C\) preserve \(S\) and the function \(L\). There are four orbits. Relabel the chosen edge to the listed representative \(e\).

| Branch | Edge \(e\) | Orbit size | Required product range |
|---|---|---:|---|
| 0 | 0–15 | 4 | \([.44,.587)\) |
| 1 | 8–14 | 8 | \([.44,.631)\) |
| 2 | 6–15 | 4 | \([.44,.641)\) |
| 3 | 3–12 | 8 | \([.44,.662)\) |

In each branch retain the **simultaneous** restrictions
\[
       t_f-t_e\ge L_f-L_e\quad(f\in S).
\]
Ties cause no problem since any minimizing edge can be chosen. The chart labelling is fixed before using the entry implication. The subsequent group action moves the entire tuple, along with every interval and graph edge. It does not require the unknown tuple itself to be symmetric. The group can move the two extra edges of \(H\). After rotating the distinguished spoke to a representative it is only \(C\) that is fixed in the displayed order.

[events.py](events.py) verifies the permutations, floor preservation, orbits and transport. [events.json](events.json) provides an invariant coordinatewise envelope over all transported rows. It retains 52 guaranteed contacts and permits only ten further pairs. On an individual branch raise the lower bound of \(t_f\) by intersecting with \(t_f\ge l_e+L_f-L_e\), and lower the strict upper endpoint of \(t_e\) using \(t_e<u_f+L_e-L_f\). These projections relax the simultaneous conditions. One may keep the full inequalities in a stronger search.

Exclusion on all four relaxed domains would suffice. Alternatively preserve the exact disjunction over the 63 rows and eight permutations inside each branch. **The four branches have not been excluded.** They specify the remaining mathematical obligation. The local proof and the graph reduction alone do not prove global optimality.

## Verification

Run `WORKERS=14 bash joint/replay.sh new` in a fresh Worldstream copy with the project environment. This checks the [88-representative stage](../coupled/fresh.log) from the earlier three-family result and then the [final extension](extension.log). The two stages were replayed in sequence in a clean copy. The `extension` mode alone assumes the first stage has already been checked and its two scalar kernels, adaptive kernel and tables are present. The modes `cached`, `previous` and `all` are described in [the handoff](../HANDOFF.md).

The numerical programs [options.py](options.py), [cascade.py](cascade.py) and [pack.py](pack.py) used the earlier [search models](../coupled/SEARCH.md). The live proof needs only the supplied archives and deterministic arithmetic checks. Independent review of the geometry, the plantri census and the comparison code remains necessary.
