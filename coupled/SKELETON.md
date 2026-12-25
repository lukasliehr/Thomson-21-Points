# A common plane graph with 51 edges

We work with the [surviving representatives](live.json). For each of them \(T\) is the selected triangulation, \(G\) is the graph of products at least .44, and \(R\) is the plane graph obtained by removing both diagonals in every crossing. Use the original zero-based indices for cases, representatives and [map codes](../continuum/maps.json). All claims in this file concern necessary conditions. Even if a graph is still in the list, no realization as a minimizer is asserted.

## Six quadrilaterals suffice for the whole list

Let \(T_8\) have the reference numbering of [the three-family chart](../continuum/remaining.json). Form \(H\) by deleting the six pairs in the middle column of the following table. They are edges of \(T_8\). The other column gives the pair of vertices opposite that edge in its two incident triangles.

| Position | First diagonal | Second diagonal |
|---|---|---|
| 1 | 1–5 | 0–2 |
| 2 | 1–14 | 9–18 |
| 3 | 6–7 | 10–17 |
| 4 | 6–20 | 8–17 |
| 5 | 7–16 | 11–17 |
| 6 | 13–16 | 11–19 |

**Theorem.** Every remaining representative admits a labelling in which \(H\subseteq R\subseteq G\), and also \(H\subseteq R\subseteq T\). The graph \(H\) is 4-connected. Its 26 triangular faces are faces of every relabelled \(T\), with consistent spherical orientations after one global choice of handedness. Its other six faces are the quadrilaterals in the table.

In these labels the only possible contacts outside \(H\) are the six first diagonals and the first four second diagonals. Thus exactly 51 pair slots are common contacts and just ten others are needed as possible contacts. In the last two quadrilaterals \(T\) always uses the first diagonal. The geometric statement concerns the embedding by short great-circle arcs. The quadrilaterals need not be convex.

**Verification.** [skeleton.py](skeleton.py) checks the finite witnesses in [skeleton-input.json](skeleton-input.json). For each code \(k\) the proposed permutation sends a vertex of \(H\) to its label in the stored map. Compose with that map's verified member permutation to obtain a permutation \(P\) into the original graph6 record. Recompute \(R,G\) from the exact assignment and compare every pair of all three graphs directly in this order. Check connectivity of \(H\) after deleting every subset of at most three vertices.

The six deleted edges do not share incident triangles, as each has all four rim edges in \(H\). On each representative check that \(T\) is exactly \(H\) with one diagonal per quadrilateral and that only the permitted contact slots occur. Every 3-cycle in \(T\) bounds a triangle, by the earlier completion theorem. The 26 common triples and the two triples on each selected diagonal therefore account for all 38 faces. Deleting the diagonals joins the two faces on each of them to give the indicated disks. The [orientation traversal](../continuum/export.py) checks that the signed face orders agree on the entire collection of 26 triangles. This argument uses the embedding of the actual selected \(T\), with no geometric assumption about flipping an arc in an unmarked quadrilateral.

The [complete record](skeleton.json) gives `edges`, `extra`, `faces`, `choices` and the reconstruction order. Each of the 88 entries of `domains` has a map `to_record` equal to \(P\). The intervals in that row are in **51-edge chart order**, with the usual 210 lexicographic unordered pairs. A bit of `word` is zero for the first diagonal in its row and one for the second. The contact string has two bits per row in the same order. No contact gives `00`, one contact gives `10` or `01`, and a crossing gives `11`. The 88 entries use ten triangulation words, 26 edge lists for \(R\) and 39 for \(G\). A word is an encoding of a labelled triangulation, so the ten words do not introduce additional isomorphism classes beyond 3, 7 and 8.

To transfer the intervals from the separate 49-edge labelling, find a permutation carrying the original changes to the chosen 49-edge changes and preserving the full input box. If the permutation on pair slots is \(g\), the interval for \(ab\) is read at the 49-edge position corresponding to \(g(\{P(a),P(b)\})\). Thus the interval refinements and the new contact assignment refer to the same tuple. The family results are invariant under these verified relabellings. The tuple itself need have no nontrivial symmetries.

## A sharp finite obstruction to 52 common contacts

A common graph with 52 edges cannot be embedded even as an abstract subgraph of **all contact graphs in the current list**. Four surviving unmarked codes suffice to see this. In all four, \(R=G\). Add isolated vertices to the putative subgraph if necessary so that its embeddings can be taken to be permutations on 21 vertices.

1. Code 147 has 54 edges. After relabelling, a common 52-edge graph must be obtained by deleting two edges from this list. There are exactly 1,431 choices.
2. Test inclusion in code 14 by a fresh vertex permutation. This leaves 57 choices.
3. Inclusion in code 41 leaves six. Inclusion in code 52 leaves zero.

The function `carries` assigns distinct images to the vertices in a fixed order. An image must have at least the source degree and at least as many neighbors of degree at least \(d\), for each of \(d=5,6\). These necessary conditions hold for any injection preserving edges. Intersect the possible set with the neighbors of all assigned adjacent vertices, remove the used images and recurse over **every** remaining image. There is no restriction on images of nonedges. A common graph with more edges would contain a common graph with 52 edges. The positive witnesses and this obstruction together give the exact maximum 51 for the current list. Removing more hypotheses can change that maximum.

## Recovering the tuple

The 19 oriented faces in `reconstruction` first fix one triangle, then attach each new point along an edge whose product was already supplied. The face triples all belong to the common 26. The 39 inputs are distinct members of \(H\), so every input is at least .44. This remains true for unmarked holes and both crossing diagonals elsewhere in the graph.

For unit vectors \(x_i,x_j\) already reconstructed, use \(a=t_{ij}\), \(b=t_{ik}\), \(c=t_{jk}\), in the oriented order specified in the file. The next unit vector is
\[
 x_k=\frac{(b-ac)x_i+(c-ab)x_j+\sqrt{1+2abc-a^2-b^2-c^2}\,(x_i\times x_j)}{1-a^2}.
\]
The lower bound on face determinant and the handedness fix the sign. Starting with \(x_i=(1,0,0)\), \(x_j=(a,\sqrt{1-a^2},0)\) shows that the 39 products determine a true configuration up to an orthogonal transformation. The remaining contact and noncontact intervals still have to be checked. As a control, the verifier uses Arb to recover all 210 products of the candidate trial, exchange table and second table with error below \(10^{-95}\). See [the replay](skeleton.log). The older path-length radii for a different list of 39 products cannot be applied directly to these inputs.

## Applying the 24-product stopping tests

The labels in this chart can move an edge outside the old coordinatewise envelope. [entry.py](entry.py) verifies the hypotheses of [both certificates](../stability/README.md) in this new chart. On each row, intersect with the required lower bounds, or test whether the specified half-widths are possible. A contradiction at one required product makes that implication vacuous. Otherwise the entire remaining pair box is checked against the exact coefficient archive. In the uniform test the containment for each of the 24 constrained pairs follows from the [uniform checker](../stability/verify.py). The other 186 intervals are tested directly. For both tests [50 rows pass by inclusion and 38 by impossibility](entry.log). This does **not** eliminate the 38 exterior cases.

The aggregate and 52-product sufficient tests already allow the whole product cap on the other pairs. When applying the 39 extremal branches of the separate family cover, use its own labels or transport every interval and every inequality together.

## Alternative fixed family labels

[palette.py](palette.py) keeps the three original labelled triangulations and uses only their box-preserving automorphisms to choose the contact representative. Let \(C\) be the 52-edge graph of the exchange comparison. For each permissible image of each assignment, store the symmetric difference \(C\triangle G\) as a mask. Combine masks by union, one assignment at a time, discarding strict supersets. This is safe because taking union with any further mask preserves inclusion. Finally select a common mask and explicit images contained in it. The permutations and contact bits are verified independently. The [selected labels](labels.json) give 49 common contacts and 11 variable pairs. These choices preserve the earlier two-bit description of \(T\) and the [family branch tests](../stability/branches.json).

The alternative reconstruction also needs 39 actual contacts. The last point, 17, uses the already reconstructed base \(7,6\) whose product need not be a contact. Its two new inputs are contacts. [residual.py](residual.py) checks the contact status on every slot, refines the marked quadrilaterals with the [power bounds](../prune/RIM.md), and exports [the 88 domains](domains.json). Its optional extremal restriction takes an edge minimizing \(t_e-L_e\) in the combined floor test. The tests on a fixed representative keep every possible minimizing edge, since only a subgroup may preserve the chosen assignment.
