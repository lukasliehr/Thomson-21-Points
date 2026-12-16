# A single reconstruction for 25 completed triangulations

The two files to use for the continuous search are [frontier.json](frontier.json) and [chart.json](chart.json). They describe necessary conditions. Inclusion in either file says nothing about whether a particular family is realizable. Indices start at zero.

## Family order and intervals

[frontier.py](frontier.py) starts from the [25 graph6 records](../compact/open.g6). Each row of the JSON gives the 57 edges in lexicographic order and the 38 sorted facial triples. The two faces at an edge are `incident_faces`, and the third vertices of these faces form its `opposite` pair. The sets `weak` and `marked` list **allowed** edge indices with each status. An unlisted weak choice forces a product of at least .44 on that edge. An unlisted marked choice forbids a crossing at that retained edge. To rule out an omitted contact one has to rule out all its possible retained partners.

The 210 closed pair intervals are in lexicographic order on unordered pairs \(i<j\), in millionths. Take the [common-neighbor conditions](../../push/structure/PROOF.md) with the newly proved \(H=0\), and intersect with the masks. For a nonedge with no possible common contact, even after allowing every listed promotion, use the .02 bound. For a nonedge \(uv\) with a nonempty common triangulation neighborhood \(C\), write \(l_{ij}\) for the lower product endpoint on a triangulation edge. Write \(h_{ij}=.7915\) for a triangulation edge, .5458 for a possible omitted contact, and .44 otherwise. Then
\[
 t_{uv}\ge
 \frac{\big(\sum_{a\in C}(l_{ua}+l_{va})\big)^2}
 {2\big(|C|+2\sum_{a<b\in C}h_{ab}\big)}-1.
\]
This is Cauchy–Schwarz against the sum of the common neighbors. It uses .44 for a forced edge and .299272 for other triangulation edges. The numerator before squaring is positive. Integer division rounds the result down.

The index of the candidate is 8. The normalized trial table is in the order of [reference.txt](../../local/reference.txt). If \(p\) is `reference_to_record`, set \(Y_{p(i)}=X_i\) to place the trial into its graph6 record. All pair intervals and all threshold comparisons are checked by integer inequalities. The `anchor`, `flips` and `anchor_to_record` fields give a separate two-template description, using graphs 14 and 30 from the [earlier list](../../hinges/after.g6).

## The common graph

For each family \(j\), the permutation \(p_j\) in [reach.json](reach.json) maps a common label to its position in that record. Thus the product with common indices \(u,v\) uses positions \(p_j(u),p_j(v)\) of row \(j\) of the frontier. All 25 permutations are checked directly. The common labels agree with the candidate record order. This labelling is independent of the two-template labelling.

The intersection of the edge sets has 49 edges and 22 triangular faces. The union has 65 edges. Relative to the candidate completion the other possibilities are precisely choices from the following eight pairs of diagonals.

| Bit | Candidate diagonal | Alternative diagonal |
|---:|---|---|
| 0 | 0, 4 | 3, 5 |
| 1 | 2, 7 | 1, 8 |
| 2 | 4, 12 | 5, 11 |
| 3 | 6, 7 | 1, 14 |
| 4 | 13, 18 | 12, 19 |
| 5 | 14, 15 | 7, 19 |
| 6 | 15, 16 | 8, 20 |
| 7 | 17, 18 | 11, 20 |

The [checker](chart.py) verifies the four shared sides of each quadrilateral and the exact reconstruction of each edge set. The eight deleted candidate diagonals consume sixteen distinct faces. The 25 words have Hamming weights zero, one, two, three and four with multiplicities 1, 5, 10, 7 and 2. Only the listed words are needed. Neither convexity of an arbitrary quadrilateral nor the validity of changing a diagonal on a fixed configuration is assumed here. Shared **triangulation** edges need not be shared **contacts**.

For each graph orient the 38 triples consistently, taking (0,1,2) positive. The program checks that each directed edge occurs exactly once and that the 22 shared faces have identical orientations in every graph. In a genuine geodesic realization all face orientations agree with the outward orientation, up to reversing all faces. A global reflection therefore gives the stated convention. There is no assumption of symmetry of the configuration.

## Why the same 39 products suffice

Start with the three pair products in the root triangle. Modulo orthogonal maps, take \(x_0=(1,0,0)\) and \(x_1=(t_{01},\sqrt{1-t_{01}^2},0)\). In an oriented face with two known vectors \(u,v\), let \(t=u\cdot v\) and prescribe the products \(p,q\) of the new vector with \(u,v\). The vector is forced to be
\[
 \frac{(p-tq)u+(q-tp)v+\sqrt{1+2tpq-t^2-p^2-q^2}\,(u\times v)}{1-t^2}.
\]
This follows by solving for its projection onto the span of \(u,v\) and taking the required normal component. Use the same formula for the third vertex of the root triangle. All 18 further vertices can be placed in seven successive layers, of sizes 2, 2, 3, 5, 3, 2, 1. This uses exactly \(3+2\cdot18=39\) input products. Every pair used is present in every graph. The ten remaining shared edge products, the other chords and all the angles are constraints on those same coordinates.

Every used face has its products in \([.299,.792]\), and its determinant is at least .031174872 by separate concavity and the eight corners. Also \(1-t^2\ge1-.792^2\). The true reconstruction never has a singular denominator or a vanishing normal. When evaluating a box in interval arithmetic one must intersect the already computed pair products with the known intervals, or subdivide if interval overestimation still prevents the evaluation. The formula provides a common domain for a search. It does not assert that every point of the input rectangle gives an admissible configuration.

[reconstruct.py](reconstruct.py) recovers the normalized trial configuration to within \(10^{-95}\) in every Gram entry by ball arithmetic and verifies the 22 shared orientations. [The combinatorial check](chart.log) and [the numerical check](reconstruct.log) are separate. A numerical optimizer was used to find the permutations. No optimality claim about the size of the common subgraph is needed.
