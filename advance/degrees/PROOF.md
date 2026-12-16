# A degree and face inequality for every completion

**Result.** With the hypotheses of the [completion theorem](../../cover/COMPLETION.md), 35,820,812 of 36,337,100 higher-degree triangulations are impossible by one scalar inequality using only the degrees of the three vertices of each face. An additional check on common neighbors and agreement of shared edge products reduces the remaining 516,288 to **237,444**. See [the full ledger](ledger.json) and [the fresh replay](replay.log). The two lower-degree groups are handled separately.

Write \(G\) for the actual graph at threshold .44, \(T\) for the selected geodesic completion, \(W\) for the number of inserted noncontacts and \(M\) for the number of marked pairs omitted from \(T\). We use \(W+M\le7\), 57 edges and 38 faces, vertex degrees 4 through 8, edge products in \([.299,.792]\), and the [nonedge cap](../../push/structure/PROOF.md) of .546. An edge of \(T\) is weak if its product is below .44. A nonedge of \(T\) is marked if its product is at least .44. Only the supporting construction in the completion theorem is required. All the inequalities are necessary conditions for a minimizer. No claim is made for an arbitrary triangulation on the same points.

## One witness for millions of graphs

Divide the entries of [opt54.json](opt54.json) by \(S=10^8\). Denote the ten nonnegative Legendre coefficients by \(z_l\), the angle weights by \(L_4,\ldots,L_8\), and the last two nonnegative numbers by \(p,q\) in the order `link`, `weak`. Define
\[
 R(t)=(2-2t)^{-1/2}-2\sum_{l=1}^{10}z_lP_l(t),\qquad
 m=\min\{\min_{[-1,.44]}R,\;p+\min_{[.44,.546]}R\}.
\]
The Legendre addition formula gives \(E\ge-21\sum_l z_l+\sum_{i<j}R(t_{ij})\). Give each weak edge or marked nonedge the price \(p\) and subtract \(7p\) globally. This can only decrease the right side. Both possible readings of the cutoff are included in taking minima.

For a face with degrees \(d_1,d_2,d_3\) let \(t_i\) be the product across from vertex \(i\). Put \(D=1+2t_1t_2t_3-\sum_i t_i^2\), and let \(\alpha_i\) be its spherical angle there. Write
\[
 B_d(t)=\tfrac12\sum_i\big(R(t_i)+p\mathbf1_{i\,\mathrm{weak}}\big)
   +\sum_i L_{d_i}\alpha_i
   +q\sum_{i\,\mathrm{weak}}\frac{t_j+t_k-1-t_i}{\sqrt D}.
\]
In the last sum the other two subscripts are \(j,k\). On a weak side the two corresponding terms, one from each incident face, have nonpositive sum by the [supporting-plane lemma](../../push/tail/README.md). Every weak face also has its three-by-three Gram matrix at least \(.806^2\mathbf1\mathbf1^T\), and all three sides cannot be weak. We impose those necessary conditions on the local minima. All comparison domains are closed, keeping distinct copies of .44 as needed.

The angle sums around vertices are \(2\pi\). Assigning half the residual of each edge to each face and using the single lower bound for all 153 nonedges gives
\[
 E-167.6416224\ \ge\
 -167.6416224-21\sum_l z_l-7p+153m
 -2\pi\sum_i L_{d_i} + \sum_{F\in T}\min B_{d(F)}.
\]
There are only \(\binom{7}{3}=35\) sorted triples of vertex degrees. The [directed integer table](price.json) stores a lower bound for the constant, five vertex costs and 35 face costs, all in units of \(10^{-8}\). Thus one pass over the rotation system, with 21 vertex additions and 38 face additions, suffices. [screen.c](screen.c) visits each face at its least vertex. Every face of a geodesic completion is a 3-cycle, and every 3-cycle of a 4-connected sphere triangulation bounds a face, so no additional embedding choice is needed. A strictly positive integer suffices to discard all underlying contact assignments.

The optional [search](fit.py) fitted a common inequality to average multiplicities in a sample. The fitting LP had more terms, many with coefficient numerically zero. Verification uses just the stated terms and the saved integers. Dropping terms is justified by verifying the resulting inequality from the start. Sample frequencies, LP tolerances and floating extrema have no role in the proof.

## A sign that improves interpolation

The sum \(A=\alpha_1+\alpha_2+\alpha_3\) is separately concave on the **whole** product cube in this calculation. Write \(a=t_1,b=t_2,c=t_3\). Direct differentiation gives
\[
 A_a=\frac{b+c-1-a}{(1+a)\sqrt D},\qquad
 A_{aa}=-\frac{b+c}{(1+a)^2\sqrt D}
   +\frac{(b+c-1-a)(a-bc)}{(1+a)D^{3/2}}.
\]
The determinant is positive by its eight corners and separate concavity. In the only case where the numerator of the second term is positive, \(0<s=bc-a<k=(1-b)(1-c)\). That numerator is \(s(k-s)\le k^2/4\), and
\[
 D=(1-b^2)(1-c^2)-s^2\ge 2(b+c)k.
\]
The inequality \((1+a)k<1<8(b+c)^2\) follows immediately from the rational endpoints. This proves \(A_{aa}<0\). The other coordinates are identical.

Subtract the smallest nonnegative common angle coefficient from the three coefficients and treat the common part by concavity, at **zero interpolation loss**. In the later signed comparisons use \(\max(0,\min_i L_i)\) as the common part. Only the remaining coefficients multiply the absolute derivative estimates. The nodal values themselves are unchanged. This works even when the minimizing corner varies from one cell to another.

## Directed arithmetic

[prices.py](prices.py) uses 128-bit Arb arithmetic for the radial residual. Nonedges use 4,096 intervals per cutoff state. For a node with incident step \(h\) and upper adjacent endpoint \(b\), take as an upper bound on the second derivative
\[
 3(2-2b)^{-5/2}
 +2\sum_l z_l\big(hP_l'''(1)-P_l''(t)\big).
\]
Here the third derivative at 1 is zero below degree three and otherwise \((l+3)!/(48(l-3)!)\). Its absolute maximum is attained at 1 by the positive Legendre expansion of derivatives. The positive part of this bound times \(h^2/8\) is charged at the node, rounding the deduction up and the residual down.

For each face use the 96-node [directed geometry](../../push/tail/tables.py), the [weak-edge correction](../../push/tail/extra.py), and the [shifted determinant constraint](../../push/fast/README.md). Their corresponding derivative proofs are in the [hinge comparison](../../hinges/PROOF.md) and [diagonal comparison](../../push/tail/README.md). To recall the key boundary step, the trilinear weights satisfy one extra linear inequality obtained from the shifted determinant, allowing the loss \((1-.806^2)\sum h_i^2/4\). It suffices to test nonnegative corners and the specified crossings between a negative and a positive corner. On a descending segment its good endpoint already supplies a lower bound. On an ascending segment use the fraction rounded down to sixteenth binary places and the difference shifted right by 16 before multiplying.

For \(P=2^{28}\) the integer face units are \(1/(2PS)\). Radial nodal magnitudes are below \(2P\), and geometry, angle error and extra entries have magnitude at most \(4P\). With the coefficient bounds checked in the program, the total at a node is bounded in absolute value by \((9+24+24+24)PS=81PS\). Twice this fits in signed 64 bits. The shifted product on a boundary segment is at most that difference. Rounding the minima down to the output units, rounding the constant and vertex terms down independently, and testing a strict sign preserve the lower bound. The graph code uses signed 64-bit totals with fewer than 64 summands of magnitude at most \(10^{11}\).

## Sharing edge lengths

The second table [cube.py](cube.py) retains more information from the *same* calculations. Group the fine intervals into six weak and fourteen strong bins, without crossing the duplicate endpoint. For a triple of bins save the minimum of all relevant lower corner costs and boundary costs. A boundary cost on a rising segment is assigned to its lower endpoint. For a cell intersecting the feasible set, that endpoint belongs to the cell, so each relevant cost is included. Each coarse bin includes both endpoints. A large value can be capped from above as this only weakens a lower bound. Permuting axes and taking the lesser of tied entries is safe. The least over the whole table must reproduce the 35 earlier face costs.

A counterexample has one common choice of bin on the two occurrences of every edge, including a consistent choice at a bin boundary. The following update is a finite-dimensional dual bound. For each edge and each bin add an integer to the first face and subtract it from the second. Every compatible total is invariant. Minimize each modified face separately, adding the constant and the vertex terms. A positive result is a contradiction.

[agree.cpp](agree.cpp) uses the forced-bin minima on the first and second incident faces minus their unrestricted minima, say \(r_0,r_1\). Increase the first charge for this bin by \(\operatorname{trunc}(.35(r_1-r_0))\), keeping the new charge in \([-10^8,10^8]\), and use its negative for the second. Three simultaneous updates are enough for the reported counts. No convergence argument is required. Face table entries lie in \([0,9\cdot10^8]\), so modified entries fit in signed 32 bits. Differences used for price updates, products and global sums use 64 bits. The preliminary common-neighbor test is precisely the [geometric bound](../../push/structure/PROOF.md) excluding five common neighbors or three isolated ones.

## Coverage

[replay.sh](replay.sh) rebuilds the two tables, checks their agreement and uses all 16 residues of the bundled plantri 5.8 archive. The two lower strata are counted and deferred before evaluating the first table. [census.py](census.py) checks raw and selected counts, output digests and complete subsequences. The new high-degree computation processes every eligible generator record. The plantri generation and residue partition remain part of the trusted computation.

| Step | Removed | Remaining |
|---|---:|---:|
| Initial high-degree population | | 36,337,100 |
| Degree and face table | 35,820,812 | 516,288 |
| Common-neighbor test | 2,649 | 513,639 |
| First edge price update | 254,602 | 259,037 |
| Second update | 18,201 | 240,836 |
| Third update | 3,392 | **237,444** |

The initial table uses no graph-specific numerical optimization. All charges in the second step are determined by integer operations on the tables. The same second step also accepts the 19,511-record low-degree stream as a separate input.
