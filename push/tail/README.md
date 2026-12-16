# Two inequalities for choosing the diagonal

Here is the most useful reduction in the later comparisons. It adds information about **which diagonal can be used** without separately enumerating quadrilaterals, pentagons or crossings. The input is the particular completion constructed in the [completion proof](../../cover/COMPLETION.md). Arbitrary ways of triangulating a hole need not have this property. Existence of one such completion for each minimizer suffices.

## Statement

Let the two faces on the edge \(uv\) have third vertices \(x,y\). Write
\[
 a=u\cdot v,\quad b_x=u\cdot x,\quad c_x=v\cdot x,\quad
 R_x=b_x+c_x-1-a,\quad
 D_x=1+2ab_xc_x-a^2-b_x^2-c_x^2
\]
and define the analogous quantities for \(y\). All face determinants are positive. As before, “weak” means an inserted noncontact diagonal with product below .44. The other edges are strong.

* For a weak edge,
  \[
       R_x/\sqrt{D_x}+R_y/\sqrt{D_y}\le0 .
  \]
* For a strong edge, if the pair \(xy\) is opposite just **one** triangulation edge,
  \[
       R_x+R_y\le0 .
  \]

In the [family comparison](../fast/README.md), add any nonnegative multiple of the first sum on the weak intervals and of the second sum on the strong intervals satisfying the uniqueness condition. The two coefficients can be different on each edge. Each face sees just the summand involving its own three products. The extra terms can therefore be used on all 57 edges at once, with exactly the same 38 three-dimensional minimizations. These multipliers are in addition to the signed redistributions, which cancel.

## Proof

A weak edge is inside a hole. Both incident faces come from the supporting construction there. Take the normal of the supporting plane of \(uvx\), scaled to have product one with the three vertices. The same normal has product at most one with \(y\), another corner of this hole. This uses the support against *all* its corners, which persists under the limiting argument for coplanar corners. It holds in a pentagon too.

Let \(n\) be perpendicular to \(u,v\) and oriented toward \(x\). The heights of \(x,y\) are \(z_x=\sqrt{D_x/(1-a^2)}\) and \(-z_y=-\sqrt{D_y/(1-a^2)}\) because the faces lie on opposite sides. The normal just described is
\[
 \frac{u+v}{1+a}-\frac{R_x}{(1+a)z_x}n.
\]
Taking its product with \(y\) gives \(R_y+R_x z_y/z_x\le0\). Division by \(z_y\) proves the first inequality.

For a strong edge put \(d=x\cdot y\). The pair \(xy\) is a nonedge since a 4-connected triangulation on 21 vertices contains no four-clique. If \(d<.44\) then \(d\le a\). Otherwise it must be an omitted marked diagonal. Its retained partner is an edge with opposite pair \(xy\), because its two faces exactly fill that marked quadrilateral. If there is a unique such edge this is \(uv\). The rule for splitting a marked quadrilateral keeps the larger product, so again \(d\le a\). Cauchy–Schwarz gives
\[
 (u+v)\cdot(x+y)\le2\sqrt{(1+a)(1+d)}\le2(1+a).
\]
This proves the second inequality, including ties. Counting incidences of the opposite pair is important. A different edge can have the same opposite pair.

## Directed lower bounds

Use the [enhanced pair domains](../fast/README.md), all original geometric comparisons and the two copies of the cutoff. The coefficients in slots 1106 through 1162 and 1163 through 1219, counting from zero, are the weak and strong multipliers respectively. [verify.cpp](verify.cpp) checks their signs and requires zero for a strong multiplier with a multiply represented opposite pair. Each has magnitude at most one. On strong cells the terms are affine, so the exact nodal floors suffice.

For a weak term put \(R=b+c-1-a\), \(D=1+2abc-a^2-b^2-c^2\). In variable \(i\),
\[
 (R D^{-1/2})_{ii}=(R-R_iD_i)D^{-3/2}
                     +\tfrac34 R D_i^2 D^{-5/2}.
\]
Sort the three intervals as \([x,A],[y,B],[z,C]\) from smallest to largest. Let \(d\) be the least of the eight corner determinants, \(J=\max(C-xy,BC-x)\), \(r=\max(0,B+C-1-x)\). Separate concavity ensures \(D\ge d>0\), and \(|D_i|\le2J\), \(|R_i|=1\), \(R\le r\) in any orientation. For side lengths \(s_i\), an upper bound on the loss from trilinear interpolation is
\[
 \frac{\sum_i s_i^2}{8}\left((r+2J)d^{-3/2}+3rJ^2d^{-5/2}\right).
\]
[extra.py](extra.py) uses a common denominator for all nodes. It rounds the positive loss up with an integer lower square root in the denominator, takes the maximum over adjoining cells, and subtracts it from a downward-rounded nodal value. In computing a negative nodal value it subtracts one unit after negating the floor of its magnitude. Since each multiplier is nonnegative these operations all go in the required direction. The [shifted determinant interpolation rule](../fast/README.md) still applies to the combined corner values. Neither the location of an approximate minimum nor the sign of a floating determinant can certify an exclusion.

Table values are at most four in magnitude. The six extra products add at most 24 in absolute value to each face in units of \(2^{52}\). Together with the previous bounds of 84 each for nodal geometry and its corrections and 39 for the three edges, this gives a bound of 231 for any retained corner. Twice that fits in signed 64 bits, including the scaled differences used at the determinant boundary. The global sum uses signed 128-bit integers. All trial inequalities require strictly positive margins against \(167.6416224\).

## Scope and reproducibility

[check.py](check.py) uses the disjoint streams below. Each row in the table gives counts **after** the indicated step. The first six-degree column starts after its own four initial passes. The later stages are numbered for the other two columns.

| Step | Complete six-degree stream | Six generator shards, max 7 or 8 | Separate stress set |
|---|---:|---:|---:|
| Initial input | 1,174 | 211,452 | 20,000 |
| Earlier checks | 336 | 181 | 42 |
| Weak condition | 144 | 44 | 7 |
| Denser numerical fit | 97 | 24 | 3 |
| Both conditions | 93 | 15 | 2 |
| Alternative fitting grid | 88 | 13 | 2 |
| Smaller initial multipliers | 84 | 7 | 2 |
| Adaptive refresh | 75 | 2 | 0 |
| Longer adaptive fit | **70** | **2** | **0** |

[Results of the scalar replay](audit.log) give the smallest integer margins. Each decompressed data file contains records of 37 adjacency bytes followed by 1,220 signed little-endian 32-bit integers in units of \(2^{-24}\). Zeros extend the early weak-only witnesses. The checker recomputes every integer test with a separate build using scalar dot products and compares each deleted record and each remaining subsequence. The [degree-six list](six.g6), [shard list](batch.g6) and [stress list](stress.g6) account for every input. Run `bash push/tail/replay.sh` from the package root. The initial stages have their own replays, documented [here](../README.md).

The optional proposal code is separate. In a numerical search a reduced set of face nodes occasionally led back to the same rejected step after every reset. [The corrected proposal](optimize.cpp) shortens the refresh period following a large loss and increases it as the estimate improves. This had no effect on the acceptance criterion. Applying this improved fit from the start to all 559 records gave [443 exclusions in one pass](../order/direct.log). All 72 final records were still present. A tenth-order trial on these 72 gave no further exclusions. The remaining records require stronger comparisons, verified entry to a local region, or subdivisions.
