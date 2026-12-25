# The common graph and the actual hull

The input is a global minimizer in the main labels of the [63-row theorem](../joint/README.md). Write \(C\) for the invariant 52-edge graph of the exchange table, \(G\) for contacts at product at least .44, \(R\) for uncrossed contacts, and \(T\) for the selected triangulation used in the energy comparisons. Thus \(C\subseteq R\subseteq T\). Write \(t_{ij}=x_i\cdot x_j\).

There are three different objects here. The selected \(T\) carries the old support and diagonal comparisons. A new geodesic triangulation may be used for reconstruction and angle equations. The boundary of the actual convex hull has its own support inequalities. We prove exactly which conclusions about each of these objects are available.

## 1. The 28 edges away from the four centers

The graph \(C\) has four degree-six center vertices \(12,13,14,15\) with disjoint sets of six incident edges. Call those 24 edges the spokes. In the main labels every one of the other 28 edges has product at least .501. The following are the separate closed lower bounds over the eight-element group of \(C\).

| Representative | Orbit size | Lower bound |
|---|---:|---:|
| 3–11 | 4 | .545 |
| 6–17 | 4 | .537 |
| 6–8 | 8 | .540 |
| 0–1 | 4 | .521 |
| 0–4 | 8 | .501 |

In particular the 28 shorter great-circle arcs have length strictly less than \(\pi/3\). Each rim side of the five quadrilaterals below has lower bound at least .521.

[verify.py](verify.py) uses 45 trees containing [106 inequalities](outer.log). For clarity, here and below the same pooling procedure applies. Start with every exact row in [the common chart](../joint/chart.json). For a conditional test, transport the entire box into the record by the row's permutation and a verified triangulation automorphism minimizing the distinguished slot or ordered tuple of slots. Take the coordinatewise hull of the transported event boxes sharing the same key. This gives a superset. Apply the [interval consequences](../continuum/PROOF.md#2-propagation-within-each-product-box), then verify the complete tree using [the previous leaf rules](../coupled/README.md). At an internal split any symmetry must preserve the whole current box.

For the first four groups use the displayed thresholds, and for the fifth start at .516. For case 3, record slot 97 use .501. The proof covers the main chart on every row. It also checks the 13 alternative placements from [the switch argument](../necessary/README.md) with two exceptions to the thresholds. For these additional placements only, slots 45 and 62 in case 8 have lower bounds .455 and .450 respectively. The two stronger main-row tests for those slots are checked separately. No assumption of equal products under a graph permutation is used. [tasks.py](tasks.py) regenerates the group keys and [outer.json](outer.json) contains the resulting intervals.

## 2. Five convex quadrilaterals

Deleting the two additional edges \(6,7\) and \(6,20\) from the 54-edge graph gives \(C\). The following are the two diagonals of each quadrilateral in \(C\).

| First | Second |
|---|---|
| 0–2 | 1–5 |
| 6–7 | 10–17 |
| 6–20 | 8–17 |
| 7–16 | 11–17 |
| 16–20 | 17–19 |

Every diagonal has nonnegative product. Both products in the first row are below .730. In the other rows the first product is below .741 and the second below .728. These bounds use [21 pooled trees](diagonal.xz), with 124 leaf comparisons. In particular every four-corner set lies in one open hemisphere, for its sum has positive product with all four corners. We know the actual disk is the union of the two short triangles on the selected diagonal. Central projection in this hemisphere gives a simple plane quadrilateral.

**Every interior angle is below \(\pi-.01\)** in radians. A vertex off the selected diagonal has just one sector of \(T\), of angle at most \(2\arccos(.46)\) by the [sector estimate](../continuum/PROOF.md#2-propagation-within-each-product-box). At an endpoint \(u\) of the selected diagonal \(uv\), denote the remaining corners by \(a,c\). Put
\[
 e=t_{uv},\quad p=t_{ua},\quad q=t_{uc},\quad r=t_{va},\quad s=t_{vc},\qquad b=.7915.
\]
Write \(\ell_r,\ell_s\) for the current lower bounds on \(r,s\), and \(U\) for the strict upper bound on \(e\).

Suppose the sectors at \(u\) have angles \(\alpha,\beta\) with sum at least \(\pi-.01\). The sum of their cosines is at most \(2\sin(.005)<.01\), by the cosine sum formula. Each cosine is greater than \(-.161\) since
\[
 \frac{.521-.741b}{\sqrt{(1-b^2)(1-.741^2)}}>-.161 .
\]
Hence \(\alpha+\beta<\pi+2\arcsin(.161)\). On this whole range the cosine of the sum is below \(-.947\), giving
\[
 t_{ac}=pq+\sqrt{(1-p^2)(1-q^2)}\cos(\alpha+\beta)<.275 .
\]

Set \(d(z)=\sqrt{1-z^2}\) and \(F(r,p)=(r-ep)/d(p)\). The sum of \(F(r,p)\) and \(F(s,q)\) is at most \(.01d(e)\). Order the other corners so the first term is smaller or equal. Hence \(r\le ep+.005\), so \(e>.65>b^2\) and \(p>.60\). We can now use the smaller bound \(K=.0081\) on the sum and \(K/2\) on the first term. This gives
\[
 r<.792 U+.4K,\quad
 p\ge\frac{\ell_r-.4K}{U},\quad
 q\ge\frac{\ell_s-.86(K+(.792 U-\ell_r)_+/.610)}{U}.
\]
For the last bound use \(d(q)<.86,\ d(p)>.610\) in \(s-eq\le d(q)(K-F(r,p))\). A negative lower bound on \(q\) is harmless. The derivative of the first quotient with respect to \(p\) has the sign of \(rp-e<0\), and the second is decreasing in \(q\) as well. Replacing both by \(b\) gives \(r+s<1.584 e+.612K\). In particular \(e>(\ell_r+\ell_s-.612K)/1.584\).

**Crowding improves the sum bound.** For this symmetric estimate alone interchange the two sides if needed to have \(p\le q\). Set \(z=2b-p-q\ge0\). Multiplying the sum of the two quotients by \(d(p)\) gives
\[
 r+s\le e(p+q)+K d(p)+(eq-s)\left(\frac{d(p)}{d(q)}-1\right).
\]
Here \(eq-s<.066\), and
\[
 0\le \frac{d(p)}{d(q)}-1
 =\frac{(q-p)(q+p)}{d(q)(d(p)+d(q))}
 \le\frac{b(q-p)}{1-b^2}\le 2.13z.
\]
By the [crowding theorem](../geometry/PROOF.md), \(e+p+q<3(.675)+.255=2.28\), so \(z>e-.697\). The coefficient \(e-.066(2.13)\) is positive and exceeds .55 when \(e\ge.697\). Consequently
\[
 r+s\le 1.583 e+.86K-(e-.066(2.13))z
 < 1.583 U+.86K-.55(U-.697)_+ .
\]
The right-hand expression is increasing in \(U\). Subtracting either known floor gives an upper bound on the other side.

[reflex.py](reflex.py) imposes these interval consequences, rounding each endpoint to the weaker integer limit. Both endpoints and both possible orderings of the other corners are included. A diagonal with \(.792 U+.4K\le\ell_r\) is impossible in this contradiction. This rules out every diagonal outside the selected \(T\) by its upper bound .545743. The remaining cases group into [34 trees](angles.xz) with just 47 leaf comparisons. [corners.py](corners.py) checks their coverage and all 32 simultaneous choices of diagonals. The [log](corners.log) gives the arithmetic margins.

It follows that the five quadrilaterals are strictly convex under central projection. **All 32 choices give genuine geodesic triangulations of the same points**, with positive determinants in a consistent orientation. In particular one may always use \(T_8\) in the main labels, or in the labels obtained by any of the eight permutations of \(C\). Support inequalities, the .806 face-height restriction and the lower endpoint .299272 on selected diagonals must still be justified before applying them to newly chosen triangles.

There is also a uniform lower bound on the scalar triple product of every oriented triangle in every such triangulation. The original faces have Gram determinant greater than .03, by separate concavity and checking all eight corners of \([.299272,b]^3\). Each original sector therefore has sine larger than \(\sqrt{.03}\). A quadrilateral corner contains at least one such sector and lies below \(\pi-.01\), so its sine is at least \(\sin(.01)\). At the corner off a new diagonal, use the two original sides. The scalar triple product is greater than \((1-b^2)(.01-.01^3/6)>.0037\). The [scalar checks](reflex.py) include the rational comparisons used here.

## 3. Crossing the actual convex hull

Consider the radial projection of any triangulation of the boundary of the Euclidean convex hull, with arbitrary noncrossing diagonals in flat faces. The [old hull theorem](../geometry/PROOF.md) gives a sphere triangulation of minimum degree four. Its edges have product above .299272. The origin is interior by the covering theorem.

Suppose an edge of \(C\) with product \(p\) is absent from this hull triangulation. It crosses some projected hull edge with product \(q\). Indeed, no third charge can lie on the arc of a contact, and no contact arc can be a proper subarc of a hull edge. The latter follows since two successive separations exceed \(2\arccos(.7915)>\arccos(.299272)\). Traversing the missing arc through the triangles must cross an edge in its interior. Since the contact belongs to \(R\), the crossing pair cannot be a contact. Thus \(q<.44\le p\).

At the crossing, write the two chord points as
\[
 z=\tfrac12[(1-a)x_-+(1+a)x_+],\qquad
 w=\tfrac12[(1-d)y_-+(1+d)y_+].
\]
Here \(x_-,x_+\) are the endpoints of the missing contact and \(y_-,y_+\) the hull pair. The two points have the same unit direction. The second lies on the hull boundary and the first in the hull, whence
\[
 .72\le P=\|z\|^2=\frac{1+p+(1-p)a^2}{2}\ \le\
 Q=\|w\|^2=\frac{1+q+(1-q)d^2}{2}.
\]
In particular \(|a|<|d|\). Put \(D=|d|\). The weighted average of the two products of the nearer hull endpoint with \(x_-,x_+\) is
\[
 \sqrt{P/Q}\frac{Q+D}{1+D}<b.
\]
If \(D\ge P\), the arithmetic-geometric mean gives a lower bound \(2\sqrt{PD}/(1+D)\ge2P/(1+P)>b\). Thus \(D<P\), and the displayed expression is increasing in \(Q\) for \(Q\ge P\). Its value at \(Q=P\) then yields
\[
 \frac{P+D}{1+D}<b,\qquad D<.343,\quad
 q=1-\frac{2(1-Q)}{1-D^2}>.365.
\]
For \(p\ge.477\), one has \(P\ge.7385\), so \(D<(.7915-.7385)/(1-.7915)\). But \(p\le 2Q-1<.44+.56D^2\) now gives \(p<.477\).

The [forbidden triple](../structure/PROOF.md#2-a-forbidden-triple) sharpens this step. The two products in the weighted average cannot have one at least .786 and the other at least .779 because \(p\ge.44\). Their weighted average is strictly below
\[
 \max(.786,.78525+.00625|a|)=.786+.00625(|a|-.12)_+.
\]
Since \((1-p)/2>.26\), the correction \((1-p)a^2/(2(1+D))\) covers the extra term on the right, with strict slack for \(|a|\ge.12\). Hence
\[
 \frac{(1+p)/2+D}{1+D}<.786 .
\]
This gives \(D<.308412\) and \(q>.3811\). If \(p\ge.4712\), use \(D<(.786-.7356)/.214\) to contradict \(p<.44+.56D^2\).

**Every missing contact in \(C\) has product in \([.44,.4712)\), and a hull edge crossing it has product in \((.3811,.44)\).** In particular all 28 edges of Section 1 occur in every such triangulation. They are genuine hull edges, because a diagonal of a nonsimplicial facet can be omitted from some triangulation of that facet.

## 4. Identifying the only possible flip

In the same notation let the four products \(x_i\cdot y_j\), in the order \(--,-+,+-,++\), be \(r,u,v,x\). They all exceed .443. Here are the details of the small integer check proving this extra assertion.

Set \(P_0=.72+.28a^2\), \(F(t)=2(P_0+t)/(1+t)\) and \(J(t)=1.44+.56t\). The row and column sums give
\[
\begin{aligned}
 (1-d)r+(1+d)u&\ge J(-a), & (1-d)v+(1+d)x&\ge J(a),\\
 (1-a)r+(1+a)v&\ge F(-d), & (1-a)u+(1+a)x&\ge F(d).
\end{aligned}
\]
Indeed the row sums equal \(2\sqrt{Q/P}(P\pm a)/(1\pm a)\), bounded below using \(Q\ge P\ge P_0\). For the columns, minimize \(2\sqrt{P/Q}(Q\pm d)/(1\pm d)\) first at \(Q=P\) as above, and then at \(P_0\).

If some product is at most .443, order its two endpoints first, so \(r\le.443\). Use all signed \(a,d\in[-.343,.343]\) and \(x\in[-1,b]\). On each rectangular box [chords.py](chords.py) first checks \(|a|\le |d|\) and \((P+|d|)/(1+|d|)<b\) using lower bounds. It bounds \(F\) from below using the least \(a^2\) and monotonicity in its argument. Both inequalities for each of \(u,v\) give lower bounds after using the upper bounds on \(r,x\). The remaining fractional linear functions of the individual parameters have minima at endpoints. The last two inequalities involving \(x\) also give lower bounds on \(x\) using \(u,v<b\).

If a bound is impossible or if the three lower bounds already contradict the [twelfth-power inequality](../push/structure/PROOF.md#1-the-twelfth-power-estimate)
\[
 \sum_{i<j}\left(\frac{(t_{ij}-.44)_+}{.3515}\right)^{12}\le2.081,
\]
discard the box. Otherwise bisect and check both closed halves. All arithmetic uses integers with downward divisions on a millionth grid. This takes 5,337 terminal boxes. It proves all four side products are contacts even in the flat hull case \(P=Q\).

A missing edge is therefore a spoke. In the enlarged graph of all 62 possible contacts, its only two common neighbors are the preceding and following vertices in the center's link. These are precisely the two endpoints of the crossing edge. The four six-cycles are
\[
\begin{array}{c|l}
12&3,5,4,10,7,11\\
13&2,3,11,16,19,9\\
14&1,9,19,20,8,18\\
15&0,4,10,6,8,18 .
\end{array}
\]
The checker compares every spoke against the complete enlarged adjacency list. The flip is unique if required. Consecutive spokes cannot both be missing, since their replacements would cross in their common triangle. Indeed each replacement connects its opposite vertex across one of the two sides to an interior point of that side. The two segments alternate on the triangle boundary, as seen in central projection.

Deleting the spokes leaves a fixed plane graph on the other 17 points with four triangles, five quadrilaterals and four hexagons. Each hexagonal disk contains just its original center. Since its rim consists of hull edges, any edge from the center stays in that disk. At least four incident edges are required by the hull degree bound, so **at most two nonconsecutive spokes can be absent at each center**. Their unique replacement edges account for all missing spokes. The five quadrilaterals each receive one diagonal. This describes the possible actual hull triangulations independently of the particular construction of \(T\).
