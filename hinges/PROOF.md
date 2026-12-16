# A comparison across adjacent spherical triangles

This strengthens the [angle bound](../spectral/README.md) with a term carrying
information from one face to the face on the other side of a common edge.
The verification still uses only univariate and three-variable minima.

## Opposite vertices

Take a geodesic triangulation with all graph triangles facial. For the edge
\(ij\) fix the increasing order of its endpoints and order its incident
triangles by their first appearance in the lexicographic list of sorted triples.
Call their opposite vertices \(k,l\), in that order. Use the orthonormal frame
along \(x_i+x_j,x_i-x_j\), and the normal pointing toward \(x_k\). Let
\[
 w=t_{ij},\quad p=t_{jk},\quad q=t_{ki},\quad
 D=1+2wpq-w^2-p^2-q^2.
\]
The coordinates of \(x_k\) in this frame are
\[
 A=(p+q)/\sqrt{2+2w},\quad B=(q-p)/\sqrt{2-2w},\quad
 C=\sqrt{D}/\sqrt{1-w^2}.
\]
The other coordinates are \((A',B',-C')\), by the two sides of the common
great circle. Use arbitrary three-vectors \(u_e,v_e\). Cauchy–Schwarz gives
\[
 \begin{split}
 u_e\cdot(A-A',B-B',C+C')&\le\|u_e\|\sqrt{2-2t_{kl}},\\
 v_e\cdot(A+A',B+B',C-C')&\le\|v_e\|\sqrt{2+2t_{kl}}.
 \end{split}
\]
Add the left sides minus the right sides to an energy lower estimate.
This is safe since their sum is nonpositive. Each left side separates
into a function on each face. Each right side involves a single nonedge.
In a 4-connected triangulation on 21 vertices, opposite vertices cannot
be adjacent. Otherwise there is a tetrahedron with a separating triangle.
A nonedge can receive several such terms. They must all be charged.

## Summation and the checker

As in the [preceding comparison](../spectral/README.md), subtract the
Legendre squares with \(Z_j=F_j^TF_j\), keep the constant
\(-\sum_j\operatorname{tr}Z_j\), and use
\[
 R_{ij}(t)=f(t)-2\sum_j Z_{j,ij}P_j(t)
\]
where the sum index denotes harmonic degree. In the program it runs from
1 through 6 or 10. Assign each edge residual half to each face. On a
face add the three angles times their vertex multipliers, and a signed
linear term \(\pm V_e(t_e-.65)\) for each side, opposite signs across
an edge. Subtract \(2\pi\sum_i L_i\) globally. The linear terms cancel,
and the angle terms cancel by winding. Finally add the two inequalities
above, and minimize separately over the faces and nonedges.

In a sorted face \((i,j,k)\) cycle the products in opposite-corner order.
The signs adjusting the three transverse coordinates to increasing
edge-endpoint order are \((+,-,+)\). Let \(s_e=+1\) on the first face and
\(-1\) on the second. Before the orientation adjustment, the coefficients
of \((A,B,C)\) are
\[
 (s_e u_1+v_1,\ s_e u_2+v_2,\ u_3+s_e v_3).
\]
[check.py](check.py) reconstructs these signs, checks all 38 faces, checks
the two incident faces of every edge, and recomputes all opposite pairs.
It compares the raw graph6 record with the exact input position.

The main calculation uses \([.44,.792]\) for edges. A nonedge has upper
endpoint .11 if it lacks a common contact, otherwise .44. For \(c>0\)
common neighbors use the lower endpoint
\(2c(.44)^2/(1+(c-1).792)-1\), by Cauchy–Schwarz against their sum.
For \(c=0\) take \(-1\). In the [family pilot](../cover/COMPLETION.md)
use the relaxed edge interval \([.299,.792]\) and nonedge ceiling .583,
with .299 in the same lower-endpoint expression. The pilot takes no
zero-common-neighbor gap for the completed triangulation.

## Directed interpolation

[table3.py](table3.py) constructs the angular and coordinate table anew by
Arb interval arithmetic, with certified enclosures of width at most two
units of \(2^{-28}\). This table is an intermediate calculation. A replay
must construct it with the matching endpoints. Subdividing each axis into
\(n\) intervals of width \(s\), the interpolation error from one coordinate
is at most \(s^2\sup|g''|/8\). Iterating linear interpolation adds the three
errors because each interpolation is a convex combination. A cell can be
bounded by the smallest corner value minus these errors.

For the contact cube, the pure second derivatives in any coordinate have
absolute bounds 80 for the angle, 1 for \(A\), 10 for \(B\), and 80 for
\(C\). For the larger cube they are 360, 1, 14 and 360 respectively. Only
the \(w\)-derivatives of \(A,B\) are needed, since they are affine in
\(p,q\). The determinant is separately concave, so its lower bound is
the minimum over eight corners. For \(C\), put \(F=1-w^2\). The required
derivatives are
\[
 C_{pp}=-\frac{\sqrt F(1-q^2)}{D^{3/2}},\quad
 C_{ww}=-\frac{(1-p^2)(1-q^2)}{D^{3/2}\sqrt F}
 +\frac{2w(pq-w)}{\sqrt D F^{3/2}}
 +\frac{(1+2w^2)\sqrt D}{F^{5/2}} .
\]
Here \(D\le1\). The analogous angle estimates are given in the
[spectral proof](../spectral/README.md). The scalar rational checks in
`verify_bounds` check all these upper limits. For example
\(D^{1/2}\ge.31\) for contacts and \(D^{1/2}\ge.17\) for the broad range.

Each radial coefficient of a Legendre polynomial is rounded down to
the \(2^{-24}\) grid. Deduct one unit per degree using \(|P_j|\le1\).
Each norm on a subtracted chord is rounded up by integer square root.
We lower bound the resulting function, including these rounded coefficients.
At a node, bound its second derivative above on both adjacent subintervals.
Use monotonicity for \(f''=3(2-2t)^{-5/2}\) and the two negative chords,
whose second derivatives are \((2\pm2t)^{-3/2}\). The plus-chord term at
\(-1\) is absent since every opposite pair has at least two common neighbors.
For each Legendre second derivative, the program encloses its nodal value
and allows the interval width times
\[
 \sup |P_j'''|\le P_j'''(1)=\frac{(j+3)!}{48(j-3)!}
\]
for \(j\ge3\), zero otherwise. The bound follows from iterating the
positive Legendre expansion of the derivative. The code rounds second
derivatives up in units of \(2^{-12}\), with absolute allowances for
negative coefficients. Both adjacent node corrections dominate the
necessary one-sided interpolation loss. The two half shares of each edge
pay this cost only once.

The final node units are \(2^{-52}\). Coefficients and values are range
checked before taking integer dot products. The largest sum of absolute
radial weights is at most \(32\cdot2^{24}\), and value table entries are
bounded by \(3\cdot2^{28}\). The derivative tables have magnitude below
\(1600\cdot2^{12}\). The program checks the scaling product before using
it. In [face.cpp](face.cpp) each of twelve products is bounded by
\(8\cdot 2^{52}\) and the three radial terms by \(16\cdot 2^{52}\) each.
Thus signed 64-bit arithmetic suffices. The sum over faces, constants,
angle losses and the strict comparison with 167.6416224 use Python
integers and rational numbers.

## Accounting

The previous tests leave 97 of the first 19,511 triangulations. Degree
six with 144 subintervals per face coordinate closes 57, leaving
[left.g6](left.g6). Four higher-order witnesses, with 184 subintervals,
close four more and leave [after.g6](after.g6). See the [degree-six
log](check.log) and [degree-ten margins](d10-fine.log). The extra check
is applied only to records still present, by exact byte comparison.
All 41 remaining graphs of the [larger census](../census/README.md)
pass at degree six. The searches in [probe.py](probe.py) and [d10.py](d10.py)
are numerical and optional. Neither a positive grid estimate nor an
optimizer status is accepted in a proof.
