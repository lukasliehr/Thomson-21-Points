# A second global reduction through the convex hull

Consider a stationary 21-tuple of distinct points of the unit sphere with energy
at most \(167.64162241\). The [separation proof](../structure/PROOF.md)
gives \(t_{ij}<.7915\). In two checks we deliberately relax this to .795.

**Theorem.** Every direction \(y\) has \(\max_i y\cdot x_i>.806\).
At each vertex \(p\) one has
\[
 \sum_{x\ne p}(p\cdot x-.675)_+ < .255 .
\]
Radially project the convex hull and triangulate any nonsimplicial faces by
arbitrary noncrossing diagonals. Every such triangulation is 4-connected and
has degrees from four to eight. Its edges have product greater than .299272
and its nonedges have product less than .583.

This is a second way to cover the problem by graphs. The intervals overlap.
A triangulation in this theorem need not equal the graph at threshold .44.

## Two inequalities with one pole

The following notation explains the two short files [cap806.json](cap806.json)
and [pole.json](pole.json). For \(m\) points outside a distinguished pole \(y\)
write \(u=y\cdot x_i,v=y\cdot x_j,t=x_i\cdot x_j\).
Put \(f(t)=(2-2t)^{-1/2}\), \(f'=f^3\), \(B=167.642\).
The radial features are Chebyshev polynomials \(T_j(2(u+1)/(1+b)-1)\).
Use \(b=.806\) in the first test and \(b=.795\) in the second.
Decode the integer arrays by dividing by the stored positive integer \(d\).
Let \(\ell\) be the radial polynomial in the field `force`, and let
\(z_l\ge0\) be the entries of `Z`, starting at order one. For matrix \(F_k\)
in `F` let \(B_k\) be the feature column of matching length beginning at order zero. Set
\[
 K(u,v,t)=\sum_k Q_k B_k(u)^T F_k F_k^T B_k(v),
 \quad Q_0=1,\quad Q_1=t-uv,\quad
 Q_{k+1}=2Q_1Q_k-(1-u^2)(1-v^2)Q_{k-1}.
\]
This kernel is positive semidefinite by projecting onto the tangent plane
of \(y\), writing each projection as a complex number and taking powers.
The real part of the product of one power with the conjugate of another
is \(Q_k\). The pole need not be a charge.

Put
\[
 R_m=2K(u,v,t)+\frac{K(u,u,1)+K(v,v,1)}{m-1}
       +2\sum_l z_l\big(P_l(t)+1/(m-1)\big).
\]
Summing over unordered pairs gives two nonnegative squared-norm sums,
using the Legendre addition formula for the second. Further set
\[
 L=\ell(u)(v-tu)+\ell(v)(u-tv).
\]

**Empty cap.** Suppose some unit \(y\) has every product at most .806. Use
all \(m=21\) points. The tangential force equations at the charges,
dotted with \(\ell(u)y\), give \(\sum_{i<j}f'(t)L=0\).
The first polynomial check proves
\[
 f(t)-f'(t)L-R_{21}\ge B/210 .
\]
Summation contradicts the energy bound.

**Crowding.** Now take \(y\) equal to one of the charges and use the other
\(m=20\) points. In addition to the previous force sum one must include
\(\sum_i\ell(u_i)(1+u_i)f(u_i)/2\) from the charges interacting with \(y\).
With \(g(u)=f(u)(1-\ell(u)(1+u)/2)\), \(d(u)=(u-.675)_+\) and
\(\mu\ge0\) from `lambda`, the three remaining checks prove
\[
 f(t)-f'(t)L-R_{20}
 +\frac{g(u)+g(v)-\mu(d(u)+d(v))}{19}
 \ge \frac{B-.255\mu}{190}.
\]
The left side sums to at most \(E-\mu\sum_i d(u_i)\), so \(\sum_i d(u_i)\ge.255\) is impossible.

**Coverage and arithmetic.** [verify.py](verify.py) clears the positive cubed chord of \(t\) and, for the second test, the two positive pole chords. It uses
\(t=1-r^2/2\), hence a polynomial with rational coefficients. The split in
the two pole chords at \(\sqrt{.65}\) uses rational endpoints rounded out
in units of \(10^{-7}\). The two mixed cases agree by exchange. Each tested
formula need hold only on its own side, including equality, and is verified
on a slight enlargement. Feasibility requires
\(D=1+2uvt-u^2-v^2-t^2\ge0\).

The power-to-Bernstein transform uses
\(x^j=\sum_{i=j}^n\binom{i}{j}\binom{n}{j}^{-1} B_i^n(x)\).
The resulting tensors are rounded down for the residual and up for \(D\),
possibly with different positive scales. [bern.cpp](bern.cpp) requires a
nonnegative rational multiplier for which the first tensor dominates the
second times the multiplier, coefficientwise. The multiplier can absorb
the ratio of scales. Indeed every negative lower coefficient forces a
negative upper determinant coefficient and sets a lower limit on the
multiplier. Take the greatest such ratio, then check every upper limit.
Midpoint averages round out in signed 64-bit arithmetic with input
magnitudes at most \(2^{60}\) and ratio products in 128 bits. The depth
limit aborts on an unproved cell. There were 11,567 nodes for the first
test and 439, 2,913 and 8,121 for the second. See [the replay](verify.log).
The numerical searches in [search](search/) are optional.

## Why this excludes separating triangles

Let \(h=.806\) and use \(b=.795\) for this paragraph.
The support function bound puts the closed ball of radius \(h\) inside the
convex hull. Every point on the sphere is an exposed vertex. Radial
projection gives a sphere triangulation using the short arcs. At each
edge a unit supporting normal has product \(H>h\) with both endpoints,
so they have product at least \(2H^2-1> .299272\).
A pair of product \(t\ge .583\) has the sum of its endpoints as a
strict exposing functional for that pair, because \(1+t\ge2(.7915)\)
while every other vertex gives strictly less. Such a pair is a hull edge.

Suppose a vertex \(p\) lies inside the short spherical triangle of a
3-cycle with corners \(x_1,x_2,x_3\). Then \(p\) is the normalization
of a positive linear combination of the corners. All
\(u_i=p\cdot x_i\) are positive. Their three tangent directions at
\(p\) surround the origin, with gaps less than \(\pi\) summing to
\(2\pi\). For a cycle edge choose a supporting normal \(w\), put
\(d=p\cdot w\le H\), and consider an endpoint with product \(u\) at \(p\).
The cosine of the angle between the two tangent projections at \(p\) is
\[
 \frac{H-du}{\sqrt{1-d^2}\sqrt{1-u^2}}\ge C(u)=
 \begin{cases}
 \sqrt{(h^2-u^2)/(1-u^2)},&u\le h^2,\\
 h\sqrt{(1-u)/((1-h^2)(1+u))},&u\ge h^2.
 \end{cases}
\]
Indeed if \(d\le h\), replace \(H\) by \(h\). Differentiation gives
derivative sign \(hd-u\), so the minimum is at \(u/h\) or at \(h\).
If \(d>h\), replace \(H\) by \(d\) and then decrease \(d\) to \(h\).
The projections are nonzero since \(u\le b<h\).

Write \(\beta(u)=\arccos C(u)\). Each gap is at most the sum of its two
endpoint bounds, hence \(\sum_i\beta(u_i)\ge\pi\). The function
\(C\) is decreasing. Rational checks give
\(C(.675)>1-2C(b)^2=\cos(\pi-2\beta(b))\).
Consequently every \(u_i>.675\). On \([.675,b]\) the second expression
for \(C\) is concave, since its second derivative is
\(C(u)(1-2u)/(1-u^2)^2\). The two endpoint comparisons imply
\[
 C(u)>1/2+1.16(.76-u).
\]
But concavity of cosine on \([0,\pi/2]\) gives
\(\sum_i C(u_i)\le3\cos(\pi/3)=1.5\).
It follows that \(\sum_i u_i>2.28\), contradicting the crowding bound.

There is no vertex on an edge, since radial projection of the subdivided
boundary is a homeomorphism. The 3-cycle therefore bounds a face on its
short side. A simple sphere triangulation on at least five vertices with
no separating triangle is 4-connected. For a direct proof, deleting one
vertex leaves the cycle of its neighbors, so paths through it can be
rerouted. Deleting a second leaves its neighbor cycle minus at most one
vertex, still connected. If three deletions disconnect, rerouting at each
of the three vertices shows that the other two must both be on its link
and nonconsecutive there. The three vertices form a nonfacial triangle,
a contradiction. This also proves the minimum degree bound.

## Upper degree and census

The [one-pole certificate](nine.json) excludes nine or more products at
least .299 in a row at the sharper cap .7915. Mark any nine such labels,
leave the other eleven unrestricted and use the four triple classes of
[the valence proof](../structure/PROOF.md). Their multiplicities are
36, 99, 55 and 1140. The lower bound is greater than 167.64413880.
[corollaries.py](corollaries.py) checks this claim and the rational
comparisons above. All triangulation degrees are therefore at most eight.

The [plantri filter](tri.c) and [full tally](tri.log) give the following
counts up to relabelling and reflection. They depend on plantri 5.8.
The geometry theorem is independent of the enumeration.

| Maximum degree | Triangulations |
|---:|---:|
| 6 | 1,174 |
| 7 | 3,149,774 |
| 8 | 33,205,663 |
| Total | 36,356,611 |

The rows in the log give maximum degree, total degree excess above six
(capped at 21), count of vertices of degree four and multiplicity.
The command uses the `plantri.c` from the pinned archive in [census](../census/).

```sh
gcc -O3 -march=native -DPLUGIN=tri.c plantri.c -o tri
./tri -c4g 21 max6.g6 2>tri.log
```

A useful additional constraint when using this cover is
\(G_F-h^2\mathbf1\mathbf1^T\succeq0\) for each triangular face Gram
matrix. Subtract the normal component, common to all three corners, then
add back \((H^2-h^2)\mathbf1\mathbf1^T\). This restriction can be used
without choosing a normal or assuming a generic hull. The 36,356,611
overlapping domains have not been exhausted.
