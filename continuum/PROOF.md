# Continuous comparisons on the last 25 completions

We use the [25-family reduction](../ADVANCE.md), including the choice of diagonal in the [completion theorem](../cover/COMPLETION.md). Write \(U=167.6416224\), \(t_{ij}=x_i\cdot x_j\), \(f(t)=(2-2t)^{-1/2}\) and \(E=\sum_{i<j}f(t_{ij})\). Assume a minimizer, so the structural, stationary and covering estimates apply. Each case number below refers to the [original 25 rows](../advance/compact/open.g6), starting at zero.

**Result.** Only rows 3, 7 and 8 remain. This is a restriction on the selected geodesic triangulation \(T\). The graph \(G\) of contacts \(t\ge .44\) can have fewer or more edges than \(T\). Every whole-family exclusion here allows every admissible \(G\).

| Input | Checked operation | Comparisons | Families left |
|---|---|---:|---:|
| 25 | [Successive restrictions and full-domain tests](witness.xz) | 1,206 | 9 |
| 9 | [Trees on 4, 12, 20, 21](../dual21/README.md) | 979 | 5 |
| 5 | [Trees on 2 and 5](cover.xz) | 850 | 3 |
| 3 | [Further product restrictions](center.xz) | 780 | 3 |

The last row only narrows domains. The [contact comparisons](CONTACTS.md) further restrict the admissible changes. Neither of these last steps closes an entire additional family.

## 1. The plane of every triangle stays away from the origin

Let \(h=.806\), \(a=.44\), \(b=.7915\), \(s=\sqrt{(1+a)/2}\). For each face of \(T\) there is a unit normal with common product greater than \(h\) at its three vertices. Thus the face Gram matrix satisfies
\[
  G_F-h^2\mathbf1\mathbf1^T\succeq 0.
\]
We need this even for faces with three contacts. We make no claim that the plane supports the whole point set.

A face with a weak edge already has this property by construction in a hole. Now suppose all three products are at least \(a\). First take a Euclidean chord triangle with a right or obtuse angle. If the opposite edge has product \(t\) and its two sides have products \(u,v\), then \(u+v\ge1+t\). The part of \([a,b]^3\) satisfying this inequality is a simplex. Its vertices are
\[
 (.44,.6485,.7915),\quad (.44,.7915,.6485),\quad
 (.44,.7915,.7915),\quad (.583,.7915,.7915).
\]
Indeed \(t-a,b-u,b-v\) are nonnegative and sum to at most \(2b-1-a\). The [integer tests](domain.py) give positive definite shifted Gram matrices at the vertices. Convexity proves the assertion throughout. Testing this shift is equivalent to testing the plane height, by minimizing the squared norm of an affine combination of the vertices.

For an acute chord triangle the perpendicular foot from the origin is its circumcenter and is in the triangle. Its unit direction \(y\) therefore belongs to the small spherical triangle. If its common product is at most \(h\), covering supplies another charge \(p\) with \(p\cdot y>h\). This charge is outside the face. The short arc from \(y\) to \(p\) meets a rim edge at \(z\). Write \(z\) as a normalized convex combination of the two endpoints, whose unnormalized norm is at least \(s\). Then \(y\cdot z\le h/s\) and \(p\cdot z\le b/s\). The [rim separation argument](../cover/COMPLETION.md) gives
\[
 \arccos(h/s)+\arccos(b/s)>\arccos h,
 \qquad (s^2-h^2)(s^2-b^2)>h^2(b-s^2)^2.
\]
This contradicts additivity on the arc. Finally decompose the three vectors into normal and tangential components to obtain the displayed positive semidefinite shift.

## 2. Propagation within each product box

[Domain](domain.py) stores half-open intervals \([l,u)\) in millionths. The previous [pair estimates](../push/structure/PROOF.md) give strict upper bounds, including .44 for a forbidden contact. A boundary belongs to the high child of a split. The numerical interpolation uses the closure on each side.

**Distance four.** In any face incident to \(x\), the two outgoing tangent directions form a sector of angle at most \(2\arccos(.46)\). Let \(n\) be the face normal of height \(H>h\). The direction at \(x\) toward a neighbor with product \(u\) has cosine
\[
 \frac{H}{\sqrt{1-H^2}}\sqrt{\frac{1-u}{1+u}}>.46
\]
with the projection of \(n\). This follows by taking the dot product of the two tangent projections and using \(u<b\). Consequently any tangent ray is within \(\arccos(.46)\) of an outgoing edge. For a vertex \(y\) at graph distance at least four, every neighbor of \(x\) has product below .02 with \(y\), as does \(x\). If \(t=x\cdot y\ge-.30\), take the edge just obtained for the ray toward \(y\). Its other endpoint has product with \(y\) at least
\[
  tu+\sqrt{1-t^2}\sqrt{1-u^2}\, .46
  >-.30(.7915)+.95(.61)(.46)>.02 .
\]
This proves \(t<-.30\) without assuming a convex hull triangulation.

**Common neighbors.** For any nonempty subset \(C\) of the common neighbors of a nonedge \(ij\), apply Cauchy–Schwarz to \(x_i+x_j\) and \(\sum_{k\in C}x_k\). This gives
\[
 t_{ij}\ge
 \frac{\left(\sum_{k\in C}(l_{ik}+l_{jk})\right)^2}
 {2\left(|C|+2\sum_{k<m\in C}u_{km}\right)}-1.
\]
The sum before squaring is positive. A nonpositive upper bound on the denominator is a contradiction.

**Opposite vertices.** Take an edge with endpoints \(x,y\), product \(t\), and opposite vertices \(z,z'\). Put \(m=(x+y)/2\), \(P=(1+u_{xy})/2\). By Section 1 the normal components of \(m,z\) agree and exceed \(h\). Resolving the two vectors along and across that normal gives
\[
 (x+y)\cdot z\ge 2h^2-2\sqrt{(P-h^2)(1-h^2)}.
\]
The same bound holds for \(z'\). Use also the sum of the two individual lower bounds, and the bound \(.299272+.44\) since two weak edges cannot share a face. If \(xy\) is weak, both other edges are contacts and the latter bound becomes .88. Write \(B,B'\) for the resulting two bounds. Then \(t_{zz'}\ge (B+B')^2/(8P)-1\). Each lower bound on a sum also transfers the upper endpoint on one side into a lower bound on the other. The code rounds \(P\) and the square root upward and the final lower endpoints downward. The distance and midpoint arguments adapt the related estimates of [the 20-point study](../CONTINUOUS.md#provenance) using the new face lemma.

**Omitted contacts.** An omitted contact requires a listed marked edge with the given opposite pair. Its retained product is at least the omitted one and below .6594. All four rim sides are contacts. Discard partners inconsistent with these requirements and take the largest remaining upper endpoint, allowing .44 as the alternative of no contact. When a contact is necessary and only one partner remains, impose the corresponding five contact requirements, diagonal order and retained cap. These implications may be stopped after any number of sweeps.

## 3. The lower bound evaluated at a node

The starting point is the [six-degree labelled bound](../push/fast/README.md), the [two-face comparison](../hinges/PROOF.md), the [weak and strong diagonal inequalities](../push/tail/README.md) and [nodal transfers](../advance/difficult/README.md). The input to [patch.py](patch.py) is the scalar comparison generated by the previous reduction. [build.sh](build.sh) compiles the new checker without fast math. No minimization result from a numerical solver enters its acceptance decision.

For clarity, multiply \(E-U\) by an arbitrary strictly positive stored scalar. Subtract the nonnegative harmonic squares
\(\sum_{i,j} (F_k^T F_k)_{ij}P_k(t_{ij})\)
for \(k=1,\ldots,6\), keeping the negative trace contributions. Add the signed vertex angle residuals \(\lambda_i(\sum\alpha_i-2\pi)\), the two Cauchy–Schwarz chord comparisons at each edge, and the nonpositive degree and link-budget expression of the six-degree bound. The latter uses \(W+2M\le10,\ W+M\le7,\ M\le5\) for the numbers of weak and marked links. It takes the separate support maximum on degrees 4 through 7 with the price on degrees 4 and 7. Charge each promoted pair only once. Assign half of every triangulation edge cost to each incident face. The remaining nonedges are univariate. The 38 face costs use only three variables each. Minimize over compatible domain intervals, retaining at most one weak edge per face by the [no-pentagon theorem](../advance/change/README.md). Taking these minima separately is a relaxation.

The new terms use one shared-edge argument \(t\) in both faces. Put \(R=u+v-1-t\), \(D=1+2tuv-t^2-u^2-v^2\), where \(u,v\) are the other two products of the face. Use the same nonnegative coefficients on the two faces at an edge. On weak edges add
\[
 \left(\lambda+\mu\frac{.44-t}{.141}\right)\frac R{\sqrt D}.
\]
On strong edges with a unique occurrence of the opposite pair add
\[
 \nu \left(\frac{(.59-t)_+}{.15}\right)^2 R .
\]
The previous diagonal inequalities make each sum over both faces nonpositive. Uniqueness is tested before using a strong multiplier. The first 1,334 entries have [the earlier layout](../advance/difficult/README.md) with the modified strong term. The final 57 are the \(\mu\) coefficients. The cost scale is \(2^{52}\), with 24 fractional bits in coefficients and 28 in table entries.

### Directed interpolation

[The radial, angle and frame tables](../push/tail/tables.py) and [weak diagonal table](../push/tail/extra.py) use the established outward errors. The common nonnegative angle multiplier still pays zero interpolation loss by separate concavity. We use 96 face nodes per axis and 640 univariate nodes, or 156 and 768. The edge grid has separate copies of .44. For every interval, [kernel.py](kernel.py) takes the last grid point at or below its lower endpoint and the first grid point at or above its upper endpoint. The bisectors compare integer endpoints to exact ceilings and floors of the rational nodes. This encloses a full interpolation cell for every true point with the correct side at a threshold.

The shifted determinant test now applies on all faces. [boundary.py](boundary.py) removes the exception for strong faces. For \(r=1-h^2\), shifting all three products by \(-h^2\) gives the determinant
\(r^3+2xyz-r(x^2+y^2+z^2)\).
On a cell the trilinear interpolant falls below this value by
\(r\sum_i(t_i-l_i)(u_i-t_i)\).
Thus the true corner weights obey a linear inequality with the corner determinant increased by \(r\sum_i(u_i-l_i)^2/4\). Minimize over all probability vectors obeying this inequality. The extreme points are allowed vertices and intersections of segments between corners with the cutting plane. The code includes all such segments from adjacent nodes of the same status, even if they belong to an additional cell. Their interpolation fractions are enclosed by consecutive multiples of \(2^{-16}\).

[The new interpolation terms](ranges.hpp) have short independent error estimates.

* Write \(g_i\) for the previous weak lower values at consecutive shared-edge nodes with the other coordinates fixed. Multiplying their interpolant by the nonnegative affine function \(z=(.44-t)/.141\) gives the interpolant of \(zg\) minus \(s(1-s)\Delta z\,\Delta g\), where \(0\le s\le1\). Subtract at both ends the largest adjacent \(|\Delta g|/(4n_w)\), with \(n_w\) the number of weak subintervals. This also works after averaging over the other two axes.
* The strong term without its coefficient is affine in \(u,v\). Below .59 its second derivative in \(t\) is \((2R+4(.59-t))/.15^2\le40\) since \(t\ge.44,\ u,v\le.792\). Above .59 it vanishes, and the first derivative is continuous. Charge \(40(\Delta t)^2/8\) at nodes adjacent to an affected cell. The old strong lower values of \(R\) are multiplied by the exact rational square. Both new divisions subtract a unit to cover truncation toward zero.

### Balancing a shared edge

[balance.hpp](balance.hpp) improves the bound using a signed price at each radial node of a triangulation edge. Its linear interpolant is added on one face and subtracted on the other. The contributions cancel exactly on every true pair of faces, including when a face itself uses the shifted determinant test.

If the price cap in integer energy units is \(C\), a face changes by at most \(3C\). Hence candidates more than \(6C\) above the unpriced minimum cannot improve on a retained minimizing candidate. The code keeps an additional 16 units. It rounds the segment's original cost down and separately rounds down the change using the enclosed fraction, choosing the endpoint according to the sign of the difference. Discarded candidates stay above the retained lower estimate. During updates a segment can be assigned to its nearer vertex to **propose** prices. Each priced bound uses the whole segment calculation. The best of 40 complete bounds and the original one is valid regardless of convergence.

The integer cap is the supplied integer in \([0,4000]\) times \(\lfloor2^{52}/10^6\rfloor\). The earlier maximum face bound of 240 energy units increases by at most 12 for the three new terms. All new basis values are checked against 4 in table units. Differences of face scores, even allowing the additional prices, stay below \(505\cdot2^{52}<2^{63}\). Segment multiplications use signed 128-bit intermediates. The scaled total is accumulated in signed 128 bits and must fit the returned signed 64-bit type. The kernel rejects an invalid vector. An empty admissible face is an immediate contradiction. To exclude a nonempty leaf, the integer lower bound must be strictly positive.

## 4. Covering and symmetry

[verify.py](verify.py) checks the prefix stream against all 25 raw graph6 records in order. A record has its 37 bytes including newline, a little-endian 32-bit step count, then 1,395 signed 32-bit integers per step. The first four give the lexicographic unordered pair index \(t\), endpoint selector \(k\), threshold \(v\) in millionths and price cap. The other 1,391 are the comparison. Selector 1 excludes the part below the threshold and selector 0 excludes the part at or above it. Pair \(-1\) requires a whole-box exclusion and ends a case.

A proved restriction on the initial family holds on its entire orbit. Indeed every graph automorphism transports any admissible realization into another admissible realization of that same family. This applies inductively after earlier universal restrictions. [domain.py](domain.py) reconstructs the vertex maps from edge maps and verifies all pairs. There is no assumption that a competitor individually has any nonidentity symmetry.

[branches.py](branches.py) binds every tree to its record and the SHA-256 digest of the 210 initial endpoint pairs as little-endian signed 32-bit integers. A node `["B",t,v,low,high]` may use only automorphisms preserving the full current box. If any image of pair \(t\) is below the cut, the permutation back to \(t\) gives the low child. Otherwise the high child may impose all those lower bounds at once. This explains the asymmetric split. A terminal `["L",cap,vector]` uses the standard grid, `"H"` the fine one. A terminal `["E"]` requires an interval contradiction. In the central stream every batch of event trees uses the same incoming box. Only after the batch does the checker intersect their complementary restrictions. [The other four case trees](../dual21/README.md) use an independent six-coordinate initial partition and ordinary descendant splits.

Every application of a tree for a restricted event is local to that event. A closed subtree alone cannot discard any other word. The complete sequence has no circular reliance on geometric proximity to the candidate or on the local uniqueness result.

## 5. Retaining a quantitative global lower bound

The signs used for exclusion are only part of the information in a certificate. In [lower.xz](lower.xz) there is a separate tree for every representative in [open_patterns.json](open_patterns.json). The order and all changed pair indices are checked against the exact contact list. Start each tree from the same exact-assignment restrictions as in [the contact proof](CONTACTS.md). Use the same split and symmetry logic. On a nonempty leaf let \(z\) be the signed integer returned by the directed comparison and \(n\) its strictly positive coefficient at zero-based index 991. The first 525 slots hold the row factors, followed by 21 angle terms, 57 transfers, 342 hinge coefficients and two blocks of 21. The four nonnegative budget slots start at 987, so 991 is the scale. The lower estimate is
\[
  \frac n{2^{24}}(E-U)\ge\frac z{2^{52}},
  \qquad E\ge U+\frac{z}{2^{28}n}.
\]
This is valid for negative \(z\) as well. A face with no feasible interpolation vertex or segment can be ignored in taking the minimum, since no configuration occupies it.

[lower.py](lower.py) takes rational minima over all leaves for each representative and then over the representatives. Every global minimizer must occur in this union after relabelling. Compactness and blow-up at collisions give existence, so this lower bound on the minimizer is a lower bound for all configurations. No stationarity is asserted for the interior of a comparison box. It suffices that the domain restrictions used are necessary at a global minimum.

The [per-representative bounds](energy.json) are strict decimal lower endpoints. For a rational minimum \(p/q\) the checker prints \(\lfloor(10^{10}p-1)/q\rfloor/10^{10}\), including the exact-grid case. The [energy replay](lower.log) reports the weakest member of each family. A small lower endpoint may reflect a loose comparison, so its index carries no assertion that the corresponding configuration exists or is a local minimum.
