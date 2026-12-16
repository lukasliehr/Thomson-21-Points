# A common triangulation for the contact argument and the geometric bounds

This is the main reduction for the unfinished global search. It uses both the
[marked map theorem](../structure/PROOF.md) and the [cap and crowding inequalities](../geometry/PROOF.md).
The hull graph alone forgets most of the sharp contact intervals. The
following construction retains those intervals.

## Statement

Put \(a=.44,\ h=.806,\ b=.795,\ s=\sqrt{(1+a)/2}\).
Use the sharper product cap .7915 for degree and omitted-diagonal bounds.
Let \(G\) be the actual contact graph of a minimizer, \(R\) the plane map
after erasing both diagonals in each of the \(q\) crossed quadrilaterals,
\(r=|E(R)|\), and \(H\in\{0,1\}\) the number of pentagons.

There is a **4-connected geodesic triangulation** \(T\) containing \(R\)
on the same labelled points, of maximum degree eight. Every edge of \(T\)
has product greater than .299272. Every nonedge has product less than .583.
In fact the pair types are much more constrained.

* There are \(d=57-r\le7\) inserted edges. Exactly \(q\) lie in marked
  quadrilaterals. Choose the larger-product diagonal there, with ties arbitrary.
  Its opposite diagonal is also in \(G\) and has product in \([.44,.583)\).
* The other \(d-q\) inserted edges have product in \((.299272,.44)\).
  All remaining triangulation edges are contacts and all remaining
  nonedges are noncontacts.
* In the face dual, join two triangles across each inserted edge. The
  nontrivial components are \(d-2H\) isolated links and \(H\) paths of
  length two. Exactly \(q\) isolated links are marked.
  Also \(q+H\le5\) and \(d+q\le10\).

Thus one can enumerate only triangulations, then encode the changes on
their 38 faces. There are at most 36,356,611 initial triangulations in
the [generator tally](../geometry/tri.log), before imposing any of the
other conditions. This counts starting triangulations, not decorated
graphs. No enumeration of all decorations has been performed.

## The interior of a hole is covered by its corners

Call an unmarked quadrilateral or pentagon a hole. Its nonconsecutive
corners are noncontacts. A chord in \(R\) would split the disk opposite the
face and give a two-vertex cut. An erased chord would lie in another
face sharing two nonconsecutive corners. Arcs between those corners in the
two open faces would give a Jordan curve separating the two boundary
paths after deletion of the corners. Both alternatives contradict
3-connectivity. These arguments also show that two different holes cannot
use the same inserted diagonal.

Take a point \(y\) in the closed hole. Suppose every corner has product at
most \(h\) with \(y\). Every rim arc is covered by the caps of its endpoints
because \(s>h\), so \(y\) is interior. By the global covering theorem there
is a different charge \(p\) with \(p\cdot y>h\). It lies outside. The minor
arc from \(y\) to \(p\) crosses the rim at \(z\), the normalization of a
convex combination of two consecutive corners of norm at least \(s\).
It follows that
\[
 y\cdot z\le h/s,\qquad p\cdot z\le b/s.
\]
But
\[
 \arccos(h/s)+\arccos(b/s)>\arccos h,
\]
contradicting additivity of angular distance along that arc. The displayed
inequality reduces to \((s^2-h^2)(s^2-b^2)>h^2(b-s^2)^2\).
Thus every point of the closed hole has product strictly above \(h\)
with one of its corners.

## Filling the hole, including degeneracies

The perimeter is at most \(5\arccos a<2\pi\). Divide it into equal halves
at points \(A,B\). The sum of the distances from any boundary point to
\(A,B\) is less than \(\pi\), so \(A+B\) has positive product with the whole
boundary. The hole is on the small side, since the opposite pole is not
covered by the corners. Central projection onto a plane in this hemisphere
represents the hole by an ordinary bounded simple polygon, possibly
nonconvex.

Along a rim edge \(uv\) only its endpoints can maximize product among
the corners. At the normalized midpoint any other corner has sum of its
two products less than \(a+b<1+a\), since it misses at least one of the
two contacts. Compare with the nearer endpoint on each half by linearity
before normalization. This proves the assertion on the entire rim.

Triangulate the planar disk with arbitrarily fine mesh and label each
mesh vertex by a corner maximizing its spherical dot product. The label
at a polygon vertex is itself. Along a rim side only its endpoint labels
occur. By compactness, for sufficiently fine mesh each triple of distinct
labels occurring on a little triangle maximizes simultaneously at some
point \(w\) of the closed hole. Otherwise a sequence of shrinking triangles
with the same bad triple, passing to a subsequence, would give a common
maximizer in the limit. The common product \(H_w\) exceeds \(h\).

First assume no four corners coplanar. Each such triple gives an exposed
triangular facet of the convex hull of the corners and the origin, with
normal \(w\) and support \(H_w>h\). The projections of these facets have
disjoint interiors: a ray from zero can meet a positive-support facet
only at its farthest point of the convex hull. Take the projected
triangles with odd multiplicity. Their mod-two boundary is exactly the
rim, since internal mesh edges cancel and a triangle with repeated labels
contributes zero. This argument uses formal edges between labels, so no
assumption about the shape of the dual drawing is needed. The projected
union fills the original polygon. Indeed the parity of intersections with
a generic ray from any point off the edges is the same for the union and
the polygon. This gives a triangulation in which each inserted edge
belongs to a triangle with the supporting property just proved.

For degeneracies, perturb the corners on the sphere and keep the same
simple polygon order. The common hemisphere, corner coverage and rim
dominance persist: coverage has a uniform strict margin on the compact
disk and the two half-side tests are strict. One may use an intermediate
height strictly above \(h\) throughout. Take perturbations with no four
coplanar, passing to a subsequence with the same triangulation and
convergent normals. Each limiting triangle lies on a circle in a plane
of positive support above \(h\), so three distinct corners remain
noncollinear there and its central projection is nondegenerate. Its
orientation is preserved. The boundary-parity argument, or the limit of
the positive oriented triangulations, gives the required filling in the
original polygon. In particular the supporting normal belongs to the
closed hole, even though its supporting plane need only control that
hole's corners.

The marked quadrilaterals are convex by the contact proof and can be
split along either diagonal. For their two diagonal products \(u,v\),
take the two convex combinations of endpoints representing the crossing.
Their norms are at least \(\sqrt{(1+u)/2}\) and
\(\sqrt{(1+v)/2}\) respectively, their directions agree and their dot
product is below .7915. Thus the smaller diagonal product is below .583.
This gives the nonedge cap in the statement.

## Why the resulting triangulation has no separating triangle

For a contact edge choose its midpoint direction \(w\) of height
\(H_w\ge s\) at the endpoints. For an inserted noncontact edge use a
supporting direction from the preceding construction with \(H_w>h\).
This gives the stated edge bound by Cauchy–Schwarz against the sum of
the endpoints. In particular every triangulation vertex has degree at
most eight by [nine.json](../geometry/nine.json).

Suppose a charge \(p\) is inside the short triangle of a 3-cycle.
Write \(u=p\cdot x>0\) for a corner and \(d_0=w\cdot p\) for the chosen
normal on an incident side. We claim the cosine bound \(C(u)\) of
[the hull proof](../geometry/PROOF.md) still holds at \(p\).
That proof already covers \(d_0\le H_w\). The new case is \(d_0>H_w\).
For either kind of side we have
\[
 H_w\ge b d_0+\sqrt{s^2-b^2}\sqrt{1-d_0^2}.
\]
For a contact this follows from Cauchy–Schwarz and \(H_w\ge s\).
For a noncontact, \(p\) cannot be one of the hole's corners. It is
exterior, while \(w\) belongs to the hole. On the minor arc \(wp\)
take a rim intersection \(z\). As above \(p\cdot z\le b/s\) and
\(H_w\ge s(w\cdot z)\), using positivity along the arc. Therefore
\(\angle(w,z)\le\arccos d_0-\arccos(b/s)\), which proves the inequality.

In the new case the endpoint projection satisfies
\[
 \frac{H_w-d_0u}{\sqrt{1-d_0^2}}
 \ge \sqrt{s^2-b^2}+\frac{d_0}{\sqrt{1-d_0^2}}(b-u)
 \ge \frac{h(1-u)}{\sqrt{1-h^2}} .
\]
Here \(s^2-b^2>h^2(1-b)^2/(1-h^2)\), \(u<b\), and \(d_0>h\).
Dividing by \(\sqrt{1-u^2}\) gives the second branch of the hull
bound, which also dominates the first wherever the first applies.
The sum-of-angles argument and the .255 crowding inequality now give
exactly the same contradiction as for the hull. There are no separating
triangles. Hence the completed triangulation is 4-connected. The
[constant checks](check_constant.py) use rational arithmetic.

## Using the cover

Use the larger-product diagonal for each marked pair. For a chosen
completion, let \(W\) be the inserted weak edges and \(M\) the marked
ones. Denote the pair opposite an edge \(e\) in its two incident faces
by \(e^*\). Then
\[
 G=(T\setminus W)\cup\{e^*:e\in M\},\qquad
 d_G(i)=d_T(i)-\deg_W(i)+\deg_{M^*}(i).
\]
In particular every vertex of degree eight in \(T\) needs a weak edge,
and a degree-four vertex losing one needs a compensating marked opposite
pair. Reject incompatible assignments by degree and by the exact contact
counts. The marked links and the weak links form a matching in the
face dual except for the single possible three-face path. No labels are
needed to describe the rest of the map.

For family bounds before enumerating decorations, use one choice of dual
factors in [the two-face inequality](../hinges/PROOF.md). First minimize
each face on the strong-edge cube. A weak insertion changes only its two
incident face minima, and a marked insertion changes the radial minimum
of its opposite pair. Tabulate the change from those base costs. The
exceptional path uses three face costs with both weak edges present.
Opposite pairs of marked links must be distinct. One may relax this
distinctness when computing a lower bound over a larger abstract list
of decorations, charging every marked loss each time.

The cheapest allowed sum of the independent changes is a bounded-cardinality
minimum-weight matching on the dual after fixing the exceptional path,
if any. For fixed numbers of weak and marked links the two colors can also
be treated by prices and minimization over an ordinary matching, or by
direct recursion on at most seven choices. For a very cheap bound take the
most negative changes while ignoring all conflicts. Strict positivity of
the resulting lower bound above the trial value screens every represented
completion at once. If it fails, one may impose degree requirements,
condition a few links or recompute the factors. To use the contact
common-neighbor gap, the necessary incident contact rows must already be
known or forced by the branch. The next section gives a pilot using the linear relaxation of this strategy.

## Implemented family comparison

[prices.py](prices.py) implements the face costs on ten triangulations
chosen from the input list with exactly one seven. It evaluates all
eight assignments of strong or weak to the three sides of each face.
The interval containing .44 is included on both sides, with the
outward interpolation errors of the [two-face verifier](../hinges/PROOF.md).
All nonedge costs use the lower endpoint from common neighbors in the
**completion**, hence they use .299. There is no assumption about the
number of common contacts in the underlying graph. The matching test uses
.44 for ordinary nonedges and allows the separate promoted interval up
to .583.

[matching.py](matching.py) compares 57 weak choices, 57 marked choices
and 114 choices of two weak diagonals forming a pentagon. Each consumes
its two or three incident faces. An isolated weak link changes the
two face minima, a marked link changes its opposite pair cost, and a
pentagon changes three face minima. The three-face cost is evaluated
directly, including the middle face with two weak sides. Use the exact
degree update above, \(4\le d_G\le7\), one use per face, the bounds on
\(d,q,H\), and variables in \([0,1]\) majorizing
\(5-d_G(i),d_G(i)-6\) with total at most 8. Every genuine completion
produces a feasible binary point, including these last variables.

For the resulting system \(Cx\le b,0\le x\le1\), let \(p\) be the
integer vector of cost changes. For **any** nonnegative integer
multiplier \(z\), the change is at least
\[
 -z^Tb+\sum_j\min(0,p_j+(z^TC)_j).
\]
The LP solver only proposes \(z\). Every accepted lower bound is
recomputed with Python integers. The bound without conflicts also
charges a worst-case correction for the one possible two-weak face.
The comparison retains the strongest valid bound.

[The pilot log](../logs/families.log) gives four exclusions out of ten
using the domain alone and five using the decorated-map restrictions.
For example row 5 improves from a margin below \(-.0089\) to above
\(.0192\). These tests cover every decoration of each accepted
triangulation, including weak faces and crossing choices. They are a
feasibility test. They do not measure the fraction of all decorated maps
that will survive, and their counts are not added to the 819,829.
The [degree-eight pilot](README.md) uses the same proof with a separate
decoder. Where the common-neighbor count reaches eight, the face code
uses the valid lower bound obtained by choosing seven of them. The
univariate screening program reserves distinct slots for eight neighbors
and for edges.

An additional relaxation uses the .11 threshold when a nonedge has no
common triangulation neighbor. Any exception requires an incident
promoted opposite pair. Each such pair can account for at most eight
exceptions. The [route](../ROUTE.md) gives the counting proof. The
extra variables in [matching.py](matching.py) are in the unit interval,
their total is at most eight times the number of marks, and each requires
a possible incident promotion. The verifier takes the stronger of the
two valid LP bounds.
