# A common graph of 54 genuine hull contacts

Start from the [56-assignment theorem](../strict/README.md) and its
[main labels](../joint/chart.json). Write \(C\) for the 52 exchange pairs,
\(R\) for the uncrossed contacts at product at least .44, and \(T\) for
the original selected triangulation. We use only necessary conditions on a
global minimizer of the Coulomb energy, including the verified upper bound
\(U=167.6416224\). No exterior-band floors on the two spoke orbits are
imposed. Global optimality remains open.

**Theorem.** A global minimizer admits labels in which all 54 edges of
the [joint graph](../joint/README.md#the-common-plane-graph)
\(H=C\cup\{6\text{–}7,6\text{–}20\}\) are genuine edges of its
Euclidean convex hull and uncrossed contacts. Its hull has 32 fixed
triangular facets and three quadrilateral disks. Every triangulation
of that hull has one of the three abstract types 3, 7 and 8.
In particular every such triangulation has degrees from four to six
with at most one degree-four vertex.

* **Main labels.** The proof gives all of \(C\) directly except for
  10–12 on assignment 3/0. If that edge is missing, use the specific
  automorphism of the original 3/0 chart described below.
* **Ring placement.** In every row there are two adjacent genuine
  uncrossed hull contacts on the four-cycle
  \(J=(6,7,16,20,6)\). Move such a pair to 6–7 and 6–20 by one
  of the eight permutations preserving \(C\). The two particular
  ring edges in the original labels need not be the pair used.

[Placement table](ring.json) · [Verification log](verified.log) ·
[Replay](replay.sh)

## A sharper inequality at an omitted uncrossed contact

Take any projected triangulation of the Euclidean convex hull, including
an arbitrary choice of diagonals in flat facets. Suppose it omits
a member of \(R\). Write \(p\) for the product of its endpoints
\(x_\pm=x_0\pm X\) and \(q\) for the product of the endpoints
\(y_\pm=y_0\pm Y\) of the replacing chord. These are the two
vertices opposite the omitted edge in \(T\) by the
[earlier geometry](../frame/README.md#1-a-weighted-comparison-at-the-end-of-a-crossing-hull-chord).
In particular
\[
  .44\le p<.4498,\qquad .4268<q<.44.
\]
At the radial crossing the chord points obey
\[
 y_0+dY=h(x_0+aX),\qquad h\ge1,\qquad |a|<|d|<D=.15147 .
\]
This holds also for equal chord points in a flat facet.

Set \(P=|x_0|^2=(1+p)/2,\ M=x_0\cdot y_0,\ z=x_0\cdot Y\).
Since \(x_0\perp X\), taking products with \(x_0\) gives
\(M+dz=hP\). The two verified bounds on the sums of side products
at the ends of the replacing chord give \(M+|z|<m=.7555\).
Thus \(P\le M+D|z|<(1-D)M+Dm\). The sum of the four side products
satisfies
\[
 S=4M>\frac{4(P-Dm)}{1-D}>2.854+2(p-.44).
\]
On each of the four sides the product is therefore greater than
\(2.854-1.511-.7915=.5515\). These inequalities apply to **every**
omitted member of \(R\), including a possible uncrossed diagonal
outside \(C\).

### Further ordering and gap constraints

Orient the endpoints independently so \(0\le a<d\). Set
\(A=|X|^2=1-P,\ B=|Y|^2,\ L=X\cdot Y,\ r=y_0\cdot X\).
Then \(.2751<A\le .28<B\). The sums on the two opposite pairs
of sides are \(2(M\pm L)\), giving \(|L|<.7915-M<.078\).
The squared norms give
\[
 h^2=\frac{1-B(1-d^2)}{1-A(1-a^2)}
 < 1+\frac{A(d-a)(d+a)}{1-A}<1.005^2 .
\]
Taking products with \(Y\) and \(X\) respectively gives
\(z=dB/h-aL,\ r=haA-dL\). Consequently
\[
 \begin{aligned}
 z+r&=d(B/h-L)+a(hA-L)>0,\\
 z-r&>(d-a)\left[\frac A h
       \left(1-\frac{aA(d+a)}{1-A}\right)-|L|\right]>0.
 \end{aligned}
\]
The two sides incident to \(y_+\) therefore each have larger product
than the opposite side. Also \(z>d(.28/1.005-.078)>.28d^2\).
Since \(hP\le h^2P\le1-B(1-d^2)<.72+.28d^2\),
\(M-z=hP-(1+d)z<.72\).

There is a quantitative gap in the other direction. By squaring and
completing a square,
\[
 z^2\ge (B/h^2-L^2/A)(d^2 B-a^2 A),\qquad
 d^2 B-a^2 A=(h^2-1)(P+a^2A)+B-A\ge (p-q)/2 .
\]
Thus the sums at the two ends of the replacing chord satisfy
\[
 (x_-+x_+)\cdot y_-<1.44,\qquad
 (x_-+x_+)\cdot y_+>1+p+.606\sqrt{p-q}.
\]
Indeed \(M+z=hP+(1-d)z\), and
\((1-D)^2(.28/1.005^2-.078^2/.2751)>2(.303)^2\).
In particular each side at \(y_+\) has product above .6485.
[The rational checks](verify.py) include the estimates used here.
Only the four-side and .5515 bounds are needed by the energy certificates.

## Energy comparisons

Use the [previous omission list](../frame/atlas.json) restricted to
the [strict assignments](../strict/live.json). The four assignments
with two crossings already have all of \(C\) on the hull.
[The transported boxes](compare.py) cover the remaining 401
assignment and spoke choices. For each, the [earlier transport](../flux/wheels.py)
is used with no band floors. It maps the entire box into the record
by a single permutation, including the distinguished edge and the
unique replacing pair. A key stores family, representative slot,
spoke orbit and assignment index plus one. Where these data can give
several different contact lists, append the zero-based part number
in first-appearance order. Within each part take the coordinatewise
envelope and apply the [interval consequences](../continuum/PROOF.md#2-propagation-within-each-product-box).
Every status is definite throughout the part. All splits below the
root have fixed labels.

The extra affine function is
\[
             F=1974+2000p-1000 S<0 .
\]
It is added with a nonnegative multiplier to the
[earlier lower comparison](../continuum/PROOF.md#3-the-lower-bound-evaluated-at-a-node)
on the omission hypothesis. The comparison uses the original selected
\(T\), so the support conditions on weak edges and the earlier
strong-edge tests still apply.

Each entry in the compressed JSON array holds a key, a digest of the
210 intervals and a binary tree. The ring archive also prefixes a test
name. A split stores the tag B, the pair slot, cutoff in millionths
and its two children. The left
child uses a strict upper cut, the right uses the complementary closed
lower cut. An E leaf needs a contradiction from interval propagation.
Every other leaf stores a tag, a nonnegative integer weight \(w\)
and a vector of 1,391 integers.

* L and H use the [integer affine checker](../flux/priced.py) with
  denominator \(2^{24}\), price cap 85 and the 96 and 156 grids
  respectively. The multiplier is \(w/2^{24}\) in the scaled comparison.
  Each entry of the added coefficient vector is at most \(2^{24}\)
  in absolute value.
* Q uses the [directed adaptive comparison](../coupled/README.md)
  without angular quadratics at depth eight and tolerance
  \(7\cdot10^{-7}\). [The source generator](adapt.py) pins the old
  source by hash. It adds the constant once and the coefficient of
  \(t\) to the radial term on each pair. The multiplier is
  \(w/2^{34}\), and each stored coefficient has magnitude at most
  \(2^{42}\), so conversion to binary64 is exact. The additional
  affine function has zero second derivative. All value operations
  use the previous outward rounding.

[The verifier](verify.py) requires a positive lower bound at every
nonempty terminal of each claimed complete tree. The optimizer plays no
role in acceptance.

## Closing the spokes

The [main archive](base.xz) covers 400 of the 401 placements in
364 trees. The [coverage check](report.py) compares the original
row, edge, opposite pair and representative slot against the full list.
Only 3/0, spoke 10–12 with opposite pair 4–7, remains before the
following change of labels.

An omission test concerns a triangulation, but its complement gives
a genuine edge of the polyhedron. Indeed a diagonal in a flat facet
can be omitted by triangulating the facet differently. For two
uncrossed contacts, if both fail to be genuine edges they can be
omitted simultaneously. In distinct facets choose the triangulations
independently. In one facet they cannot cross. A fan at a vertex
incident to neither diagonal avoids both. Such a vertex exists
in polygons with at least five vertices, and a quadrilateral cannot
contain two distinct noncrossing diagonals. A segment contained in
no facet is absent from every triangulation.

On 3/0 suppose 10–12 is not a genuine edge. The three
[paired comparisons](swapped.xz) prove that each of 1–5, 6–20,
16–20 is a genuine edge. All three are members of \(R\).
[The paired domains](swapped.py) impose the same omission cuts on
both the distinguished edge and one of the three additional pairs.
Use the sum of their two affine functions \(F\) with the same
nonnegative multiplier. The conclusion follows from 33 positive
terminal bounds, using the simultaneous-triangulation observation.

Use the [previous 3/0 exchange](../necessary/README.md#checking-the-count-on-eight-products)
\[
 g=(9,1,18,8,19,14,11,17,3,0,16,6,20,15,5,13,10,7,2,4,12)
\]
with new vertex \(i\) equal to old vertex \(g[i]\). Its image of \(C\)
deletes 1–14, 10–12, 11–12 and adds precisely the three verified edges.
Thus \(C\) is intact in the new labels. This argument leaves open the
omission of 10–12 in the **unexchanged** 3/0 labels.

[The label check](rail.py) verifies the image of \(C\), the joint
intervals, the graph triple \(T,G,R\) and the original face
orientations. Thus this exchange gives another labelling of the
same joint assignment. The universal refinements on each joint
assignment can be applied afresh, including the ring tests below.
It is the **joint** box that is invariant. No assertion of
invariance of the later, tighter interval array is needed.
For the earlier count put \(Q=\{8\text{–}17,10\text{–}17,
11\text{–}17,17\text{–}19\}\). First choose labels
satisfying that count. If this change becomes necessary, the
new 16–20 has product below .4498. There are only four members
of \(R\cap(J\cup Q)\) here and no marked diagonals, so at most
three members can still reach .620.

## Two adjacent ring contacts

Put \(V=J\cap R\), regarding the four-cycle as a set of four
unordered pairs. Every row contains 6–7 and 6–20 in \(V\). On the
four double crossings those two already belong to the hull. The
remaining 52 assignments are handled as follows. In these labels we
have all 52 genuine edges of \(C\). In particular the five
quadrilateral disks have genuine boundary edges, contain no other
charges, and admit either geometric diagonal by the
[convexity theorem](../core/GEOMETRY.md#2-five-convex-quadrilaterals).
The members of \(V\) lie in distinct disks. If several of them
are not genuine hull edges there is a hull triangulation omitting
all of them. A removable flat diagonal can be avoided independently
in each disk.

| Size of \(V\) | Ordinary rows | Required comparisons of omissions |
|---:|---:|---|
| 2 | 40 | Exclude each omission individually. |
| 3 | 10 | Exclude any two omissions and also the single omission of the middle of the three-edge path. |
| 4 | 2 | Exclude any three omissions and also any two opposite omissions. |

In each case this forces an adjacent pair. With three edges the
middle survives and at least one of its neighbors survives. With
four edges, any two remaining edges must be adjacent if exactly
two remain, because their complementary pair would otherwise be
opposite too.

The [single and opposite tests](adjacent.py) and the
[all-but-one tests](ring.py) use the same cuts on each hypothesized
omission as the spoke comparisons. Singles use the same partition
by contact status after transport. Tests with two or three omissions
use one assignment and a single common transport for the entire
tuple. For an all-but-one test, order the ring contacts starting with
6–7 and 6–20 and then lexicographically. Use the record permutation
minimizing the unordered slot pair of the first two omissions.
The opposite tests use the original record order. The price on the
first two omissions is the sum of their two \(F\)'s. A third
omission has only its interval cuts. The [ring archive](rail.xz)
covers all 132 events in 122 trees.

### What follows in each set of labels

* In the 44 rows with \(|V|=2\), including the four previous double
  crossings, both original 6–7 and 6–20 are genuine. The joint
  labels already place \(H\).
* In 3/0, 3/6, 3/10, 3/11, 3/59, 3/60, the middle edge is 6–20.
  At least one of 6–7 and 16–20 is also genuine. Apply the 3/0
  exchange first when necessary.
* In 8/1, 8/2, 8/21 and 8/28 the middle edge is 6–7. At least
  one of 6–20 and 7–16 is also genuine.
* In 8/0 and 8/7 there is a genuine member of each of the two
  opposite pairs \(\{6\text{–}7,16\text{–}20\}\) and
  \(\{6\text{–}20,7\text{–}16\}\).

The [export](ring.json) lists \(V\) and possible subsets of its genuine
edges. An entry in `possibilities` gives such a subset and the index of
a permutation \(p\) putting an adjacent pair on 6–7 and 6–20.
The final vertex \(i\) is old vertex \(p[i]\), or \(g[p[i]]\) if
the 3/0 exchange was used. This is a covering list. Feasibility of
any individual entry is undecided. Transport every earlier bound and
the entire selected triangulation with the tuple. The selected
triangulation and an actual triangulated hull may still use different
diagonals in the remaining disks.

The 54 genuine edges give the 32 triangular facets of \(H\).
Indeed each triangular cycle of \(H\) bounds a face in every
triangulated hull by the [no separating triangle theorem](../geometry/PROOF.md#why-this-excludes-separating-triangles).
With all three sides genuine, it cannot be a proper piece of a
larger flat facet.
Each remaining disk is either a flat quadrilateral facet or is split
into two genuine triangular facets. [The finite check](codes.py)
computes the canonical edge lists for all eight choices in the
[three-bit convention](../joint/README.md#the-common-plane-graph).
The three types have the following degree profiles.

| Type | Choices | Degree 4 | Degree 5 | Degree 6 |
|---|---|---:|---:|---:|
| 3 | 001, 010, 101, 110 | 0 | 12 | 9 |
| 7 | 011 | 1 | 10 | 10 |
| 8 | 000, 100, 111 | 1 | 10 | 10 |

In particular the [signed support residual](../frame/README.md#3-a-simultaneous-support-inequality-in-the-original-triangulation)
is strictly negative on each of the 54 edges in the final labels.
Indeed each genuine edge admits a supporting linear functional
maximized only at its endpoints. Both inequalities for the opposite
vertices of the transported \(T\) in the support calculation are then
strict. Thus the sum of positive parts on \(C\) vanishes in these labels.
The result leaves open whether every remaining diagonal in \(R\) is
genuine.

## Replay on Worldstream

Use the verified [strict reduction](../strict/replay.sh), including the
two directed tables and the affine libraries under `flux/build/`.
The proof does not depend on any further assignment exclusions.
Run from the root of the Worldstream copy with assertions enabled.

~~~bash
sha256sum --quiet -c whole/checksums.sha256
WORKERS=11 bash whole/replay.sh
~~~

The [verification log](verified.log) records **241 seconds** for this
extension in a separate clean copy, including compilation of the adaptive
checker. It excludes the earlier strict reduction and numerical discovery.
The excesses over \(U\) are rounded downward and apply only on the
contradiction domains.

| Archive | Trees | Integer grid | Directed adaptive | Minimum excess in trillionths |
|---|---:|---:|---:|---:|
| Main spokes | 364 | 5,602 | 884 | 1,526,613 |
| Paired switch | 3 | 33 | 0 | 68,187,657 |
| Ring | 122 | 1,407 | 166 | 203,357 |
| Total | 489 | 7,042 | 1,050 | 203,357 |

For discovery in a disposable copy, build the earlier numerical libraries
following [the proposal instructions](../flux/SEARCH.md). The optional
[tree search](search.py) uses the numerical affine fitter and the old
split suggestion from competing face minima. The following commands
resume incomplete trees. A time limit only stops dispatch. Regenerated
proposals need an independent replay and may differ from the archive.

~~~bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash whole/build.sh
for name in base swapped extra joint2 opposite; do
    NAME=$name WORKERS=10 BUDGET=1800 python3 -Bu whole/search.py
done
python3 -Bu whole/verify.py --pack
python3 -Bu whole/rail.py --pack
~~~

No numerical minimum, fitted negative score or partially searched tree
is used to discard a case. In particular these results still allow
the exterior of 8/0 and do not prove global uniqueness.

