# At most one missing spoke on the entire hull

Use the main labels of the [two-event reduction](../core/README.md),
its [hull and quadrilateral theorem](../core/GEOMETRY.md) and its
[refined intervals](../core/states.py). As there, \(T\) is the original
selected triangulation, \(G\) the contacts at product at least .44,
\(R\) the uncrossed contacts, and \(C\subseteq R\) the 52 fixed pairs.
A spoke is an edge of \(C\) at one of the centers 12 through 15.
Assume a global minimizer, with energy at most \(U=167.6416224\).

**Theorem.** At least 51 of the 52 edges of \(C\) are genuine edges of
the Euclidean convex hull. Every triangulation of that hull contains
all 28 edges away from the centers and at least 23 of the 24 spokes.
In particular at least three centers have hull degree six and the
remaining center has degree five or six.

* Every uncrossed contact omitted from a hull triangulation, including
  a diagonal in one of the five quadrilaterals, has product
  \(p\in[.44,.4498)\). Its unique crossing hull chord has product
  \(q\in(.4268,.44)\). All four sides have products above .523.
* In the original \(T\), the sum of the positive parts of the signed
  support residuals on \(C\) is below **.0245**. The formula is given below.
* Across all 63 rows, at most **74 abstract triangulated hull graphs**
  remain, including at most six when \(C\) is intact. Each row leaves
  six to nine individual candidates for the one possible missing spoke.
  [atlas.json](atlas.json) lists the candidates, their replacements
  and the abstract graph codes.

These results apply before choosing an exterior event. When relabelling
a row, transport the entire graph and the individual bounds.
The additional 13 placements for the optional switch test require
their own coverage. The proof leaves the global uniqueness question open.

## 1. A weighted comparison at the end of a crossing hull chord

Suppose an edge of \(R\) is missing from some projected hull triangulation.
The [geometric argument](../core/GEOMETRY.md#3-crossing-the-actual-convex-hull)
uses only that the missing edge is an uncrossed contact when deducing
\[
 .44\le p<.4712,\qquad .3811<q<.44,\qquad |a|<|d|<.308412.
\]
Here \(a,d\) are the signed parameters on the two straight chords at the
crossing of the projected arcs. For a spoke the only possible crossing
hull edge is the pair opposite it in the two incident faces of \(T\).
For an edge of \(R\setminus C\) the same conclusion follows from the
quadrilateral disk. Its four sides are genuine hull edges, its interior
contains no further point, and it is strictly convex in central projection.
Its two triangulations use the two diagonals. In particular these bounds
do not concern an omitted diagonal of a marked crossing, which is outside
\(R\).

Let \(x_-,x_+\) be the ends of the missing edge, and \(y_-,y_+\) the ends of
the crossing hull edge. The first stage of the [energy check](audit.py)
proves, for either sign,
\[
      x_-\cdot y_\pm+x_+\cdot y_\pm < 1.511.                  \tag{1}
\]
Eleven groups are excluded on the preliminary product intervals alone.
For the remaining 32 groups there are two comparisons per group, allowing
subdivision. For a sum \(r+s\ge1.511\) raise the individual lower bounds
to \(1.511-.7915=.7195\). Add a nonnegative multiple of
\(1.511-r-s\) to the lower comparison. The exact numerical check is
described in Section 5.

Write \(D=|d|\), \(b=.7915\), \(m=.7555\). The earlier chord argument
gives squared norms
\[
 P=\tfrac12(1+p+(1-p)a^2),\qquad
 Q=\tfrac12(1+q+(1-q)d^2),\qquad P\le Q.
\]
For the nearer end of the hull chord the weighted mean of its two side
products with weights \((1\pm a)/2\) is at least \((P+D)/(1+D)\).
By (1) the ordinary mean is less than \(m\), and the larger product is
below \(b\). Thus
\[
 \frac{P+D}{1+D}<m+(b-m)|a|.
\]
If \(p\ge p_0\) put \(u=(1+p_0)/2\). Since \(P\ge u+(1-u)a^2\), completing
the square gives the following improvement of any bound \(D\le d_0\),
\[
 D<\frac{m-u+(1+d_0)^2(b-m)^2/(4(1-u))}{1-m}.
\]
At \(p_0=.44\) three applications give .154, .1515 and **.15147**.
On the other hand \(p\le2Q-1<.44+.56D^2\). A further application
at \(p_0=.4498\) contradicts this inequality. Also
\(q\ge1-.56/(1-D^2)>.4268\).

For either end of the missing contact the sum of its products with
the hull endpoints, weighted by \(1\pm d\), is at least
\(1.44-.56|a|\) by the [row inequalities](../core/GEOMETRY.md#4-identifying-the-only-possible-flip).
Using \(b\) on one side at a time gives on the other side
\[
 t\ge b-\frac{2b-1.44+.56D}{1-D}>.523.
\]
[hull.py](hull.py) checks these constants as rationals.

## 2. Simultaneous omissions and genuine hull edges

For further comparisons round out to \(p<.450\), \(q\ge.426\) and
side products at least .522. These are simultaneous consequences of
Section 1. The original cases and slots for which one missing spoke is
still possible are as follows. Slots are lexicographic unordered-pair
indices in the original record after minimization over the verified
record automorphisms.

| Case | Remaining slots | Number of possible omissions per row |
|---|---|---|
| 3 | 20, 44, 74, 90, 105, 112 | 9 |
| 7 | 43, 80, 144, 150 | 7 |
| 8 | 1, 79, 151, 204 | 8 on indices 4, 19, 27, 48, 56, 71 and 6 on the other indices |

A missing spoke requires the unique replacement across its two incident
triangles. Two spokes bounding one triangle cannot both be missing
because their replacement chords would cross there. For every other
pair, group all transported domains as below. Of 289 groups before
single-spoke tests, only 57 require a two-spoke comparison. For each of
these, every leaf in the archive gives a contradiction. This proves
at most one omission in each hull triangulation.

To pass to genuine hull edges, suppose two distinct edges of \(C\)
were absent from the edge set of the polyhedron. Those crossing facet
boundaries are absent from every triangulation. Any remaining one is
a diagonal of a flat polygonal facet. In separate facets choose
triangulations avoiding the specified diagonals independently.
In one facet the two diagonals cannot cross since \(C\) is plane.
There is a vertex of the facet incident to neither diagonal. This is
automatic in a polygon with at least five vertices, and a quadrilateral
cannot contain two noncrossing distinct diagonals. The fan at that
vertex avoids both. Thus both edges would be missing in a single hull
triangulation, a contradiction.

## 3. A simultaneous support inequality in the original triangulation

Consider an edge \(uv\in R\) of product \(p\) with opposite vertices \(z,z'\)
in \(T\). For one of the two faces, let \(r=u\cdot z\), \(s=v\cdot z\),
\(x=r+s\), \(g=r-s\) and
\[
 F(x,g)=1-p^2-\tfrac12(1-p)x^2-\tfrac12(1+p)g^2.
\]
With \(y,g'\) for the other face define
\[
 H_{uv}=\frac{x-1-p}{\sqrt{F(x,g)}}+
         \frac{y-1-p}{\sqrt{F(y,g')}}.
\]
If the edge belongs to a supporting plane, then \(H_{uv}\le0\).
Indeed the normal scaled to have product one with \(u,v\) has the form
\((u+v)/(1+p)+\lambda n\) with \(n\) a unit normal to the two vectors.
The signed heights of \(z,z'\) are \(\sqrt{F(x,g)/(1-p^2)}\) and
\(-\sqrt{F(y,g')/(1-p^2)}\). Apply the two support inequalities
and eliminate \(\lambda\).

Otherwise the edge is missing. In the only case needing an upper estimate,
one numerator is positive, say \(h=x-1-p>0\). By (1),
\(p+h<.511\) and \(|g|\le2b-x\). Resolve \(z,z'\) along the unit direction
of \(u+v\). Their angles to that direction have cosines
\(x/\sqrt{2+2p}\) and \(y/\sqrt{2+2p}\), and their sum is at least
\(\arccos q>\arccos p\). The first angle is less than half of
\(\arccos p\). Consequently
\[
 y\le px+\sqrt{(1-p^2)(2+2p-x^2)}<1+p .
\]
For the second, negative term put \(g'=0\) for an upper bound. The
resulting function of \(y\) is increasing, with derivative of sign
\(2-y\). Therefore the displayed bound on \(y\) suffices.

[sector.py](sector.py) uses the interval endpoints in \(p,h\) and
integer square roots to round the first denominator down and the
second up. If the upper bound on \(y\) is above the lower endpoint
of \(1+p\), it uses zero for the second term.
[The check](sector.log) proves \(H_{uv}<.0245\) on 2,522 terminal
boxes. With Section 2 this gives the single simultaneous inequality
\[
                  \boxed{\sum_{e\in C}(H_e)_+<.0245.}
\]
In particular a comparison that charges nonnegative support multipliers
on \(C\) need only pay .0245 times their maximum. For the 28 outer
edges the sharper nonpositive signs are already available.

## 4. Hull lists and search diagnostics

[atlas.py](atlas.py) checks the eligible spoke and opposite pair in
each row and considers the five independent quadrilateral choices.
For each it allows zero or one of the remaining spoke replacements.
It tests the known degree and common-neighbor conditions on triangulated
hulls and computes the [canonical code](../coupled/topology.py) from a
traversal of the faces. The [output](atlas.json) stores
\([\mathrm{spoke},\mathrm{replacement},\mathrm{slot}]\) under
`possible_omissions`. Each bit of `hull_words` indexes the corresponding
entry of `diagonals`. The words are a relaxation of the admissible choices.
The 483 individual row-spoke possibilities and 74 graph codes in
[the log](atlas.log) carry no claim of realizability.

On the candidate row 8/0, the remaining possible omissions are 1–14,
3–13, 4–15, 5–12, 9–13 and 15–18. During numerical discovery, preliminary
pooled fits on the 14 outstanding single-spoke positions fell short of
the ceiling by about .012 to .029 in energy units. The weakest were
case 3 slot 105, case 8 slot 151 and case 3 slot 74. These are diagnostics
of the relaxation only. No such negative score enters a proof of
exclusion. The argument does not show that all 52 edges belong to the hull.

## 5. Arithmetic and replay

After the [core replay](../core/replay.sh) in the same Worldstream
scratch copy run `WORKERS=6 bash frame/replay.sh`. The [build](build.sh)
regenerates the two integer kernels in a private build directory,
and [kernels.py](kernels.py) verifies the hashes of the existing tables.
The [energy replay](check.log) took 107.62 seconds with six workers,
excluding compilation and the small separate sector and atlas checks.
It used 400 strict comparisons. The least positive excess over \(U\)
on a comparison domain was bounded below by .000006382335.

The [patch](patch.py) pins the generated source of the
[earlier checker](../continuum/PROOF.md#3-the-lower-bound-evaluated-at-a-node)
by digest. On a side-sum test add
\(\lambda(H-r-s)\), where \(H=1511000/10^6\) and
\(\lambda=\mathtt{lp}/2^{24}\ge0\), in the same units as the original
scaled comparison. The integer representation of the constant adds
\(\lfloor\mathtt{lp}\,1511000\,2^{28}/10^6\rfloor\), using a
signed 128-bit product. At the two indicated pairs subtract
\(\mathtt{lp}\) from the degree-one coefficient. This prices the two
products exactly since \(P_1(t)=t\). The coefficient change is bounded
by \(2^{24}\), and all existing coefficient and size checks still
apply after the change. The original interpolation bounds and the
other terms in the comparison are unchanged. Every other leaf explicitly
sets the multiplier to zero.

[The archive](cover.xz) consists of triples with type, group key and
proof. A key gives the flag for an additional diagonal, the case and
one or two original record slots. All 210 intervals are transported by
one and the same permutation. Grouping by the least sorted slot tuple
and taking a coordinatewise hull enlarges each represented domain.
The old [interval implications](../continuum/PROOF.md#2-propagation-within-each-product-box)
apply to these supersets. The four types are checked in order.

| Type | Obligation | Groups | Comparisons |
|---|---|---:|---:|
| single | Initial contradiction for one missing contact | 11 | 11 |
| sums | Both side sums in (1) | 32 | 193 |
| narrow | Further single-spoke tests after (1) | 8 | 10 |
| double | Every remaining simultaneous pair | 57 | 186 |

A sum proof holds two trees. All other proofs hold one tree.
A branch with slot and cutoff in millionths uses a strict upper cut
on the left and a closed lower cut on the right. A leaf
\([\mathrm{tag},\mathrm{cap},\mathrm{price},x]\) uses the old 96- or
156-point grid and the stated price. An empty leaf requires a
contradiction in interval propagation. The [verifier](audit.py)
requires coverage of every necessary group and a strictly positive
return at every nonempty leaf. No optimizer is called during replay.
