# Six boxes on 3/77 and 55 genuine hull edges

Use the [58-representative theorem](../flux/README.md), the [hull bounds](../frame/README.md)
and the [original intervals](../core/states.py). Products are
\(t_{ij}=Y_i\cdot Y_j\), and the comparison ceiling is \(U=167.6416224\).
The labels below are the main labels in [chart.json](../joint/chart.json).

**Conditional theorem.** Suppose a global minimizer has 59 contacts.
It belongs to case 3, index 77 or case 8, index 23. Both have the same
contact graph \(G\) and the same 55 uncrossed contacts \(R\). All **55**
are edges of the convex hull. Every other contact lies on one of two
pairs of crossing diagonals, in the quadrilaterals 7–11–16–17
and 16–17–20–19. The hull has 34 fixed triangular facets. In each
quadrilateral the hull can have two further triangular facets or one
flat facet. A triangulation of the hull uses only contacts.

We write \(x=t_{0,2}\) and \(y=t_{0,15}\). All 53 other products on
\(R\) are at least .501. The two exceptional pairs are opposite
spokes in the link of vertex 0, and satisfy
\[
   \boxed{.950\le x+y<1.120.}
\]
Thus \(x,y<.68\), at least one is at least .475, and at least one
is below .56. All 42 contact triangles have plane height greater than
.81338. At most two of the 42 have height at or below .81815.

The [first cover](residual.json) contains 11 boxes on 3/77 and
54 boxes on 8/23. The [simultaneous exchange](intersections.json)
reduces the 11 to **six boxes**, each with its own [checked lower
bound](six.log). These 60 subdomains still require exclusion.
The other 56 representatives of the preceding result are outside
this calculation. **Global optimality remains open.**

## Why the hull follows

If one of the 55 uncrossed contacts were absent from a projected hull
triangulation, [the omission theorem](../frame/README.md) would give
product below .4498. Its unique opposite chord in the selected
triangulation \(T\) would have product above .4268, and all four sides
would have products above .523. The .501 floors rule this out on the
53 stated edges. For each of 0–2 and 0–15, the computation rules out
those simultaneous bounds on every box of the cover. This includes
the case of a contact that is a diagonal of a flat facet, since a
triangulation of that facet can avoid the given diagonal.

The 55-edge plane graph has 34 triangles and the two quadrilaterals
above. Each empty triangular disk must be a triangular facet since
all three boundaries are genuine hull edges. The only choices for
triangulating the remaining two disks are their respective diagonals.
Use bit 0 for 7–16 or 16–20 and bit 1 for 11–17 or 17–19.
The [full graph comparison](check.py) uses the [face traversal](../coupled/topology.py)
to check types 8, 3, 3 and 8 for the words 00, 01, 10 and 11.
These types concern the hull. The selected \(T\) retains the original
larger-product rule at a marked crossing. For every \(e\in R\) the
[hinge support residual](../frame/README.md#3-a-simultaneous-support-inequality-in-the-original-triangulation)
is strictly negative. Choose a supporting plane whose intersection with
the hull is the edge, so both off-edge support inequalities are strict.

## Positive comparisons and the retained domains

[check.py](check.py) reads [cover.xz](cover.xz), binding each original
case and index to its record and digest of all 210 starting intervals.
It checks that the two indices are exactly the remaining assignments
with 59 contacts. The initial cover has the split and leaf conventions
of the [earlier exclusion trees](../coupled/README.md), with one
additional leaf marked `O`. A path to this leaf specifies a retained
subdomain. At a split use the lower child for a strict upper cut, and
the upper child for its complement on **every** image under the
permutations preserving the current box. If some image falls on the
low side, relabel the tuple to that child. As before, the current
box fixes the side of .44 on every pair. Thus this relabelling
preserves the contact pattern and its selected triangulation.

For each retained path, test any possible violation of a .501 floor.
On the two exceptional edges first impose the weaker strict upper
bound .450. In the individual omission test also impose the three
geometric restrictions above. The comparisons use half-open interval
endpoints in millionths. A closed lower bound on the opposite pair
or a side safely relaxes its strict bound. A group can also be handled
by taking the coordinatewise hull of the cut boxes and proving a
single inequality on that larger domain. The checker reconstructs
every required group, verifies the complete trees and only then
publishes the retained intervals with the proved floors and the
[previous propagation](../continuum/PROOF.md#2-propagation-within-each-product-box).

| Case | Index | Initial strict comparisons | Additional strict comparisons | Retained paths |
|---|---:|---:|---:|---:|
| 3 | 77 | 638 | 59 | 11 |
| 8 | 23 | 495 | 61 | 54 |

[The verification](replay.log) used 731 integer grid and 522 directed
adaptive comparisons. The least excess above \(U\) on any tested domain
was at least .000000931641. A retained path asserts only a possibility
under the necessary conditions. It supplies no witness to feasibility.

## The sum of the two opposite spokes

The [affine checker](polar.py) tests the two contradictions
\(x+y<.950\) and \(x+y\ge1.120\). Use the original record order, with
the two slots determined by the row permutation. For a strict upper
cut \(x+y<h\), intersect each interval with the strict upper bound
\(h\) minus the other lower endpoint. For a closed lower cut
\(x+y\ge h\) use the closed lower bound \(h\) minus the other upper
endpoint. Apply the previous propagation, including after any further
split. These splits use one pair at a time with the original strict
upper and closed lower convention.

On the lower tail add a nonnegative multiple of
\(1000x+1000y-950\) to the lower comparison. On the upper tail use
\(1120-1000x-1000y\). These terms are nonpositive under their
respective assumptions. The old [affine kernel](../flux/priced.py)
adds the exact signed linear prices to the degree-one terms and prices
the constant once. The multiplier is the stored nonnegative integer
in the existing units of \(2^{-24}\). It is checked against the
coefficient limit before conversion. [The archive](polar.xz) covers
every remaining tail in order, keyed by case, index, path and threshold.
[The replay](polar.log) checks 137 lower-tail comparisons on 18 paths
and 34 upper-tail comparisons on 34 paths.

## Why 11 boxes give six intersections

On case 3, index 77 the following involution \(p\) lists old vertices
in new order.
\[
 (0,4,15,8,1,18,13,19,3,10,9,20,14,6,12,2,17,16,5,7,11)
\]
It preserves \(T,G,R\), both marked pairs as a set, and the selection
of one diagonal in each. It exchanges \(x,y\). The [checker](symmetry.py)
conjugates it into the original record and verifies membership in the
record group, preservation of the initial intervals, the exact change
set and all intervals after the [contact refinement](../continuum/CONTACTS.md).
Consequently, a global minimizer in this assignment and its image both
satisfy the necessary individual bounds used by [states.py](../core/states.py).
These bounds are universal on the exact assignment. A bound that used
an additional choice of labels, such as the maximized switch score, would
require separate justification.

It is important that a path to a retained leaf keep these labels. At
each split on the eleven paths, the checker verifies that every record
permutation preserving the current box fixes the split slot. Hence a
tuple reaching a retained leaf follows the actual sides of the cuts.
Any discarded sibling is excluded in full. Subsequent contact tests
on the retained box exclude events without relabelling the remaining
tuple. Thus both versions must lie in the union of the eleven boxes.

Let \(B_a\) be box \(a\) in the original order of the 11 paths. Test
all \(B_a\cap pB_b\). Of 121 ordered pairs only eleven have a
nonempty coordinatewise intersection. Applying \(p\) interchanges
the two indices, so we may require \(a\le b\). This gives

| Subdomain | Pair of original boxes | Checked lower bound on \(E-U\) |
|---:|---|---:|
| 0 | 0, 3 | −.003828048546 |
| 1 | 1, 2 | −.004995421961 |
| 2 | 4, 4 | −.005677124427 |
| 3 | 5, 9 | −.002637880424 |
| 4 | 6, 8 | −.002984716367 |
| 5 | 7, 10 | −.004032801474 |

These are [signed comparisons](six.py) using [six vectors](six.xz).
The conditional lower bound on case 3/77 is
\(E\ge167.635945275573\). Every listed margin is negative.
In subdomain 2 one may also impose \(x\le y\), choosing the order
before selecting an exterior trigger. The six subdomains in this order
all give \(x<.546\), \(t_{1,14}\ge.546\), \(t_{3,12}\ge.566\),
\(t_{8,14}\ge.559\) and \(t_{11,12}\ge.581\).
[The log](symmetry.log) gives the other improvements. No symmetry of
an unknown tuple is assumed.

## Support heights

For each contact triangle of products \(a,b,c\) let \(F\) be its
three-by-three Gram matrix. Proving \(F-h^2\mathbf1\mathbf1^T\succ0\)
puts the affine plane at distance greater than \(h\) from the origin,
by taking an affine combination of the three vertices of least norm.
The [integer check](domains.py) tests the principal minors at all eight
corners of each interval box. The positive definite cone is convex,
and the matrix is affine in the three products. For \(h=.81338\)
this works for all 42 contact triangles. For \(h=.81815\) it works
whenever the triangle contains neither exceptional pair or its
exceptional pair has product at least .475. The sum bound allows at
most one product below .475, and it occurs in only two triangles.

## Using the cover

For 3/77 use [intersections.json](intersections.json). The field
`intervals` is the raw intersection in the main labels.
`record_intervals` applies the recorded permutation followed by the
usual justified propagation. Keep the sum constraint separately. For
8/23 use the 54 entries in [residual.json](residual.json). Each row is
\([\mathrm{case},\mathrm{index},\mathrm{entries}]\), with each entry
holding its path and all 210 intervals in main chart order. The
subdomain number is its zero-based index in this list. Keep the
permutation and the entire interval box together. A proof covering
the broader original domains remains valid if a different strategy
for the two assignments is preferred.

[domains.py](domains.py) applies the polar sum projections and
reconstructs the two exterior events with the 33-product recovery map.
For 3/77 index the six intersections, and for 8/23 index the 54 retained
paths. The field `may_order_le` on the self-pair gives the two edges
in the order of the optional inequality after transport. All 60 boxes
remain nonempty after the basic polar projections. In each branch
there are up to 480 transported rows before individual interval cuts.
See [the controls](domains.log) for the nonempty counts.

## Worldstream replay

After [the balance replay](../flux/replay.sh) in the same project
scratch directory, use the existing Python environment and run

~~~bash
WORKERS=6 bash crown59/replay.sh
python3 -B crown59/domains.py --case 3 77 --subdomain 2 --branch 0
python3 -B crown59/domains.py --case 8 23 --subdomain 19 --branch 1 --band outer
~~~

[The complete replay](all.log) took 48 seconds with six workers, given the compiled kernels and tables from the previous checkpoint. It uses the original two scalar grids, the
adaptive verifier and the affine grid modification. The first two
stages require 1,424 positive comparisons in total. The six additional
signed bounds quantify the remaining gap on 3/77. There is no new
claim about the global lower endpoint, and the 59-contact case remains
open.

The [optional proposal engine](search/adaptive.py) starts from the
[existing numerical search](../coupled/SEARCH.md). It samples each
three-product face on a coarse grid, retains several low local minima,
and refines their neighborhoods by dyadic subdivision. Only a proposed
factor vector leaves this procedure. The original signed verifier
determines the bound. To try to improve one of the six vectors in
a separate scratch copy after the earlier search builds, run

~~~bash
bash crown59/search/build.sh
python3 -B crown59/search/resume.py 2
~~~

The optional search writes proposals under `crown59/build/`.
Archive paths, pivots, numerical stopping decisions and optimizer
iterations have no role in the sign checks.
