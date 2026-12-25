# At most one crossing and a common graph on the actual hull

**17 December 2026. Global optimality remains open.** Use the
[previous strict reduction](../strict/README.md), the normalized
Coulomb energy \(E=\sum_{i<j}(2-2x_i\cdot x_j)^{-1/2}\) on 21 unit
vectors, and the trial ceiling \(U=167.6416224\). Write \(t_{ij}=x_i\cdot
x_j\). As before, a contact means \(t_{ij}\ge .44\). Let \(G\) be
the contact graph, \(R\) its uncrossed contacts, and \(T\) the
earlier selected spherical triangulation. A crossing refers to
the interiors of the minor great-circle arcs of contacts.

[Force comparison](FORCE.md) · [Hull proof](../whole/README.md) · [Remaining cases](live.json) · [Worldstream checks](verified.log) · [Handoff](../HANDOFF.md)

## 1. Conclusions at a global minimum

* There are **at most 58 contacts** and **at most one crossing pair**.
  With 58 contacts only one abstract graph remains possible.
* If two contacts cross, their products \(p\ge q\) satisfy
  \(p+q<.940,\ p<.500,\ q<.470\).
* **Every pair at angular separation at most \(60^\circ\) is a genuine
  edge of the Euclidean convex hull.** In fact each such pair is a
  contact, cannot be crossed by any other contact by the preceding
  bound, and cannot be missing from a hull triangulation by the
  [omission theorem](../frame/README.md). A diagonal inside a flat
  facet could be avoided by a triangulation of that facet, so it
  would not suffice for this conclusion.
* With appropriate labels there are **54 specified genuine hull edges**
  which are also uncrossed contacts. The hull has 32 fixed triangular
  facets and three remaining quadrilateral disks. Every triangulation
  of the actual hull has one of the three types 3, 7 and 8. This
  holds throughout the exterior, without any spoke-floor hypotheses.
  With 58 contacts at least **55** uncrossed contacts are genuine
  hull edges.

The 56 incoming assignments now reduce to 50. Of the 50, exactly 22
have a crossing in the prescribed contact diagram. The remaining
28 have none. Survival is a statement about a necessary list. It
provides no realization of a stationary configuration.

## 2. Six complete exclusions

The [new calculation](FORCE.md) uses stationarity to price an ordered
pair of points without introducing new integration or search variables
in the lower comparison. For any third point it bounds the two mixed
terms from below by separate functions on the three product slots.
The error is a sum of two squares which vanish to first order at
freely chosen centers. This tests whether a box can contain a
*stationary* tuple of energy at most \(U\).

Each row below is a complete exclusion in conjunction with the earlier
cover. Indices always refer to the [original assignment list](../continuum/open_patterns.json).
The last column is a positive lower bound on the excess over \(U\) at
a hypothetical admissible minimizer, in units of \(10^{-12}\), rounded
down. It applies to the newly checked leaves.

| Assignment | Map | Incoming domains | New comparisons | Using the force identity | Excess in trillionths |
|---|---:|---:|---:|---:|---:|
| 8/71 | 145 | 21 | 183 | 52 | 710,701 |
| 8/72 | 145 | 19 | 192 | 57 | 129,587 |
| 3/77 | 92 | 6 | 58 | 54 | 714,038 |
| 8/23 | 92 | 54 | 101 | 101 | 1,466,377 |
| 3/4 | 24 | 1 | 1,234 | 97 | 85,812 |
| 7/2 | 24 | 1 | 794 | 93 | 2,325,655 |

**58 contacts and two crossings.** [traverse.py](traverse.py)
reconstructs the open paths of [the incoming trees](../strict/maps.xz)
before adding the .501 side cuts. For each of these 40 original
depth-14 boxes the [new subtree](cross58.xz) matches the path and
digest of the 210 endpoints. Branches above the open boxes were
already covered by the strict proof. Reusing the larger boxes gives
coverage regardless of the order in which the later side cuts were
imposed. [The replay](checked58.log) checks all 375 terminals.

**59 contacts.** The [previous polar proof](../crown59/README.md)
gives six intersections in 3/77 and 54 domains in 8/23.
[crown.py](crown.py) matches the 60 entries in [crown3.xz](crown3.xz)
and [crown8.xz](crown8.xz). The starting boxes use the previously
proved polar-sum projection and the original propagation, with an
optional further projection. [polar.py](polar.py) imposes
\(.950\le t_{0,2}+t_{0,15}<1.120\) on the two slots. For the self-pair
in subdomain 2 of 3/77 the earlier involution allows
\(t_{0,2}\le t_{0,15}\), hence \(t_{0,15}\ge.475\). This choice is
made before any subsequent cuts. At a split both children keep the
same labels. The sum and order are used only for interval restrictions.
The [3/77 replay](checked3.log) and [8/23 replay](checked8.log)
leave no open domain of either assignment.

**58 contacts and one crossing of map 24.** The [last two trees](single.xz)
start at the [mandatory assignment intervals](../core/states.py)
in original record order. [single.py](single.py) checks the record
bytes, endpoint digest and complete coverage. [The replay](checked1.log)
uses 1,371 integer grid, 467 adaptive and 190 new force comparisons.
Thus both ways for the remaining map 24 to occur have been excluded.

For the first and last pairs of trees, the [earlier orbit split
rule](../coupled/README.md#what-is-checked) applies. At a cut \(t<c\)
test one lower child. If no image of the specified slot under a record
automorphism preserving the current box has product below \(c\), the
upper child may impose all complementary lower bounds. Otherwise
relabel to enter the lower child. The contact pattern is fixed by the
intervals. The force identity holds after every relabelling.
The verifier [law.py](law.py) delegates the old terminal tags to
the prior verifiers. Every nonempty terminal has to give a strictly
positive lower bound. No fitted force vector enters as a hypothesis.

## 3. What remains at 58 contacts

The [updated enumeration](frontier.py) reconstructs the complement
in the original 390 assignments and checks the labelled orbits.

| Family | Previous representatives | Now | Labelled now |
|---|---:|---:|---:|
| 3 | 24 | 22 | 42 |
| 7 | 10 | 9 | 14 |
| 8 | 22 | 19 | 58 |
| Total | 56 | **50** | **114** |

There are 13 remaining codes for \(R\) and 19 for \((R,G)\). With
\(W\) inserted noncontact diagonals and \(M\) crossing pairs,
\(M\le1,\ W+M\le3,\ W+2M\le4\). If a marked crossing occurs with
three quadrilaterals, the sole remaining map code is 146.

| Number of contacts | No crossing | One crossing |
|---:|---:|---:|
| 54 | 6 | 0 |
| 55 | 11 | 0 |
| 56 | 8 | 8 |
| 57 | 3 | 12 |
| 58 | 0 | 2 |

The two rows at 58 contacts are **3/10** and **8/2**. Both use
[map 55](../continuum/maps.json). The ten degree-five vertices
induce three paths with 1, 4 and 5 vertices respectively, counting
an isolated vertex as a path of size one. This distinguishes the
graph from the eliminated map 24, whose corresponding sizes are
1, 3 and 6. The two rows for map 55 encode different selected
triangulations. Either diagonal can be selected in a tie.

In both rows 1–5 is an additional genuine hull edge in the original
chart. To check this, suppose a hull triangulation omitted the
uncrossed contact 1–5. Use the [new omission bound](../whole/README.md)
on the product, its opposite pair and all four sides. Add the
nonpositive price given there with the stored nonnegative multiplier.
[pole.py](pole.py) uses the same fixed-label splits and directed
checks as the hull proof. The [additional certificate](pole.xz)
covers both rows with [272 positive comparisons](polecheck.log).
The guaranteed adjacent ring contacts are distinct from this
polar contact. This proves the 55-edge conclusion for 58 contacts.

## 4. A bound on the sum of the crossed products

Use record order. The selected edge of a marked pair has the larger
product \(p\), allowing a tie, and \(q\) is the corresponding omitted
product. Assume \(p+q\ge.940\). Then \(p\ge.470\). Also
\(p\ge.940-\sup q\) and \(q\ge.940-\sup p\). Apply these constraints
and the earlier interval propagation at the root and after any split
in the proof. Only the two complementary cuts on a single slot are
used at a split. No change of labels is needed.

[diagonals.py](diagonals.py) checks the marked edge against the original
opposite-pair table. In coefficient units of the [integer
kernel](../strict/README.md#3-quantitative-bounds-for-all-minimizers),
add the term
\[
                        w(940-1000p-1000q)
\]
for a positive integer \(w\). It is nonpositive under the assumption.
The three affected coefficients are exact integers, guarded by the
original limits. The constant is charged once. [The 22 trees](sum.xz)
give [1,022 positive comparisons](sum-check.log), excluding the assumed
sum. Thus \(q\le(p+q)/2<.470\), and \(q\ge.44\) gives \(p<.500\).
Retain the sum inequality as well as both individual bounds.

### A quadratic restriction on the four sides

Here is a separate analytic consequence of the crossing geometry.
Write the two diagonal pairs as \(x_+,x_-\) and \(y_+,y_-\) and the
four rim products as \(s_{\sigma\tau}=x_\sigma\cdot y_\tau\).
Set \(a=.44\). Then
\[
 \sum_{\sigma,\tau}(s_{\sigma\tau}-a)^2
 \ \ge\ .3136+.463(p+q-.88)+.683(p-a)(q-a).                     \tag{3}
\]
Equality at the first constant is attained by the symmetric square
at \(p=q=.44\) in the four-point problem. The inequality alone
does not certify such a square in a minimizer.

To prove (3), take convex weights \(\alpha_\pm=(1\pm u)/2\)
and \(\beta_\pm=(1\pm v)/2\) giving the same direction at the crossing,
as in [the rim comparison](../prune/RIM.md). Reverse the endpoints
of each pair if needed to have \(u,v\ge0\). Write
\(P=(1+p)/2,\ Q=(1+q)/2,\ A=P+(1-P)u^2,\ B=Q+(1-Q)v^2\).
The weighted averages \(\bar x,\bar y\) have norms \(\sqrt A,\sqrt B\).
Taking the product of \(x_+\) with \(\bar y\) gives
\[
 .7915 > \sqrt B\frac{P+(1-P)u}{\sqrt{P+(1-P)u^2}} .
\]
The ratio increases with both arguments on \(.72\le P<1\),
\(0\le u<1\). After multiplying by the positive denominator cubed,
the derivative in \(u\) is \(P(1-P)(1-u)\), and the derivative in
\(P\) is \((1-u)^2(P-(1-P)u)/2\). Using \(B\ge.72\) and
the [rational constants check](diagonals.py) gives
\(u<.307\), and likewise \(v<.307\).

Now \(\sum\alpha_\sigma\beta_\tau(s_{\sigma\tau}-a)=\sqrt{AB}-a\).
Its square is at least \((A-a)(B-a)\) because the difference is
\(a(\sqrt A-\sqrt B)^2\). Cauchy–Schwarz gives
\[
 \sum_{\sigma,\tau}(s_{\sigma\tau}-a)^2\ge
 \frac{A-a}{\sum\alpha_\sigma^2}\frac{B-a}{\sum\beta_\tau^2}.
\]
The first factor equals
\(1-a+(p-a)(1-u^2)/(1+u^2)\).
The coefficient of \(p-a\) exceeds .827, and the second factor has
the same estimate with \(q,v\). Multiplication gives (3).

## 5. Joining the contact and hull conclusions

The [independent hull proof](../whole/README.md) gives a labelling in
which the 52 contacts of \(C\) are genuine hull edges. On 3/0 only,
first apply the specified automorphism of the joint assignment if
needed. The joint box, \(T,G,R\), and the assignment hypotheses are
then again valid. For every other remaining row the main labels
already have this property. In these labels two adjacent contacts on
the ring \(6,7,16,20\) are genuine. A permutation of \(C\) puts
them on 6–7 and 6–20, giving \(H\). Classifying the eight fillings
of the three remaining quadrilateral disks gives types 3, 7 and 8
for triangulations of the actual hull. Each has degrees from four to
six and at most one vertex of degree four.

The last permutation can differ from the permutation moving the
exterior pivot. For the [export](frontier.py), choose the \(C\)-intact
labels first and then the exterior pivot as in the
[previous reduction](../strict/README.md#two-pivots-with-matching-cutoffs).
In event labels the 52 fixed pairs are guaranteed genuine. The
additional ring pairs are given by `ring_options`, with a separate
map `hull_to_event` for each possible set. Preserve each alternative
as a whole. In particular no claim that every member of \(R\) is
a hull edge is needed. The angular support residual in the
[original selected triangulation](../frame/README.md#3-a-simultaneous-support-inequality-in-the-original-triangulation)
is strictly negative on each genuine hull edge that belongs to
that triangulation. One can choose a supporting linear functional
maximized only at the two endpoints.

[The updated list](live.json) has 348 placements per branch in
each of the outer and middle bands and 96 per branch in each of
the extended and near bands. [labels.py](labels.py) checks all 2,080
nonempty placements before quotienting by the assignment stabilizers.
All 15 previous narrow-band assignments are still open. Full coverage
requires excluding the exterior in every band, including the exterior
of 8/0, or giving a different proof of entry. The current computation
does not close the theorem.

## 6. A smaller global energy interval

The new rigorous interval is
\[
 \boxed{167.6326234701<E_{\min}<167.641622399270442}.
\]
The lower endpoint rises by .0009907100 from the
[previous calculation](../strict/README.md#3-quantitative-bounds-for-all-minimizers).
The upper endpoint is the [earlier trial value](../advance/competitor.log).
The difference between the endpoints is .008998929170442.

Existence of a minimizer and the preceding exclusions suffice to
restrict the lower-bound calculation to the 50 remaining assignments.
In particular, this conclusion uses conditions necessary at a global
minimum. It does not assert that every configuration outside a chosen
labelling has been tested by the new signed trees.

[lower.py](lower.py) traverses the old signed cover, including the
[previous replacements](../strict/update.xz), in its original
order. It preserves the rule that a split may use only the record
automorphisms preserving the current box and reimposes the earlier
universal restrictions at the same stage as before. On the 50 rows
there are 6,842 initial pieces. The [new packet](energy.xz) makes
2,258 substitutions. In 154 of these a short tag `R` suffices.
For a former adaptive comparison it requests greater subdivision
depth. For an integer vector \(v\) with \(m=v_{991}>0\), it proposes
the harmonic numerators
\[
       \operatorname{sgn}(v_i)\left\lfloor
       \sqrt{2^{44}v_i^2/m}\right\rfloor
\]
and uses \(\lfloor2^{34}v_i/m\rfloor\) on the other entries.
Set the unused budget and degree coordinates to zero and remove
strong-edge multipliers lacking the necessary unique opposite.
This conversion just proposes another witness. The new directed
checker establishes its actual bound, regardless of the previous score.

The other substitutions are new witnesses or trees. Every final
nonempty leaf is checked, yielding 7,742 grid, 1,263 adaptive and
57 angular comparisons. Add \(U\) to the minimum signed excess,
treated as an exact rational, and round strictly down to ten
decimal places. The [output](energy.json) lists family, index,
lower endpoint in ten-billionths and incoming path, with hyphens
separating the earlier stages. The [weakest result](energy.log)
is 8/19. A negative signed excess never excludes a domain.

## 7. Replay and scope

The three independent stages use the verified previous checkpoint
and its compiled kernels. The [hull replay](../whole/verified.log)
checks 8,092 positive comparisons. The [assignment and geometry
replay](verified.log) checks 2,562 positive comparisons on the six
complete assignments, 1,022 on the sum of crossed products, and
272 on the polar contact, as well as the finite and arithmetic
controls. The [energy replay](energy.log) checks the optional
9,062 signed comparisons. The time of the earlier census and
numerical discovery is additional.

[The handoff](../HANDOFF.md) describes replay modes. [The search
notes](SEARCH.md) give restart commands for the two 58-contact
assignments. These calculations are subject to independent review,
including the earlier analytic arguments, the enumeration, and the
arithmetic checkers.
