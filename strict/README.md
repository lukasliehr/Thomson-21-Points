# Two complete exclusions and four-point recovery

**16 December 2026. Global optimality remains open.** Use the [58-row
theorem](../flux/README.md) and its [prior hypotheses](../HANDOFF-balance.md).
Write \(t_{ij}=Y_i\cdot Y_j\) for 21 unit vectors and
\(E(Y)=\sum_{i<j}(2-2t_{ij})^{-1/2}\).
Existence follows by compactness, with infinite energy at a collision.
All minimizers satisfy \(E\le U=167.6416224\) by the
[earlier trial](../advance/competitor.log). We seek global uniqueness
of the [locally isolated solution](../local/PROOF.md) up to
permutations and orthogonal transformations.

[Worldstream replay](verified.log) · [Four-point proof](FORCES.md) · [Remaining cases](live.json) · [Exterior exporter](front.py) · [Handoff](../HANDOFF.md)

## 1. Complete exclusions

Keep the original family and index from
[the list of 390](../continuum/open_patterns.json). The selected
triangulation \(T\) uses the larger-product diagonal at each contact
crossing, either in case of equality. Write \(G\) for the contacts
at product at least .44, \(R\) for the uncrossed contacts, and \(C\)
for the 52 fixed pairs of the exchange graph. Both new exclusions
concern map 145 and cover full assignments.

| Family and index | Grid | Adaptive | Previous angular | Degree 11 angular | Strict lower excess over \(U\) |
|---|---:|---:|---:|---:|---:|
| 3/155 | 434 | 361 | 24 | 90 | .000000152356 |
| 8/70 | 364 | 344 | 47 | 211 | .000000501586 |

[The verifier](check.py) reads [two complete trees](strict.xz).
The roots incorporate the [earlier universal bounds](../core/states.py)
in original record order, verified by record bytes and a digest over
all 210 intervals. The [earlier split convention](../coupled/README.md)
applies. If some image under a permutation preserving the current
domain has product strictly below the cut, relabel to put it on
the lower side. Otherwise every image satisfies the closed lower
bound in the upper child. Exact contact statuses are preserved.
All 1,875 nonempty terminals have positive lower excess.

The new terminal `P` has the same proof as the
[adaptive comparison with angular quadratics](../coupled/README.md).
For every \(k\) the matrix \([P_k(t_{ij})]_{ij}\), including the
diagonal, is positive semidefinite by the spherical harmonic addition
formula. With any real matrix \(F_k\) having 21 columns the trace
of \(F_k[P_k(t_{ij})]F_k^T\) is nonnegative. Subtract it in the
lower comparison, charging its diagonal once and using the other
coefficients in the radial function. This works independently at
each order. We use 11 Legendre orders with respective row counts
\[
  12,10,9,9,7,6,5,4,3,2,1.
\]
There are 903 extra factor entries, so the first block has length
2,294. The optional 38 face blocks of 27 entries are unchanged.
All use denominator \(2^{34}\). The [lift check](high.py) reuses the
rational positivity check for the assembled angular quadratic on the
angle constraints. The [source generator](layout.py) adds the new
curvatures to the directed scalar computation. It constructs \(P_k''\)
by the rational three-term recurrence and checks that every coefficient
is exactly representable. It uses Horner evaluation in \(t^2\) and a
factor \(t\) for odd \(k\). The [controls](controls.py) compare the
compiled values and curvatures with the independent Rodrigues formula
at 459 rational points per degree. These samples supplement the
interval proof over the whole domain.

The [updated count](front.log) rechecks the full labelled orbits.

| Family | Earlier representatives | Remaining | Labelled remaining |
|---|---:|---:|---:|
| 3 | 25 | 24 | 45 |
| 7 | 10 | 10 | 16 |
| 8 | 23 | 22 | 64 |
| Total | 58 | **56** | **125** |

## 2. A common set of 55 actual hull edges at two crossings

Use main labels from [the joint chart](../joint/chart.json).
Let \(H\) be its 54 base edges. The following table gives all the
remaining double crossings. The word first selects 1–5 or 0–2,
then 7–16 or 11–17, then 16–20 or 17–19. The second member of a
pair has bit 1.

| Assignment | Contacts | Selected word | Retained subdomains |
|---|---:|---:|---:|
| 3/77 | 59 | 110 | 6 |
| 8/23 | 59 | 100 | 54 |
| 8/71 | 58 | 111 | 21 |
| 8/72 | 58 | 100 | 19 |

**In every row all edges of \(H\cup\{0\text{–}2\}\) are genuine hull
edges.** This fixes 34 triangular facets and leaves just the marked disks
7–11–16–17 and 16–17–20–19. A triangulation of the hull can have
only the two graph types 3 and 8 by the [four choices](../crown59/README.md).
The hull itself may have flat marked facets. A selected crossing
diagonal need not be the hull diagonal.

For 59 contacts this is the [59-contact proof](../crown59/README.md).
It also gives \(.950\le t_{0,2}+t_{0,15}<1.120\), both terms below
.680, and the 53 other uncrossed products at least .501. For 3/77
use the six intersections after the simultaneous exchange. The case
8/23 retains the other 54 domains.

For 58 contacts the [interval cover](maps.xz) stops at 40 open
nodes of depth 14. [maps.py](maps.py) proves all other branches
empty or strictly above \(U\). To prove the .501 floors, first
group the relevant depth-nine ancestors by their coordinatewise
envelope in the same assignment. Use the resulting larger box for
individual violations of the regular floors where available. Handle
the other regular floors on the corresponding open nodes. Only
after all 53 are imposed, test the last pair 0–15. The added cuts
use one-sided children in fixed labels. The
[763 positive comparisons](maps.log) prove that **all 54** members
of \(H=R\) have products at least .501 on the retained cover.
By [the omission bound](../frame/README.md) a missing uncrossed
contact would have product below .4498. This also excludes an
uncrossed contact contained in a flat facet as a removable diagonal.
The [40 exported boxes](regions.json) use these proved floors.

It remains to show that 0–2, which is a noncontact in the last
two rows, is a genuine hull edge. The four edges of the unmarked
disk 0–1–2–5 are now genuine hull edges. They bound the same empty
disk in the radial projection. The selected weak split must be a
positive supporting split of its corners by the
[completion lemma](../cover/COMPLETION.md). This is also the split
of the hull when the four corners are noncoplanar. Indeed a supporting
triangle on the outer side of the hull also supports the four corners
and the origin. There is only one such triangulation of the disk in
the noncoplanar case.

For a flat disk both splits are admissible. The common supporting
normal and height above .806 from the completion lemma work for
both, and the planar convex quadrilateral is triangulated by either
diagonal. In the 58-contact graph the corner 2 is intrinsic. The
only unmarked quadrilateral is 0–1–2–5. The two vertices of degree
four in \(R\) are 16 and 17. Among pairs of a corner and such a
vertex only 2 and 16 have a common contact neighbor, namely 13.
[The finite check](front.py) confirms these facts. Choosing 1–5
would therefore give an admissible weak diagonal avoiding that
distinguished corner. No such row survives. This excludes flatness
and proves the claim.

Finally, in each 58-contact double crossing both selected crossing
diagonals meet at one point, 17 or 16. **Both product comparisons
are strict.** Switching just one tied choice would give a disjoint
pair of selected crossing diagonals, allowed by the tie rule and
absent from the remaining list. Meeting or being disjoint is
preserved by any graph relabelling. The argument does not assert
these strict signs for 59 contacts.

## 3. Quantitative bounds for all minimizers

**Energy.** The new global interval is
\[
 \boxed{167.6316327601 < E_{\min} < 167.641622399270442.}
\]
The lower endpoint improves by .0016187993. The gap is below .009990.
[lower.py](lower.py) replays the [earlier signed trees](../coupled/signed.xz)
with the [previous refinements](../core/delta.xz), retaining exactly
the 56 assignments. As in the [previous proof](../core/README.md#5-optional-quantitative-improvement),
intersect with the stronger root conditions after following the old
splits. Each relabelled minimizer satisfies the universal conditions
of its assignment.

There are 3,666 incoming domains. The [replacement file](update.xz)
uses 1,652 substitutions, indexed by family, index, earlier path and
refinement path, with a hyphen between the two paths. The
[7,100 final checks](lower.log) give signed rational bounds on \(E-U\).
There are 6,182 grid, 725 adaptive and 193 angular comparisons. Add
\(U\) to the minimum and round strictly downward to ten decimal places.
The weakest row is 3/158. [energy.json](energy.json) lists family,
index and lower bound in ten-billionths. A negative margin is
insufficient for exclusion.

**Distance.** Normalize each row of the [exchange table](../bridge/saddle.txt)
to obtain \(Z\), and set
\[
 \delta^2=\sum_{i<j}(t_{ij}-Z_i\cdot Z_j)^2,\qquad
 d=\min_{O\in O(3)}\|YO-Z\|_F .
\]
Then \(\delta^2<3.30\) and \(d<.698\) in the main labels or any of
their eight transports. The [radial certificates](radius.xz) cover
the 58 incoming assignments and use no assignment-dependent choice
of labels inside a tree. For each pair let \(c_{ij}\) be the product
at \(Z\) truncated toward zero to 12 decimal places. The integer
centers are invariant under all eight permutations, as verified in
[controls.py](controls.py).

In a leaf use the nonnegative energy coefficient from the previous
integer comparison. With a positive integer \(w\), add
\[
   w\left(\rho/1000-\sum_{i<j}(t_{ij}-c_{ij})^2\right).
\]
Here \(\rho=3300\). The exact coefficients are \(2wc_{ij}\) on \(P_1\)
and \(-2w/3\) on \(P_2\), with constant
\(w(\rho/1000-70-\sum c_{ij}^2)\).
[radial.py](radial.py) rounds each coefficient down, also subtracting
one from the constant for each inexact nonconstant coefficient,
since \(|P_k|\le1\). This only weakens the lower bound. If the
integer score is \(s>0\) in the grid units, then at \(E\le U\)
\[
 \sum_{i<j}(t_{ij}-c_{ij})^2\le
 \rho/1000-s/(2^{28}w).
\]
The change in the sum of squares is at most
\(210(4\cdot10^{-12}+10^{-24})<10^{-7}\) for the exact centers.
[The 8,175 positive checks](rad-checked2.log) include this correction
and rounding up to millionths in [radius.json](radius.json).

For the last implication let \(D=YO-Z\) after optimal alignment,
\(S=\|D\|_F^2,\ M=D^TD,\ T_0=Z^TD,\ R_0=Z^TZ\).
The [alignment identities](../local/PROOF.md) give
\(S\le3\delta^2/6.99\) and
\[
 \delta^2=\operatorname{tr}(R_0 M)+\|T_0+M\|_F^2-\|M\|_F^2/2.
\]
The second moment \(R_0\succ6.99I\) is checked rationally since
row normalization cancels in each outer product. Unit rows give
\(\operatorname{tr} T_0=-S/2\), so
\(\|T_0+M\|_F^2\ge S^2/12\). Since \(\|M\|_F^2\le S^2\),
\(\delta^2\ge S(6.99-5S/12)\). The right side increases up to the
preliminary bound on \(S\) and exceeds 3.30 at \(S=.698^2\).
Consequently a noncongruent global minimizer must satisfy
\[
       .24499<d<.698,\qquad .6462<\delta<\sqrt{3.30}.
\]
The lower thresholds come from the [entry comparison](../gate/README.md).

## 4. Fifteen representatives on the extended band

The [entry proof](../venture/README.md) uses the following orbits of
products in \(C\). They are the images of one pair under the same
eight permutations throughout.
\[
 B=\mathrm{orb}(8,14),\quad A=\mathrm{orb}(3,12),\quad
 D_1=\mathrm{orb}(0,15),\quad D_2=\mathrm{orb}(6,15).
\]
Write \(b=\min_{e\in B}t_e,\ a=\min_{e\in A}t_e\). A noncongruent
global minimizer satisfies \(b<.613\) or \(a<.644\). If
\(b\ge.609,\ a\ge.641\), the same proof requires
\(t_e<.559\) on at least one of the four members of \(D_1\).
All uses are within the previous invariant envelope.

**Claim.** With both lower bounds only the following representatives
can remain.

| Family | Original indices |
|---|---|
| 3 | 0, 6, 10, 11, 59, 60 |
| 7 | none |
| 8 | 0, 1, 2, 7, 8, 12, 21, 28, 38 |

In particular two crossings force \(b<.609\) or \(a<.641\).
This statement uses the covering labels chosen above. It does not
impose the selected bounds in every alternative embedding of \(C\).

Start with the 52 ordinary assignments and the 100 double-crossing
subdomains from Section 2. For each of these 152 boxes impose the
16 spoke floors and a strict upper cut of .559 on one specified
member of \(D_1\). [focus.py](focus.py) transports all 210 intervals
to record order and uses the old propagation. There are 338 nonempty
events. [band.py](band.py) verifies the [complete exclusion trees](band.xz)
on 299 of them. Every subsequent split fixes the record labels and
uses complementary strict upper and closed lower cuts. No extra
permutations are used in these trees.

| Source | Nonempty events | Excluded events | Strict comparisons |
|---|---:|---:|---:|
| Two crossings | 130 | 130 | 147 |
| Other assignments | 208 | 169 | 7,883 |

The [8,030 checks](band-all.log) give minimum excess above \(U\)
greater than \(6.38\cdot10^{-9}\). The [remaining 39 choices](spokes.json)
are indexed by family, index, subdomain and position within
\((0\text{–}15,1\text{–}14,2\text{–}13,5\text{–}12)\).
The proof uses only completed subtrees. It provides no information
about feasibility of each surviving choice.

### Two pivots with matching cutoffs

Use a strictly increasing piecewise linear function \(F\) passing
through these knots, extended linearly at both ends.
\[
 (.44,.536125),\quad (.603,.638),\quad (.609,.641),
 \quad (.611,.643),\quad (.613,.644).
\]
If \(a\ge F(b)\) use a smallest \(B\) product as pivot \(e\).
Otherwise use a smallest \(A\) product. The previous disjunction
then implies \(t_e<.613\) or \(t_e<.644\) respectively. For instance,
in the first branch \(b\ge.613\) would force \(a\ge.644\).
In the other branch \(a\ge.644\) would force \(b>.613\).
Either choice is safe on the boundary of the two branches.

Move the whole tuple to put the chosen pivot at 8–14 or 3–12.
Keep lower bounds \(t_f\ge t_e\) on the seven other members of
its orbit. Put \(t_f\ge F(t_e)\) on the other orbit in branch 0,
or \(t_f\ge F^{-1}(t_e)\) in branch 1. This gives 15 linear
inequalities per band. These are new pivot labels. In the previous
maximum-deficit convention the [entry result](../venture/README.md)
instead removes 75 percent of both earlier near intervals.

| Band | Branch 0, 8–14 | Branch 1, 3–12 | Representatives in each |
|---|---|---|---:|
| Outer | [.44, .603) | [.44, .638) | 56 |
| Middle | [.603, .609) | [.638, .641) | 56 |
| Extended | [.609, .611) | [.641, .643) | 15 |
| Near | [.611, .613) | [.643, .644) | 15 |

The [hull proof](../flux/README.md#3-all-52-hull-edges-in-a-wider-band)
applies in all but the outer band. There at least 51 members of \(C\)
are still genuine hull edges by the [omission theorem](../frame/README.md).
In the extended and near bands one of the remaining specified
\(D_1\) products must be below .559. In the near band, if all
\(D_1\) products are at least .550, some \(D_2\) product must be
below .580. Keep the [signed angular tests](../venture/signed.json),
including the simultaneous center requirement, and the previous
[link conditions](../radii/README.md) and
[diagonal counts](../necessary/README.md) with their labelling rules.

### Removing equivalent placements

For an incoming subdomain use the subgroup of the eight permutations
which preserves its entire box and acts by a record automorphism after
conjugation by the recorded map. [orbits.py](orbits.py) checks closure,
the labelled graphs, the pairing of marked diagonals and the three
relevant orbits. There are 118 trivial groups, 32 of order two and two
of order four. A relabelling within this group takes a low \(D_1\)
index to any other in its orbit and preserves the 16 simultaneous
floors. Thus one may test **33 choices** before placing the pivot.
Alternatively first take a pivot. If a placement maps event labels
to main labels by \(p\), composition on the left by a member of this
subgroup gives an equivalent placement. Keep one per orbit.

| Band | Branch 0 placements | Branch 1 placements |
|---|---:|---:|
| Outer | 1,185 → 1,046 | 1,216 → 1,076 |
| Middle | 888 → 748 | 888 → 748 |
| Extended | 120 → 96 | 120 → 96 |
| Near | 120 → 96 | 120 → 96 |

[The check](orbits.log) compares the actual event boxes and the
exported restrictions, including the 31-variable enclosures. The
record map and the auxiliary 33-input map travel with the chosen
placement. One must use the retained row's maps in that row. The
two symmetry reductions are alternatives. Imposing them independently
on one and the same tuple could lose cases.

## 5. Remaining proof obligation

Use [the 31-variable reconstruction](FORCES.md) and the [placement
list](orbits.json) or retain the entire [transported list](live.json).
The interval tests concern stationary minimizers, so no search over
unconstrained 42-dimensional tuples is required. Each pivot projection
remains to be excluded subject to the simultaneous conditions. In
particular, **8/0 includes the proposed minimum**, so a proof of
\(E>U\) on that whole assignment would be false. One needs entry
on the surviving region or another argument that handles equality.

[replay.sh](replay.sh) verifies the extension on Worldstream. The
[handoff](../HANDOFF.md) describes the earlier inputs and modes.
The current calculations do not supply a global uniqueness proof or
a bound on the time needed to obtain one. Independent review of the
analytical arguments, checkers and prior enumeration remains necessary.
