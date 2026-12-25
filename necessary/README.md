# Diagonal counts and three-edge replacements for the 52-edge graph

Assume the [63-row result](../joint/README.md), with its selected triangulation
\(T\), contacts \(G\), uncrossed contacts \(R\), and comparison ceiling
\(U=167.6416224\). Products are \(t_{ij}=x_i\cdot x_j\).
The conclusions below are necessary conditions for a global minimizer.
**Global optimality and the four exterior exclusions remain open.**

## Results in the main labels

Use the original labels of [chart.json](../joint/chart.json). Let
\[
\begin{aligned}
 P&=\{(0,2),(1,5)\},\\
 J&=\{(6,7),(7,16),(16,20),(6,20)\},\\
 Q&=\{(8,17),(10,17),(11,17),(17,19)\},\\
 A&=\{(3,12),(3,13),(4,12),(4,15),(9,13),(9,14),(14,18),(15,18)\}.
\end{aligned}
\]
Here \(J\) is the ring about vertex 17. The ten pairs in \(P\cup J\cup Q\)
are the possible contacts outside the common 52-edge graph \(C\).

* At every crossing the larger product is **below .550** and the other is
  **below .495**. This applies in every labelling.
* At most one product on \(A\) is below **.470**. The comparison also gives
  stronger individual lower bounds on many slots.
* At least one product on \(J\) is below **.565**.
* At most one product on \(Q\) is at least **.620**.
* After a possible permutation in case 3, index 0, at most **three** of
  the eight products on \(J\cup Q\) are at least **.620**. This permutation
  preserves that row's \(T,G,R\) and all 210 intervals. Thus all statements
  in this section can be imposed simultaneously.

All five sets \(P,J,Q,A,C\) are invariant under the eight permutations in
[events.json](../joint/events.json). Applying any such permutation to the
entire tuple preserves the count conclusions. The individual record bounds
must travel with their labels.

For a polynomial version, take \(r\) from [ring.json](ring.json) on
\([-.479800,.775]\) and \(q\) from [q.json](q.json) on \([-.563719,.775]\).
For either array \(a\) and interval \([l,h]\) the polynomial is
\[
 10^{-9}\sum_{k=0}^{12} a_k T_k\left(\frac{2t-h-l}{h-l}\right).
\]
Both polynomials are at most one throughout their domains and nonpositive
up to and including .620. Hence the main labels can be chosen to satisfy
\[
 \sum_{e\in Q}q(t_e)\le1,\qquad
 \sum_{e\in J}r(t_e)+\sum_{e\in Q}q(t_e)\le3.
\]
These sums can be used as linear constraints on pair moments.

## Winding at vertex 17

Write \(a=.565,\ b=.7915,\ c=.675\).
Suppose all four products on \(J\) are at least \(a\). The crossing bounds
make them uncrossed contacts. The four edges from 17 to the ring are
already in \(C\). Every 3-cycle in \(T\) is facial, so these four triangles
occupy the entire link at 17 in ring order. Write \(r_i\) for the radial
products and \(d_i\) for the ring products in cyclic order. Set
\[
 x_i=\max(c,r_i),\quad
 \Delta_i=a-x_ix_{i+1},\quad
 M=4c+.255=2.955.
\]
By [crowding](../geometry/PROOF.md), \(\sum x_i<M\). The bipartite identity
for a four-cycle gives
\[
 \sum_i x_i x_{i+1}=(x_0+x_2)(x_1+x_3)\le M^2/4.
\]
No opposite pair of \(\Delta_i\)'s can be negative, since this would give
\(\sum x_i>4\sqrt a>M\). A single negative entry has absolute value at
most \(b^2-a\). Two negative entries must be adjacent. Their absolute
sum is bounded by
\[
 x_i(M-c-x_i)-2a\le b(M-c-b)-2a < b^2-a
\]
at the common vertex \(i\), since \(2b<M-c\).

The angle \(\alpha_i\) at 17 has cosine
\[
  \frac{d_i-r_i r_{i+1}}{D_i},\qquad
  D_i=\sqrt{(1-r_i^2)(1-r_{i+1}^2)}\in[1-b^2,1-.44^2].
\]
For \(\Delta_i\ge0\), the angle deficit
\(\pi/2-\alpha_i\) is at least \(1.24\Delta_i\), by monotonicity of
arcsine and \(1.24(1-.44^2)<1\).
For \(\Delta_i<0\) it is at least \(2.72\Delta_i\). Indeed the slope of
\(s\mapsto\arcsin(s/D_i)\) between \(\Delta_i\) and zero is bounded by
\(1/\sqrt{(1-b^2)^2-(b^2-a)^2}<2.72\). Thus
\[
 \sum_i (\pi/2-\alpha_i)
 \ge 1.24(4a-M^2/4)-(2.72-1.24)(b^2-a)>0.
\]
This contradicts winding. The scalar constants are checked as rationals
by [score.py](score.py).

## Checking the count on eight products

Any product at least .620 belongs to \(R\). In each exact row inspect
\(V=R\cap(J\cup Q)\). It has at most four elements. If all four are on
\(J\), winding applies. If two or more are on \(Q\), use the two strict
comparisons for the high pairs on \(Q\). Only case 3, indices 0 and 6
can have four elements with one on \(Q\).

At index 6, nine leaf comparisons rule out having all four products
at least .620. At index 0 the permutation
\[
 (9,1,18,8,19,14,11,17,3,0,16,6,20,15,5,13,10,7,2,4,12)
\]
lists old vertices in new order. The union of \(V\) and its image
has six pairs. One comparison excludes the six simultaneous lower bounds.
If the original four are high, use the displayed permutation, which
[the checker](bands.py) verifies against the graphs, orientations of the
28 common triangles and intervals.

## Alternative labels and a separate score inequality

For the following reduction, one can choose among additional labellings.
A **single common choice** is needed throughout any application. The
.620 bounds on \(Q\) and \(J\cup Q\), and the .470 result on \(A\), were
proved in the main labels. They need separate justification if using a
different choice. The winding conclusion on \(J\) continues to apply,
and the checker shows that at most one product on \(Q\) can be at least
**.645** even with the alternatives below.

The involution
\[
 (4,12,3,2,0,5,8,14,6,11,18,9,1,13,7,15,19,20,10,16,17)
\]
replaces three edges of \(C\). Conjugating it by the eight permutations
of \(C\) gives four distinct edge changes.

| Removed from \(C\), set \(D\) | Added to \(C\), set \(L\) |
|---|---|
| 5–12, 8–14, 14–19 | 1–5, 6–7, 7–16 |
| 1–14, 10–12, 11–12 | 1–5, 6–20, 16–20 |
| 2–13, 8–15, 10–15 | 0–2, 7–16, 16–20 |
| 0–15, 11–13, 13–19 | 0–2, 6–7, 6–20 |

Allow a replacement whenever \(L\subseteq R\).
[The finite check](switches.py) starts in each main row and closes
the set of copies under these four operations and the eight permutations.
It identifies equal copies by an explicit group element. It finds one
copy on 51 rows, two on 11 rows and three on one row.
The [13 additional permutations](alternatives.json) have the format
\([j,i,p]\), with new point \(k\) equal to old point \(p[k]\).
Every copy retains the 28 consistently oriented triangles up to a global
choice of handedness. Its transported intervals fit the invariant envelope
of the [four exterior events](../joint/README.md#from-63-representatives-to-four-exterior-tests).
The program checks inclusion of that entire envelope for both
[entry tests](../stability/README.md) with their respective hypotheses.
In particular, an exterior counterexample must fail those tests on
**all** the recorded copies.

For any common function \(w\), choose a copy maximizing
\(\sum_{e\in C}w(t_e)\) among the finitely many copies of its row.
Every admissible replacement then satisfies
\[
  \sum_{e\in L}w(t_e)\le\sum_{e\in D}w(t_e).
\]
In particular one may take \(w(t)=t\) for a conditional linear inequality.

Here is an unconditional additive polynomial inequality with a different
choice of \(w\). Use the three rows of [score.json](score.json)
as \(f_J,f_P,g\), in the same Chebyshev convention as above, respectively
on \([-.479800,.775],[-.563719,.775],[.44,.7915]\).
Choose \(w(t)=\min(1,g(t))\) on core products. The exact tests give
\(g\ge0\), each \(f\le1\) on its interval and \(f\le g\) on the overlap
with the core interval. They give \(f_J\le0\) up to .635 and
\(f_P\le0\) up to .44. Let \(S_0\) be the twelve edges in the four
sets \(D\). Then
\[
 \boxed{\sum_{e\in J}f_J(t_e)+2\sum_{e\in P}f_P(t_e)
   \le4+\frac13\sum_{e\in S_0}g(t_e).}
\]

Indeed at most one member of \(P\) is a contact in any copy, and such
a contact is uncrossed. If both products are at most .44 the inequality
is immediate. Otherwise take the two replacements with the active member
of \(P\). Their ring pairs partition \(J\). For each replacement, if
one of its two ring products is at most .635 the three \(f\) terms
sum to at most two. If both exceed .635, the marked comparison guarantees
that both edges are uncrossed. The replacement is admissible, so the sum
of its three \(f\) terms is bounded by
\(\min(3,\sum_D g(t_e))\le2+\tfrac13\sum_D g(t_e)\).
Add the two inequalities and use nonnegativity of the unused \(g\) terms.
No symmetry of the unknown configuration is required.

## Replay and certificate format

After [the joint replay](../HANDOFF.md) in a Worldstream scratch copy,
run `bash necessary/replay.sh` there. It reuses the two compiled
[integer comparison kernels](../continuum/PROOF.md) and their hash-checked
tables. The [log](replay.log) shows 73 positive comparisons. The
[compressed witnesses](bands.xz) contain one array of pairs
\([\mathrm{key},\mathrm{tree}]\). Keys specify a type, threshold in
thousandths, family and sorted record slots. All 210 starting intervals
come from the chart and use millionths with strict upper bounds.

To group events, [bands.py](bands.py) transports the original
intervals to the record and uses a triangulation automorphism minimizing
the sorted tuple of distinguished slots. It transports the entire box
by the same automorphism. The coordinatewise hull within a group therefore
contains every transported event after the common event cut.
The program applies [the previous interval implications](../continuum/PROOF.md#2-propagation-within-each-product-box)
and uses the old integer kernels on these enlarged domains, including the
weak and strong alternatives. At a binary split the low child receives
a strict upper bound and the high child its complementary closed lower
bound. No symmetry at a split is required.

The retained and omitted tests group each marked edge separately.
The single tests exclude strict upper cuts at the specified spoke
thresholds. For record 8, slot 80, the two groups are separated by the
known contact status of slot 151. Only record 3 slots 1 and 20 and record
8 slot 79 can lack a single floor of at least .470 after transport.
Every potentially exceptional pair in one row is therefore tested
together at .470. The program regenerates the group keys and requires
the entire collection of trees, so positive bounds on a subset of
events alone would fail replay.

[score.py](score.py) expands each polynomial on its interval in a
normalized variable \(y\in[0,1]\). It converts \(y^i\) to degree-12
Bernstein coefficients \(\binom ji/\binom{12}i\) for \(j\ge i\),
with earlier coefficients zero. Rational midpoint subdivision continues
until all coefficients are nonnegative. Optimizers and numerical moment
estimates play no role in the replay.
