# Signed entry tests and two distinct changes at a deficient spoke

**Global optimality remains open.** Use the [two-event theorem](../core/README.md)
including the 63 main labellings, their eight relabellings,
[the common geometry](../core/GEOMETRY.md) and the [24-spoke
implication](../gate/README.md). These are additional simultaneous tests
on the exterior. They do not exclude an entire assignment.

Let \(t_e\) denote the product on pair \(e\). We use the normalized
[exchange table Z](../bridge/saddle.txt) and
[trial table P](../local/reference.txt) in the main labels. Write \(x_+=\max(x,0)\).
The following sets of spokes are orbits under the eight permutations
of \(C\) in [the exterior cover](../core/exterior.json).

| Set | Representative | Size | 16-spoke test | Earlier 24-spoke test | New 24-spoke test |
|---|---|---:|---:|---:|---:|
| \(B\) | 8–14 | 8 | .619 | .611 | .611 |
| \(A\) | 3–12 | 8 | .648 | .643 | .643 |
| \(D_1\) | 0–15 | 4 | | .559 | **.550** |
| \(D_2\) | 6–15 | 4 | | .624 | **.580** |

## Four possible additional triggers in either near band

The following two certificates apply to the whole [current envelope](../core/exterior.json).
The near bands in the preceding theorem are \(.611\le t_{8,14}<.619\)
and \(.643\le t_{3,12}<.648\), each with its 15 relative inequalities.
Together they prove that every noncongruent global minimizer in either
near band satisfies both of these conditions.

1. **One of 0–15, 1–14, 2–13, 5–12 has product below .559.**
2. Either one of these four products is below .550 or one of
   6–15, 7–12, 13–16, 14–20 is below .580.

The first condition leaves four possible trigger edges in place of
eight. If all four products in the first condition are at least .550,
the second forces a separate failure on \(D_2\).
[thin.json](thin.json) contains the four-edge test and its conditional
refinement. These conditions apply to both near bands and leave the
far bands open.

For the first test use the 20 floors .611 on \(B\), .643 on \(A\)
and .559 on \(D_1\). The \(D_2\) products need only the already verified
intervals. [thin.py](thin.py) checks the
[degree-eight certificate](thin8.xz). With its own rational centers
within \(10^{-9}\) of the Z products, the bound is
\[
 E-.0075\sum_{i<j}(t_{ij}-c_{ij})^2>167.639200057962327281.
\]
The resulting Gram norm is below .570 under the energy ceiling,
within the [verified .6462 comparison](../gate/README.md).

### The second test

On the [current invariant envelope](../core/exterior.json), impose the
24 closed lower bounds in the last column. A single
[degree-eight certificate](band8.xz) proves
\[
 E-.0075\sum_{i<j}(t_{ij}-c_{ij})^2>167.639418553235138493,
 \qquad |c_{ij}-Z_i\cdot Z_j|<10^{-9}.
\]
For \(E\le167.6416224\), the off-diagonal Gram norm relative to Z is
therefore below .543, by adding \(\sqrt{210}\,10^{-9}\) to the
resulting norm bound at the rational centers. The
[earlier .5542 implication](../extend21/README.md) already suffices
to conclude congruence for a global minimizer.

[certify.py](certify.py) expands the compressed factors and applies
the [rational labelled comparison](../push/entry/README.md) to all
210 pairs and 1,330 triples for each proof. Both witnesses use 21 singleton classes,
the eight checked permutations for compression and Legendre orders
through 16. The checker verifies the exact quadratic prices and center
errors, invariance of the new floors and of the input envelope, and
containment of the required interval at every slot. The conclusion
uses the improved individual bounds in the current envelope.

On either near band, the 15 relative inequalities and the lower
endpoint of the distinguished slot force the \(B,A\) floors in the
last column. Thus if a global minimizer is outside the proposed
congruence class, **some \(D_1\) product must be below .550 or some
\(D_2\) product below .580**. Use this disjunction together with the
four-edge test in [thin.json](thin.json). The two tests leave the trigger ranges
and the 15 inequalities unchanged.
[band.json](band.json) supplies the eight new alternatives and the
stronger necessary conditions below in millionths. The far bands use
the same earlier pivot restrictions.

At each center \(j\in\{12,13,14,15\}\), let \(F_j\) be the six incident spokes
and \(R_j\) the six sides of their cyclic link. For \(X=Z\) or \(P\) let
\(s_e\) be the product at \(X\), and define
\[
 H_j(X)=b\sum_{e\in F_j}(t_e-s_e)_+
       +d\sum_{e\in R_j}(s_e-t_e)_+
       -c\sum_{e\in R_j}(t_e-s_e)_+,
 \qquad H(X)=\sum_j H_j(X).
\]
The sum uses 24 spokes and 20 distinct sides. Four sides belong to two
links and are counted twice.

## Two sufficient conditions for entry

Every noncongruent global minimizer in the main labels satisfies **both**
strict lower bounds in the applicable column.

| Reference | \(b\) | \(d\) | \(c\) | Exterior | Near band of either event |
|---|---:|---:|---:|---:|---:|
| \(Z\) | 2.16 | 2.76 | 1.58 | \(H(Z)>.02875\) | \(H(Z)>.09740\) |
| \(P\) | 2.22 | 2.78 | 1.56 | \(H(P)>.01720\) | \(H(P)>.06180\) |

Thus either reverse weak inequality suffices for entry. In the near band,
the two smaller floors \(.611,.643\) hold on all of \(B,A\). This follows
from the definition of the maximum relative deficit, including ties.
The near column applies whenever all these smaller floors hold.
If in addition all \(D_1\) products are at least .550, it strengthens
to **\(H(Z)>.156\) and \(H(P)>.119\)**.
Each separate \(H_j\) obeys additional bounds in the proof below.
All conclusions apply after each of the eight checked relabellings.
No symmetry of the configuration is assumed.

[score.json](score.json) stores conservative upper bounds using integer
weights. In a row \([i,j,z,h,l]\) set \(u=t_{ij}-10^{-12}z\).
Its contribution is bounded above by \(\max(hu,-lu)/100\).
Spoke centers are rounded down and side centers up, since the functions
are respectively increasing and decreasing in the actual product.
Prices include multiplicities. [score.py](score.py) accepts interval
endpoints in millionths and returns an integer upper bound in units of
\(10^{-14}\). The negative slope of the first linear piece on sides
requires the lower endpoint there.

~~~python
from radii.score import upper
if upper(box, "Z") <= 28750 * 10**8 or upper(box, "P") <= 17200 * 10**8:
    print("Entry under the two-event theorem")
~~~

For all these tests use `from radii.screen import reasons`, then
`reasons(box)`. The box must already lie within the current envelope
and use its 210-slot order. [screen.py](screen.py) treats each endpoint
as closed. For the individual sector prices it uses the upper endpoint
of each spoke and the lower endpoint of each side. For the two-end tests
it uses the smallest possible positive change required by the upper
endpoint of the deficient spoke. The near tests are activated only when
all 16 interval lower endpoints meet their stated floors. Each returned
reason suffices to discard a box from the noncongruent exterior. An
empty result leaves it open.

## Two distinct compensating products

Use \(X=Z\) only in this section. Whenever a spoke \(e\) is at or below
its upper limit below, put \(q=s_e-t_e\). At **each** of its two endpoints
form the indicated link with the other endpoint first. With coefficient
\(\rho\) from the table at least one of the following must hold.

* Another radial product \(t_f\) at this endpoint exceeds \(s_f+\rho q\).
* A side product \(t_f\) of its link is below \(s_f-\rho q\).

The successful products at the two ends are necessarily **different**.
Each row holds on the full orbit. In particular it applies at the
distinguished spoke of either exterior branch and at the additional
failed \(D_1\) or \(D_2\) spoke in a near band.

| Spoke | Upper limit | Center link | \(\rho\) | Other endpoint link | \(\rho\) |
|---|---:|---|---:|---|---:|
| 8–14 | .619 | 8,18,1,9,19,20 | .0773 | 14,18,15,6,20 | .1120 |
| 3–12 | .648 | 3,5,4,10,7,11 | .0595 | 12,5,2,13,11 | .1178 |
| 0–15 | .559 | 0,4,10,6,8,18 | .0885 | 15,4,5,1,18 | .0990 |
| 6–15 | .624 | 6,8,18,0,4,10 | .0658 | 15,8,17,10 | .1120 |

For example, if \(t_{8,14}=.50\), a different product in the first
link must change in the stated direction by more than .01049, and
a further product in the other link by more than .01520.
The [full export](ends.json) gives two disjunctions per edge.
The upper limit is in millionths, and the ratio is in ten-thousandths.
The lists `greater` and `smaller` contain pairs for the two indicated
signs. The pairwise inequalities are linear after rearrangement.

For either near band apply the two-end tests also to the additional
spoke failing the new 24-spoke criterion. Its center must have
\(H_j(Z)>.07110\). On the center and outer endpoint links the
two distinct compensating products must change in the specified
directions by more than **.00441** and **.00566**, respectively.
This follows by substituting the .550 and .580 upper limits,
checked on the actual reference table in [certify.py](certify.py).

### Proof of the two-end tests

At an outer endpoint, choose the diagonal opposite it in each incident
quadrilateral. All these choices give valid spherical triangulations
by [strict convexity](../core/GEOMETRY.md#2-five-convex-quadrilaterals).
Some link sides are diagonals in this triangulation. We use only
the orientation and the sum of the sectors there.
[ends.py](ends.py) reconstructs all triangles incident to the tested
endpoint and checks the link. At the six-valent center every incident
triangle is already a common face. The sets of radial alternatives at
the two ends are disjoint, and the two sets of side alternatives are
disjoint. A product common to the alternatives therefore requires
opposite strict signs and cannot serve at both ends.

Apply the [one-link extremum](../core/WINDING.md) to each of the two
links. For completeness, with radial upper bounds \(U,V\) and opposite
lower bound \(w>0\), the angle is at most
\[
 \alpha(x,y,w)=\arccos\frac{w-xy}{\sqrt{(1-x^2)(1-y^2)}},
 \qquad x=\min(U,V/w),\quad y=\min(V,U/w).
\]
Indeed the cosine increases with the opposite product, and the sign
of its radial partial derivative in \(x\) is that of \(wx-y\).
There is no positive interior critical point. Along either axis the
minimum is at the origin and is improved by taking both coordinates
small and equal. Testing the other two sides yields the formula.
The determinant \(D=1+2xyw-x^2-y^2-w^2\) at that pair is positive
on each verified interval.

Assuming no compensating change at the tested endpoint, use \(t_e\)
for the first radial upper bound, \(s_f+\rho(s_e-t_e)\) for each other
one and \(s_f-\rho(s_e-t_e)\) for the side bounds.
The derivative of the angular upper bound with respect to \(t_e\) is
\[
 \frac{(y-xw)U'/(1-x^2)+(x-yw)V'/(1-y^2)-\rho}{\sqrt D}.
\]
At an inactive radial constraint the corresponding coefficient is
zero. Thus the same enclosure works across the transitions. The
checker covers the interval from .44 through the indicated ceiling.
If the derivative sum has fixed sign it checks the maximizing endpoint.
Otherwise the midpoint value plus half the interval width times the
derivative bound suffices, with bisection where needed.
In all 48 link tests the upper sum is strictly below \(2\pi\), a
contradiction. The [replay](replay.log) used 668 terminal intervals
in total.

## Proof of the signed inequalities

Here the four complete six-valent links are used simultaneously.
The following inequalities hold **separately at each center**.
Use the applicable reference row of prices and write \(a_e\)
for the coefficient of the orbit of spoke \(e\).
The floor columns are hypotheses on the respective spokes at that center.

| Reference | \(B\) floor | \(A\) floor | \(a_B\) | \(a_A\) | \(a_{D_1}\) | \(a_{D_2}\) |
|---|---:|---:|---:|---:|---:|---:|
| Z | .44 | .44 | .80 | .80 | .80 | .80 |
| Z | .599 | .632 | 1.16 | .98 | 1.28 | 1.00 |
| Z | .611 | .643 | 1.20 | .97 | 1.35 | 1.06 |
| P | .44 | .44 | .76 | .76 | .76 | .76 |
| P | .599 | .632 | 1.10 | .82 | 1.24 | 1.00 |
| P | .611 | .643 | 1.10 | .82 | 1.24 | 1.02 |

We prove
\[
                    H_j(X)\ \ge\ \sum_{e\in F_j}a_e(s_e-t_e)_+.
\]
For radial variables \(p,q\) and side variable \(r\) in a sector,
let \(p_0,q_0,r_0\) denote the corresponding reference products.
Use \(l=.44\), \(m=.501\), \(u=.7915\). On
\([l,u]^2\times[m,u]\), the determinant is positive by separate
concavity and its eight corner values. The lower bounds \(l,m\)
are checked for the spokes and sides respectively against the
[current envelope](../core/exterior.json).

First eliminate the side variable. Since \(\partial_r\alpha=-1/\sqrt D\),
\[
 \alpha(p,q,r)\le \alpha(p,q,r_0)+d(r_0-r)_+-c(r-r_0)_+.
\]
For \(r\ge r_0\), the maximum determinant over \(p,q\ge l\) is at
\(p=q=l\), by concavity in the pair of variables and the signs of both
partials there. This value decreases with \(r\), and the checker verifies
\(1/\sqrt{D(l,l,r_0)}>c\).
For \(m\le r\le r_0\), the minimum determinant over \([l,u]^2\)
is at \(u,u\). Indeed \(l+u>2ur_0\) puts the mixed corners above this
one, and \(D(l,l,r)\ge D(u,u,r)\) by direct subtraction.
The function \(h(v)=1/\sqrt{D(u,u,v)}\) is convex. Its average on
\([r,r_0]\) is convex as a function of \(r\), by writing it as
\(\int_0^1 h((1-s)r_0+sr)\,ds\). Its maximum is at an endpoint.
The checker bounds \(h(r_0)\) and
\((\alpha(u,u,m)-\alpha(u,u,r_0))/(r_0-m)\) by \(d\).

The remaining two-variable inequality is
\[
 \alpha(p,q,r_0)-\alpha(p_0,q_0,r_0)\le
 \tfrac b2\big[(p-p_0)_++(q-q_0)_+\big]
 -\tfrac12\big[a_p(p_0-p)_++a_q(q_0-q)_+\big].
\]
[turn.py](turn.py) splits each variable at its own reference value and
parametrizes each side by a fraction in \([0,1]\) from the reference to
the appropriate endpoint. It encloses the partial derivatives of left
minus right, using
\(\partial_p\alpha=(q-pr_0)/((1-p^2)\sqrt D)\)
and the analogous expression in \(q\).
A strict sign permits replacing a variable by its maximizing endpoint.
At the exact anchor equality holds. Elsewhere the midpoint value plus
the two half-widths times absolute derivative bounds certifies negativity,
with bisection if needed. All reference computations use the exactly
normalized integer rows, enclosed by 144-bit Arb balls.

The six reference sectors at a center sum to \(2\pi\). Indeed all
oriented triples have the same strict sign, and every angular step
lies in \((0,\pi/2)\), so the total is a positive multiple of
\(2\pi\) less than \(3\pi\).
The actual sectors also sum to \(2\pi\), by the common triangular
faces. Summing the sector inequalities proves the displayed center
bound since each spoke occurs twice.

Finally let \(s_I\) be the minimum reference product on orbit \(I\).
For a noncongruent minimizer, either some \(B,A\) product lies below its
middle floor, some lies below its higher floor while the middle floors
hold, or all the higher floors hold. In the first two cases use the
preceding row of coefficients, obtaining the minimum of the two
weighted deficits at the failed floors. In the third case the
16-spoke test requires a failure on \(B\) or \(A\), and the 24-spoke
test requires a second failure on \(D_1\) or \(D_2\). The two deficits
add. For example for Z in that case we get
\[
 H(Z)>\min\{1.20(s_B-.619),.97(s_A-.648)\}
      +\min\{1.35(s_{D_1}-.550),1.06(s_{D_2}-.580)\}>.09100.
\]
[The scalar checker](score.py) checks the general thresholds, the
rounding of the 44-term exports and the weaker near-band consequences
of the earlier 24-spoke test. The field `near_threshold` in
[score.json](score.json) records these latter values, .04462 for Z
and .03700 for P. [certify.py](certify.py) checks the stronger near
bound .09100 for Z and .06180 for P, also stored in
[band.json](band.json). Finally [thin.py](thin.py) combines both
certificates. In the first subcase the additional deficit cost is
at least the \(D_1\) price for failure at .550. In the other subcase,
add the \(D_1\) price at .559 and the \(D_2\) price at .580 since these
failures occur on distinct spokes. Taking the smaller lower bound
proves the displayed near column. The latter subcase alone yields
the .156 and .119 bounds above. The final signed thresholds are in
[thin.json](thin.json).

## Verification

Run `bash radii/replay.sh` after the two-event theorem, from the project
root on Worldstream with assertions enabled. [The replay](replay.log)
took 32.829 seconds on one CPU using Python, python-flint and gmpy2.
It needs no numerical optimization
or additional energy subdivision. The three angular checkers alone
take under a second and require no new labelled comparison.

For optional numerical discovery run `bash radii/discover.sh` in a
fresh Worldstream scratch copy with the prerequisites in
[the search notes](../core/SEARCH.md). The proposal uses the current
invariant envelope. The first run used 48 iterations, three repair
steps and 33 fractional bits. The second kept its best accepted
iterate in 49 steps, with three repairs and 34 fractional bits. It
writes the two proposals under `core/build/`.
Regenerated witnesses must be separately checked.
