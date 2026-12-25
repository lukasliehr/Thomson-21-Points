# Four points determined by the other seventeen

Use the main labels of the [contact chart](../joint/chart.json) or any of
its eight verified permutations. All of the following holds for a global
minimizer in the [remaining list](live.json). The point of the argument
is to use **both directions** of the force comparison. Each pair of
unknowns will cost a symmetric quadratic form.

**Theorem.** A minimizer with the stated labelling is determined, up to
an orthogonal transformation, by 31 real numbers. These consist of 21
contact products and five pairs of stereographic coordinates. Four
retained charges supply the equations which determine the four missing
charges. After their recovery 31 scalar torque tests suffice for
stationarity. The assertion concerns uniqueness among admissible
completions. Arbitrary inputs can have no completion.

[Exact comparison](four.py) · [Certificate](four.xz) · [Reconstruction](inverse.py) · [Input order](force31.json)

## 1. A symmetric comparison at four anchors

Use cyclic indices modulo four. In this order put
\[
  (a_0,a_1,a_2,a_3)=(18,4,3,9),\qquad
  (b_0,b_1,b_2,b_3)=(8,10,11,19).
\]
The anchors \(a_i\) are known and the \(b_i\) are missing. Write
\(t_{ij}=Y_{a_i}\cdot Y_{b_j}\) in this section only and \(z_i=t_{ii}\).
The main chart and the interval checks below give
\[
 .44\le z_i<.7915,\quad t_{i,i+2}<-.300,\quad t_{i,i\pm1}<.388 .
\]
The group permutes the four *ordered pairs* preserving oppositeness.
In particular the same named test works after moving the exterior
trigger to its representative, even if a different permutation is
needed for the [older three-point test](../flux/RECOVERY.md).

For \(g(t)=(2-2t)^{-3/2}\), put \(K(t)=(3+t)g(t)/2\) and set
\[
 \ell(t)=4.650t-1.400,\quad
 Q_1(t)=.547+1.164t+1.689t^2,\quad
 Q_2(t)=.464+.520t+.184t^2 .
\]
Use \(Q_2\) for the opposite index and \(Q_1\) for a neighbor. Then
\[
 \ell\le g\quad(.44\le t\le .7915),\qquad
 K\le Q_1\quad(-1\le t\le .388),\qquad
 K\le Q_2\quad(-1\le t\le -.300).
\]
The [univariate check](four.py) uses 64 equal subintervals for each
test. On each, every Bernstein coefficient of
\(1-(2-2t)^3\ell^2\), respectively of \(Q\) and
\(4(2-2t)^3 Q^2-(3+t)^2\), is strictly positive. All arithmetic
is rational. For the substitution onto the unit interval the coefficient
at index \(i\) of a polynomial of degree \(m\) with power coefficients
\(p_k\) is \(\sum_{k\le i}p_k\binom ik/\binom mk\).

For each of the four rows the following is a necessary condition
at a global minimum, with \(Q_{ij}\) as specified above.
\[
 \boxed{\ell(z_i)-\tfrac12\sum_{j\ne i}
             [Q_{ij}(t_{ij})+Q_{ij}(t_{ji})]>.100.}                 \tag{1}
\]
To prove this, transport the positions of one diagonal, the two opposite
terms and the four neighboring terms to the original graph record.
The order within either off-diagonal class has no effect. Permutations
of the record move all 210 intervals together. Take the coordinatewise
hull for common positions in the same record and propagate the previous
necessary conditions. The [checker](four.py) constructs nine groups
covering the \(56\cdot4=224\) tests.

Write \(A_i\) for the left side of (1). In the integer comparison add
\(6000w(A_i-.100)\) in coefficient units with \(w\) a positive
integer. The factor 6000 clears all denominators, including the factor
\(1/2\) and the conversion \(t^2=(1+2P_2(t))/3\).
For a minimizer the term involving \(E-U\) is nonpositive.
The [quadratic kernel](budget.py) charges the constant once and
adds the linear and quadratic terms to the coefficients of \(P_1,P_2\)
before applying the old coefficient limits, grid bounds and interpolation
errors. Every split covers the two complementary half-open intervals on
one specified slot. No relabelling occurs after a split.
The [83 positive comparisons](four-check.log) give (1) with more
than .00070 to spare. The proof uses the weaker .100 threshold.

## 2. Uniqueness and a residual bound

For an anchor \(x\), denote its tangential force from \(y\) by
\(W_x(y)=g(x\cdot y)(y-(x\cdot y)x)\).
Let \(Y,Y'\) be two completions of the same 17 unit vectors. Write
\(d_i=\|Y_{b_i}-Y'_{b_i}\|\), and let \(e_i\) bound the norm of the
difference of their total tangential forces at \(a_i\).
The [two-sided secant estimate](../flux/RECOVERY.md#2-a-two-sided-secant-estimate-for-the-coulomb-force)
gives
\[
 \ell\big((z_i+z'_i)/2\big)d_i
 \le e_i+\sum_{j\ne i} L_{ij}d_j,\qquad
 L_{ij}=\tfrac12(K(t_{ij})+K(t'_{ij})).
\]
Indeed the lower secant constant \(\sqrt{g(z_i)g(z'_i)}\) is at
least \(g((z_i+z'_i)/2)\) by the arithmetic-geometric mean inequality
on the two squared chord lengths. Subtract the force equations, cancel
the fixed terms and use the upper secant bound on each off-diagonal.

Multiply the inequality for index \(i\) by \(d_i\) and sum. Each unordered
pair costs \((L_{ij}+L_{ji})d_i d_j\), bounded by
\((L_{ij}+L_{ji})(d_i^2+d_j^2)/2\). Put
\[
 \eta(Y)=\min_i\{\ell(z_i)-\tfrac12\sum_{j\ne i}
                    (K(t_{ij})+K(t_{ji}))\}.
\]
Linearity of \(\ell\) now gives
\[
  \tfrac12(\eta(Y)+\eta(Y'))\|d\|_2^2
       \le e\cdot d \le \|e\|_2\|d\|_2 .                        \tag{2}
\]
If both completions satisfy the anchor equations and (1), the left side
is at least \(.100\|d\|_2^2\) and the right side is zero. This proves
uniqueness. There is no assumption of convergence of any iteration.

For interval recovery \(Y\) is the sought completion. A trial \(Y'\)
need only have unit rows, the stated product bounds and a positive
verified lower bound \(\eta_0\) on \(\eta(Y')\). In this case
\[
       \|d\|_2\le 2\|e\|_2/(.100+\eta_0).
\]
[The interval code](inverse.py) chooses a trial by midpoint iterations
followed by normalization. Its error estimate uses the anchor residuals
on the full retained box. It uses the interval force routine with the
cap .7915 only for products already bounded by that cap, including
the checked trial cross products. If the trial bounds fail it keeps
the full coordinate range for the four missing points.

## 3. Coordinates for the other seventeen points

The [input order](force31.json) begins with a chain of ten oriented
triangles of the common graph \(C\), starting with the face on 0, 1
and 18. These give 12 points. The first edge and two new products
per step give 21 contact products. Use the positive scalar triple
product convention after a common orthogonal transformation and
the [earlier triangle reconstruction](../core/FORCES.md#1-retain-19-points).
The denominator \(1-t^2\) exceeds .373 and the Gram determinant exceeds
.104 on the whole contact cube.

For the other five retained points use the following frames in order.
The pole is \(x=sY_a\). The first tangent vector \(y\) is the normalized
orthogonal projection of \(Y_b\) onto \(x^\perp\), and \(z=x\times y\).
All frame pairs \(a,b\) are contacts among the 12 known points.

| Point \(v\) | \(a\) | \(b\) | \(s\) | Upper bound on planar radius |
|---:|---:|---:|---:|---:|
| 17 | 0 | 1 | −1 | 1.021 |
| 6 | 15 | 0 | 1 | .624 |
| 7 | 12 | 5 | 1 | .624 |
| 16 | 13 | 2 | 1 | .624 |
| 20 | 14 | 1 | 1 | .624 |

Use the two real inputs
\[
 (u,w)=\frac{(Y_v\cdot y,Y_v\cdot z)}{1+Y_v\cdot x},\qquad
 Y_v=\frac{(1-u^2-w^2)x+2uy+2wz}{1+u^2+w^2}.
\]
The squared radius is \((1-Y_v\cdot x)/(1+Y_v\cdot x)\).
For 17 the pole product is greater than \(-.02\), and for the other
four it is at least .44. Thus the closed disks in the table cover
every possibility without discrete sign choices. The exported boxes
enclose the disks. The [older 33-product chart](../flux/force33.json)
can be used separately when all inputs should be contact products.

## 4. Remaining equations and checks

Let \(H_i\) be the cross product of point \(i\) with its total
tangential force. The four anchors have \(H_i=0\) by hypothesis.
At each of the other points except 0 and 1 choose the indicated
contact \(j\) in the torque list. The equations
\(H_i\cdot Y_j=H_i\cdot(Y_i\times Y_j)=0\) test independent tangent
directions because the contact product lies in \([.44,.7915)\).
Pairwise cancellation gives \(\sum_i H_i=0\). The only possible
remaining torques are opposite and perpendicular to both \(Y_0,Y_1\).
Thus the single additional test \(H_0\cdot(Y_0\times Y_1)=0\) suffices.
This accounts for \(2\cdot15+1=31\) scalar tests.

[The controls](inverse.log) recover all retained vectors at the
exchange and trial tables to within \(10^{-70}\), keep a narrow box
around the trial, and reject 31 boxes obtained by perturbing one input
at a time. An interval residual excluding zero proves infeasibility.
The converse is not implied. The global exclusion of every remaining
box is open.

## 5. A simultaneous tolerance for the new inputs

**Corollary.** Evaluate all 31 inputs on the row-normalized [exchange
table \(Z\)](../bridge/saddle.txt), using the orientation in the
chart. If each of the 31 corresponding inputs of a global minimizer
differs from that value by at most **.00076**, the aligned distance
to \(Z\) is less than .172. Hence the [entry theorem](../gate/README.md)
identifies that minimizer with the isolated solution, up to relabelling
and orthogonal transformations.

[width.py](width.py) uses the [linear arithmetic](../flux/taylor.py)
and [frame derivatives](../core/turns.py) of the preceding result.
Take \(w=.00076\) and write input changes as \(w\epsilon_j\) with
\(|\epsilon_j|\le1\). Two extra zero columns let the checker reuse the
33-column arithmetic. Each expression is a constant plus an interval
enclosure of its linear coefficients and a symmetric remainder.
Multiplication charges both constant times remainder terms and the product
of the full variation bounds. For \(g(t)\) the second derivative is
\(15(2-2t)^{-7/2}\).

Start with the directed frame of the edge 0–1. To reach any of the
other directed face edges, reverse edges and turn within the ten
triangles, as in the [frame proof](../core/FORCES.md#4-checking-the-other-two-spokes).
For a core point stop at a frame whose first vector is that point.
For a planar point stop at the edge \((a,b)\) in its row of the table.
Changing the sign of the pole and hence the third frame vector is a
fixed right multiplication. The derivative of the rotated output \(v\)
for a turn around a unit spatial axis \(n\) is \(n\times v\).
If \(L\) bounds the sum of absolute changes of the rotation angles
and \(B\) bounds the sum of errors in their linearizations, the
remainder in each output component is at most \(B+L^2/2\) for a
fixed local vector. The product rule along the segment of angle changes
bounds the second derivative norm by \(L^2\).

For a planar point, additionally differentiate the displayed
stereographic formula, denoting its value by \(P\).
The \(u\)-derivative is \(2[y-u(x+P)]/(1+u^2+w_2^2)\), where \(w_2\)
denotes the second planar coordinate. The other derivative interchanges
\(u,y\) with \(w_2,z\). Enclose both derivatives on the whole square,
subtract their reference values and charge the sum of absolute
differences times \(w\). The planar map has derivative norm
\(2/(1+u^2+w_2^2)\le2\) by direct differentiation. Thus changing the
frame on the additional local displacement costs at most
\(2\sqrt2\,wL<3wL\) when \(L>0\), and zero when \(L=0\).

For the four missing points use a varying trial. Apply the
[stored integer matrix](trial.json) with denominator \(2^{24}\) to
the input changes. Project each triple of outputs orthogonally to
the tangent plane of the corresponding reference point \(z\), giving
a vector \(p\). Use the unit trial
\[
  \widehat z=z+\frac{p-\|p\|^2z/2}{1+\|p\|^2/4}.
\]
The remainder after \(z+p\) in coordinate \(j\) is at most
\(\|p\|^2(|z_j|/2+|p_j|/4)\). A floating-point linear solve was
used only to suggest the stored integers. Replay checks these bounds
without that solve.

Compute the four full tangential residuals and use (2), evaluating
\(K\) on the trial products directly. The trial diagonal products
are in the stated interval and all anchor products are below .7915.
Only the sought tuple uses the cross-product caps in the refinement.
Given individual upper bounds \(r_j\) for the correction chords,
a trial entry \(t'_{ij}\) gives the upper bound \(t'_{ij}+r_j\) on
the true entry, and \(z'_i-r_i\) gives a lower bound for the true
diagonal. Intersect these one-sided estimates with the known limits.
Use the lower secant \(g((z_i+z'_i)/2)\) and updated upper secants
\(L_{ij}\) in both the individual inequalities and the symmetric
quadratic argument. Each of 36 passes intersects valid upper bounds.
No limit argument is used.

[The check](width.log) gives a retained displacement below .03687, a
trial displacement below .05306, and a correction below .11402, all
in Euclidean norm on the indicated block. The combined norm is below
\(\sqrt{.03687^2+(.05306+.11402)^2}<.172\).
The 62 signed coordinate tests are additional controls on the frame
calculation. The interval calculation covers all simultaneous changes.
