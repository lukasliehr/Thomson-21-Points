# A larger region of uniqueness and four smaller exterior tests

Use the row-normalized exchange table [Z](../bridge/saddle.txt), the ceiling
\(U=167.6416224\), and the [joint labelling](../joint/README.md).
For a competitor \(B\) of 21 unit vectors, write
\(t_{ij}=B_i\cdot B_j\), \(s_{ij}=Z_i\cdot Z_j\),
\(\delta^2=\sum_{i<j}(t_{ij}-s_{ij})^2\), and
\(d=\min_{O\in O(3)}\|BO-Z\|_F\).
The energy is \(E(B)=\sum_{i<j}(2-2t_{ij})^{-1/2}\).
Let \(C=\{ij:s_{ij}>.55\}\). The joint reduction guarantees all 52
edges of \(C\) as uncrossed contacts.

**Result.** Subject to the earlier reductions, each test below suffices on
its own to identify a global minimizer with the
[isolated stationary minimum](../local/PROOF.md) up to an orthogonal
transformation and relabelling. The labels used within a test must agree.
Global optimality remains open.

| Sufficient condition | Earlier threshold | Here |
|---|---:|---:|
| Aligned distance \(d\) at most | .20999 | **.24499** |
| Off-diagonal Gram norm \(\delta\) at most | .5542 | **.6462** |
| Exact or rounded Z projector score at most | .03629 | **.04720** |
| Sum \(A_C=\sum_{ij\in C}(t_{ij}-s_{ij})^2\) at most | .01130 | **.01440** |

The projector and aggregate tests use \(E(B)\le U\), and the aggregate
test uses the product cap .792. All four conclusions apply with any
single consistent labelling. The first is based on a strict energy
exclusion for **every** configuration on the annulus \(.162\le d\le .24499\).
The proof uses the earlier inner comparison up to .162 from
[Section 1 of the exchange comparison](../extend21/README.md#1-common-polynomial-comparison).

## One-sided entry and exterior

Within the [invariant envelope](../joint/events.json) use the six
spokes of each of vertices 12–15 in \(C\), for 24 products in all.
The following test requires only a lower bound on each spoke.

| Representative | Orbit size | Earlier floor | New floor \(L_f\) |
|---|---:|---:|---:|
| 0–15 | 4 | .587 | .559 |
| 8–14 | 8 | .631 | .611 |
| 6–15 | 4 | .641 | .624 |
| 3–12 | 8 | .662 | .643 |

[spokes.py](spokes.py) checks the orbit labels and all 210 intervals,
including the pairs outside \(C\). It expands [the witness](reach8.xz)
using the rational [labelled three-point comparisons](../push/entry/README.md).
For centers satisfying \(|c_f-s_f|<10^{-9}\) on all 210 pairs, the
verified inequality on the envelope with the 24 floors is
\[
 E(B)-.010\sum_{i<j}(t_{ij}-c_{ij})^2>167.638677795081350985.
\]
Thus \(E(B)\le U\) implies \(\delta<.543\), by the triangle
inequality with rounding allowance \(\sqrt{210}\,10^{-9}\).

Consequently a noncongruent global minimizer, after transporting the
whole configuration by a verified permutation, must satisfy one of the
four branch conditions
\[
 .44\le t_e<L_e,\qquad t_f-t_e\ge L_f-L_e
 \quad\text{on all 24 spokes } f,
\]
where \(e\) is the corresponding representative. Choose a spoke minimizing
\(t_f-L_f\), then apply the same order-eight action as in the
[joint exterior reduction](../joint/README.md#from-63-representatives-to-four-exterior-tests).
A tie allows any minimizing spoke. The earlier uniform .020 test still
applies, so its simultaneous failure can also be retained. No symmetry
of a minimizer is assumed. The four exterior branches remain to be excluded.

On every surviving exterior branch, enforce all three strict inequalities
\[
 \sum_{i<j}(t_{ij}-s_{ij})^2>.6462^2,\qquad
 A_C>.0144,\qquad
 18+2^{-42}\sum_{i<j} w_{ij}t_{ij}>.04720.
\]
They apply simultaneously, even after any further permutation of the
21 labels, since satisfying any one of the opposite weak inequalities
would prove entry. Here \(w\) is the rounded Z projector row defined below.

Run from the project root on Worldstream with the project Python environment.

~~~bash
python3 -B gate/events.py 0
python3 -B gate/events.py 1 --case 8 0 --permutation 2
~~~

Each output uses millionths in the lexicographic unordered-pair order.
The right endpoint of each interval is strict. A row \([i,j,c]\) of
`relative_lower` means \(10^6(t_{ij}-t_e)\ge c\). Keep these simultaneous
conditions to retain the full comparison. With no case specified the
box is the envelope. With a case and a permutation, position \(i\)
in the output comes from position \(p(i)\) of the common
[54-edge chart](../joint/chart.json). The script transports all
contact decisions, the selected triangulation and the map to the
original record. Each of the four branches still has all 504 projected
rows nonempty. This calculation alone excludes no exact assignment.

## Proof of the annulus

[annulus.py](annulus.py) uses the polynomial minorant, basis, and
fourth-order center corrections from the
[earlier annulus](../extend21/README.md#2-annular-exclusion). We give the
changed comparison in detail. It eliminates the transverse variables
while keeping all three soft coordinates together.

For this section use \(X=Z\) as spatial center and use \(Z_h\) for
the scaled transverse basis called `Z` in the checker. Let
\(D=B-X\) after alignment, stacked in row order. As in the preceding
proof, \(WD=0\), and the columns of \([Y,M]\) span \(\ker W\) with
squared singular values in \((.9999999,1.000001)\).
Set \(R=.245\), write
\[
 D=Yy+Mv_0=p+h,\qquad p=Yy+M\sigma(y),\qquad
 h=Mv=Z_h z,\qquad v=v_0-\sigma(y),\qquad
 Z_h=M\Lambda^{-1/2}.
\]
Here \(y\) has three coordinates, \(v,z\) each have 57,
\(r=|y|\), and \(r^2+|v_0|^2\le R^2\) since \(d\le .24499\).
Write \(V=v\otimes z\). For each pair let \(b=(2-2s)^{-1/2}\),
\(\ell=b^2 LJ\), and
\(q(h)=b^2(h_i\cdot h_j-s(|h_i|^2+|h_j|^2)/2)\).
Use symmetric polarization for \(q(p,h)\).
As in the earlier expansion, put
\[
 x=\ell h,\quad t=\ell p+\alpha(y),\quad
 g=2q(p,h),\quad Q_1=q(h).
\]
The letter \(t\) here denotes the auxiliary polynomial. Write
\(\mathcal L V=(\sqrt b\,Q_1,\sqrt b\,x^2,(|h_i|^2)_i)\)
where the quadratic forms use one copy each of \(M,Z_h\).
Use the same \(K,H_0\) and radial weight 5.5 as in
[the common polynomial comparison](../extend21/README.md#1-common-polynomial-comparison).

### Pairwise error and tails

For a degree-\(j\) homogeneous polynomial use the monomial vector with
entries \(\sqrt{\binom{j}{a}}y^a\), of norm \(r^j\). A scalar coefficient
row divided entrywise by these square-root weights has Euclidean norm
giving an upper bound on the unit sphere. Denote the norm by \(N_j\)
applied to the degree-\(j\) part.

Take \(a=.22\), \(b_0=.45\), \(u_*=\sqrt{R^2-r^2}\).
For each pair separately put \(w=\|\ell M\|\), \(s_x=\ell M\sigma\) and
\[
 X_*=wu_*+\sum_{j=2}^4 N_j(s_x)r^j,\qquad
 T_*=wu_*+\sum_{j=1}^4 N_j(3t-s_x)r^j.
\]
Then \(|x|\le X_*\) and \(|3t+x|\le T_*\) by \(x=\ell Mv_0-s_x\).
The checker verifies \(|t|+X_*<1\) and \(l=1-b_0-T_*^2/(4a)>0\).
Thus
\[
  (3t+x)Q_1 x^2+gx^3
  \ge -aQ_1^2-(1-b_0)x^4-\frac{X_*^2}{4l}g^2 .
\]
The maximum of \(X_*^2/(4l)\) is taken **after** forming the quotient
on each row. This avoids combining the worst values of two different rows.

Let \(P_0,G,A_2,A_3,C_w\) denote the constant, linear, quadratic
correction, cubic correction and pure cubic arrays of the previous
expansion in \(h\). The pure cubic is \(2z^TC_wV\), and the other
cubic terms are \(z^TA_3(y)\mathcal L V\). The proposed coefficients
of \(C_w\) in [transverse.xz](transverse.xz) have scale \(10^8\).
The symmetric cubic residual is corrected exactly by averaging the
six orderings of the indices as in the earlier comparison.

Retain degrees through six in \(A_2\) and through four in \(A_3\).
At each higher degree the checker bounds the operator norm of the
vertical stack of coefficient matrices after division by square-root
multinomial weights. For \(A_3\) the bound applies after multiplication
by \(\mathcal L\), via the Gram \(\mathcal L\mathcal L^T\).
The omitted terms cost at most
\[
 \big[F_2(r)+c F_3(r)\big]|z|^2,\qquad
 c=u_*+1.35r^2+1.5r^3+8.8r^4\ge |v|,
\]
where \(F_2\) has coefficients \((27,197,38,40,33,109)\) starting at
degree seven and \(F_3\) has coefficients \((17,22,20,76)\) starting at
degree five. The bound
\(\sum b g^2\le(2.4r+3.8r^2+4.4r^3+21r^4)^2|z|^2\)
comes from the same stack test. Over 500 intervals in \(r\), all
these losses including the pairwise error are together below
\(.028378|z|^2\). The checker uses its computed upper endpoint.

### Matrix elimination

Let \(J_0\) have pair blocks
\(\left[\begin{smallmatrix}-.22&1.5\\1.5&.45\end{smallmatrix}\right]\)
and row block \(K/4\). Put \(\gamma=10\), \(\Sigma=\sigma(y)\otimes I_{57}\).
Add the nonpositive quantity
\[
 \gamma\left[|V+\Sigma z|^2+(r^2-R^2)|z|^2\right]
   =\gamma(|v_0|^2+r^2-R^2)|z|^2
\]
to the lower bound. Now the block on \(V\) is
\(B_4=\gamma I+\mathcal L^TJ_0\mathcal L\).
The two Schur complements from the previous proof show \(B_4\succ0\) by
testing that \(H=\gamma J_0^{-1}+\mathcal L\mathcal L^T\) has 210 negative
and 231 positive eigenvalues. In particular
\(B_4^{-1}=(I-\mathcal L^TH^{-1}\mathcal L)/\gamma\).

With \(W_0=C_w+\gamma\Sigma^T\) and \(D_0=A_{3,\le4}/2\), eliminate
\(V\) by completing the square. The remaining matrix is
\(Q(y)-\gamma R^2 I\), before subtracting the scalar losses, with
\[
\begin{aligned}
 Q(y)={}& Z_h^TH_0Z_h + A_{2,\le6}(y)
          +\gamma(r^2+|\sigma|^2)I\\
   &-(W_0+D_0\mathcal L) B_4^{-1}(W_0+D_0\mathcal L)^T.
\end{aligned}
\]
This is a symmetric polynomial matrix of degree at most eight.
For efficient coefficient generation use \(F=W_0\mathcal L^T\) and
\(T_0=F+D_0\mathcal L\mathcal L^T\). The numerator in the subtracted
term, with denominator \(\gamma\), is
\[
 W_0 W_0^T+D_0 F^T+T_0 D_0^T-T_0 H^{-1}T_0^T.
\]
The term \(\gamma |\sigma|^2 I\) cancels. Products of coefficient
blocks are collected by addition of the two monomial exponents.
No sign symmetry of \(Q\) is assumed.

### Matrix interpolation and conclusion

Use a Cartesian grid of spacing .023 in three variables. A cell meeting
the ball has all its points within radius \(R+\sqrt3(.023)\).
For each pure second derivative of \(Q\), the stack norms at degrees
zero through six are bounded by \((24,33,120,165,340,270,5150)\).
Thus its operator norm on these cells is below 52.444. For every unit
vector \(v\), linear interpolation of \(v^T Q v\) in one variable costs
at most \(52.444(.023)^2/8\). The three costs add because interpolation
takes convex combinations. The total loss is below .010404.

The checker lists all grid nodes with
\(.023^2\sum_i\max(0,|j_i|-1)^2\le R^2\), allowing uncertain comparisons
on the boundary. This contains all vertices of all relevant cells.
Each of the 7,443 matrices of order 57 passes an interval
positive-definiteness test after subtraction of
\(\gamma R^2+.023+.002\) plus the computed interpolation and scalar
losses from the diagonal. After completing the square in \(z\) with
coefficient .023 this gives
\[
 E(B)-U>.00000627+P_0(y)-|G(y)|^2/(4\cdot.023)+.002|z|^2 .
\]
The earlier triangular Bernstein test is repeated at the new radius
and coefficient. It bounds the first three terms below by
\(.0005r^2-.000005\). This suffices at \(r\ge .10\). At smaller \(r\)
the reserve \(.002|z|^2\) exceeds .000005 by the lower annulus radius,
\(\Lambda\succ.3025I\), the basis upper bound and the bound on
\(|\sigma|\). This proves strict exclusion for \(.162\le d\le .24499\).
The Gram implication follows from
\(d^2\le3\delta^2/6.99\) and \(d^2(6.99-d^2/2)\le\delta^2\)
in the [alignment argument](../local/PROOF.md).

## Enlarged projector and aggregate tests

Let \(\Pi=Z(Z^T Z)^{-1}Z^T\). The projector score is
\[
 D_Z=\|(I-\Pi)B\|_F^2=18-2\sum_{i<j}\Pi_{ij}t_{ij}.
\]
The rounded version is \(18+2^{-42}\sum w_{ij}t_{ij}\) using the Z
row of [cuts.json](../push/projector/cuts.json).
[affine.py](affine.py) checks \(|w_{ij}+2^{43}\Pi_{ij}|<2\),
so either score at most .04720 implies \(D_Z\le.0472000003\).
The [projector argument](../push/projector/README.md#proof-of-the-conversion)
with \(a=2.641\), \(L=7.01\) then gives
\(d^2<.999999(.440)^2\).

Apply the [transverse comparison](../extend21/README.md#3-contraction-of-the-affine-projector-score)
to all 60 aligned coordinates, now with radial weight 14 in all
terms and multiplier 7. The [five checks](affine.xz) prove
\[
 d^2<.999999R^2\quad\Longrightarrow\quad E(B)-U>7(d^2-\chi D_Z).
\]
In particular \(d^2<\chi(.0472000003)\) at the energy ceiling.
Each resulting bound lies below the input of the next row.
The last is below \(.23999^2\).

| \(R\) | \(\chi\) | \(a\) | \(\gamma\) |
|---:|---:|---:|---:|
| .440 | 2.600 | .385 | 3.204 |
| .351 | 1.800 | .308 | 5.062 |
| .292 | 1.500 | .256 | 6.473 |
| .267 | 1.290 | .234 | 8.544 |
| .247 | 1.220 | .217 | 9.611 |

For \(A_C\le .0144\), each individual deviation on the core is at
most .120. [aggregate.py](aggregate.py) checks the inclusion of that
closed domain in the [previous labelled witness](../stability/ell.xz)
and checks its coefficients and remainders anew. This gives
\[
 E(B)+1.5 A_C-.04\delta^2>167.640288599.
\]
Thus \(\delta^2<.574\) and the alignment inequalities give \(d<.29\).
Now apply the [aggregate rigidity comparison](../stability/README.md#a-rigidity-estimate-with-the-energy-ceiling)
with \(R=.291\), \(h=.70\), \(k=13\), \(\nu=.255\),
\(\gamma=4.572\), and weight 4.35 on each of the 52 core products.
The [new basis](aggregate.xz) and interval checks give
\[
 .70(E(B)-U)+4.35 A_C-d^2>0,
 \qquad d^2<4.35(.0144)<.2589^2.
\]
The [previously certified second implication](../stability/rigidity.py)
then yields \(d^2<3.9 A_C\le .05616<.23999^2\).

## Use and verification

Run the following on Worldstream from the checkout root, after verifying
the joint checkpoint and its local inputs. Keep assertions enabled.

~~~bash
bash gate/replay.sh
~~~

The measured Worldstream checks add to about 6 minutes 38 seconds on
one CPU. The [annulus](annulus.log) took 275 s, [affine](affine.log)
73 s, [aggregate](aggregate.log) 29 s and the [spoke and control
checks](spokes.log) 21 s. These were timed in separate runs. The
timings exclude discovery and all earlier stages.

`analytic` after the script name selects the annulus, affine and aggregate
checks. `spokes` selects the labelled polynomial, event transport, export
and integer controls. The latter part accepts the analytic conclusions.
The proof checkers use python-flint and gmpy2. All matrix tests use
outward interval arithmetic. The proposal optimizer is outside the replay.

The following functions are available from the checkout root.

~~~python
from gate.bounds import limits, strongest
from gate.events import branch
from gate.screen import scores

floors = strongest()
thresholds = limits()
cell = branch(2, (8, 0), 0)
tests_passed = scores(cell["intervals"])
~~~

[The export](bounds.json) is in millionths. The `aligned` and `gram`
fields are norm limits, `aggregate` limits the sum of squares, and
`projector` limits either score. The four `floors` correspond in order
to `representatives`. The expanded list `spokes` is sorted by pair.
[screen.py](screen.py) uses integers only for box tests. It computes
centers in trillionths by truncating toward zero with integer square
roots, adds one unit for rounding, and maximizes each deviation at an
endpoint. Its projector bound uses the endpoint maximizing each signed
term. It requires the cap for the aggregate and the invariant envelope
for the floor criterion. An empty result leaves the box open.

For optional numerical regeneration, `bash gate/search/discover.sh` in a
fresh Worldstream copy writes proposals to `gate/proposed/`. It requires
the N15 solver checkout described in [the earlier instructions](../push/entry/search/README.md).
The [matrix proposals](search/matrices.py) reuse the earlier numerical
functions. For the transverse witness, the auxiliary search uses
\(R=.232\), \(\gamma=10\), soft linear weight 11, quartic weight 35,
and 95 iterations. Only the pure cubic block is retained. The proof
radius is checked on the actual matrix polynomial independently of this
auxiliary search. The [labelled search](search/floors.py) uses degree
eight and Legendre orders through eleven on the eightfold invariant
envelope. Regenerated witnesses require their own exact replay.
The stored spoke proposal used 52 iterations followed by three
factor repair steps. The matrix proposal commands reproduced all
three stored compressed matrix witnesses byte for byte on Worldstream.
