# Larger entry tests for 21 charges

Let \(P\) and \(X\) denote the separately row-normalized integer tables
[reference.txt](../local/reference.txt) and [saddle.txt](../bridge/saddle.txt).
The latter is the center called **Z** in the other reports. All labels in the
mathematical proofs refer to these tables. For a unit-row array \(B\), let
\(d(X,B)\) be the Frobenius distance after orthogonal Procrustes alignment,
\(g(B)\) the 210 unordered products, \(f(t)=(2-2t)^{-1/2}\),
\(E(B)=\sum f(g(B)_{ij})\), and \(U_0=167.6416224\).

**Theorem.** On the closed annulus
\[
 .162\le d(X,B)\le .20999
\]
one has \(E(B)>U_0\). Consequently, for a global minimizer **any one** of
the following tests, under any single consistent labelling, implies
congruence to the isolated minimum up to permutation and orthogonal maps.

* \(d(X,B)\le .20999\) or \(\|g(B)-g(X)\|_2\le .5542\).
* The exact score \(D_X\) below is at most .03629, or the rounded score
  using the existing **Z** weights in [cuts.json](../push/projector/cuts.json)
  is at most .03629. In the existing millionths format the new Z limit
  is **36290**. The increase from 8479 uses \(E(B)\le U_0\).
* One of the 24 signed inequalities in [edges.json](edges.json) holds.
  Some need only 44 products. The inequalities include two on the 52
  common edges of the [nine-case labelling](../continuum/labels.json).
* The 57 products on the candidate edges differ from their values at
  \(P\) by at most **.010** each, or just those on the 52 common edges in
  the nine-case labelling differ by at most **.0038** each. This last
  pair of tests uses the global product cap .792. The candidate edges
  need not be known edges of the actual contact graph or triangulation.

These are sufficient tests. Coverage of the entire exterior still requires
other arguments. All implications before applying the prior local theorem
hold without a stationarity condition on \(B\).

## Use and replay

From the checkout root run `bash extend21/replay.sh` with Python 3 and
python-flint 0.8.0. [replay.log](replay.log) contains the Worldstream replay.
The checkers use 120-bit Arb balls, integer input coefficients and positive
interval pivots, with larger symmetric matrices split by Schur complements.
Decimal output is informational. The rounded proposal arrays in
[anchor.xz](anchor.xz), [joint.xz](joint.xz), [cascade.xz](cascade.xz)
and [edges.json](edges.json) are checked directly. The optional numerical
programs [propose.py](propose.py) and [propose_edges.py](propose_edges.py)
write to `extend21/proposed/`. They use NumPy and SciPy, with CVXPY and
Clarabel for the latter program. Use a single BLAS thread for proposals.

For each record \(j\) the labelling \(p_j\) maps common indices to record
indices. For `scope` equal to `chart`, use the permutations of
[chart.json](../advance/final/chart.json). For `layout` and the numbered
scopes, use [labels.json](../continuum/labels.json). A numbered row is
supported on that record's own 57 edges. The row test is exactly
\[
 \sum_{(u,v)\ \mathrm{in\ row.edges}} w_{uv}\,
   t^{\rm record}_{p_j(u),p_j(v)}\ \le\ \mathrm{row.limit}.
\]
In this formula both weights and limit are the supplied integers. To
upper-bound the left side over a box, use the upper endpoint for positive
weights and lower endpoint for negative weights. The two other fields
`d` and `z` enter only the proof. The `center` and `width` fields give
a checked positive control, with widths in millionths.

Common indices here are the indices of candidate record 8. In both
labellings, if \(r\) is `reference_to_record` in
[frontier.json](../advance/final/frontier.json), the reference row
\(i\) is at record position \(p_j(r(i))\). Use this composition for
the 57- and 52-product boxes and for the exchange tests in the common
labelling. The precomputed [other transports](../push/core/README.md)
of the Z projector remain valid with the new limit. They can differ
from this particular labelling.

## 1. Common polynomial comparison

Use [the local theorem](../local/PROOF.md) and
[the two-copy comparison](../push/stationary/README.md) as inputs.
For \(d(X,B)\le .162\), averaging the squared aligned distances to the
two candidate copies as in [the bridge](../bridge/README.md) gives
\[
 .162^2+.05357^2+2(.00251)(.162)<.17399^2.
\]
Thus the previous two-copy theorem applies. Its conclusion identifies
the isolated stationary minimum up to the allowed transformations.
For the Gram implication let \(S=d(X,B)^2\) and
\(\delta=\|g(B)-g(X)\|_2\). Since \(X^TX\succ6.99I\), the two
trace inequalities in the local theorem give
\(S\le3\delta^2/6.99\) and \(S(6.99-S/2)\le\delta^2\).
At \(\delta\le .5542\) these imply \(S<.20999^2\).

The remaining proof starts with the polynomial minorant of the two-copy
comparison. Here are the formulas to specify the certificates completely.
Align \(B\) to \(X\), stack the rows of \(d=B-X\) and put
\[
 Wd=\sum_i x_i\times d_i=0,\qquad Ud=(x_i\cdot d_i)_i,
 \qquad J=I-U^TU,\qquad D_i(d)=|d_i|^2.
\]
Thus \(Ud=-D(d)/2\). For each pair suppress indices and write
\[
 a=x_i\cdot x_j,\quad b=f(a),\quad
 Ld=x_i\cdot d_j+x_j\cdot d_i,\qquad
 Q(d)=d_i\cdot d_j-a(D_i+D_j)/2,
 \quad \ell=b^2 LJ,\quad q=b^2 Q.
\]
Use symmetric polarizations for quadratic forms with two arguments.
Then \(u=b^2(t_{ij}(B)-a)=\ell d+q(d)\).
For \(t>-1\), put
\[
 F(t)=3t+3t^2+t^3,\qquad \Phi(u,t)=u F(t)-1.5t^2-.5t^3.
\]
The inequality \((1-2u)^{-1/2}\ge1+u+\Phi(u,t)\) follows from
\((w-1)^2(w+2)\ge0\) with \(w=(1+t)\sqrt{1-2u}\). Collisions
have infinite energy. Define
\[
 d^T A d=\sum b^3 Q(d),\quad k=5.5,\qquad
 A_f=JAJ+kU^TU,\quad B_f=kU-UAJ,\quad K=UAU^T+kI.
\]
For arbitrary auxiliary coefficients \(r_0\) and \(t\) over rows and
pairs respectively, define
\[
 \mathcal P(d)=d^TA_fd+D(d)^TB_fd+\tfrac14D(d)^TKD(d)
 -r_0^T(Ud+D(d)/2)+\sum b\Phi(u,t).
\]
Substituting the unit constraints recovers \(d^TAd\) in the row terms.
Hence \(E(B)-E(X)\ge\nabla_S E(X)\cdot d+\mathcal P(d)\).
[algebra.py](algebra.py) checks \(K\succ0\) and
\(E(X)-U_0>.00000627+.5\|\nabla_S E(X)\|\). All applications have
\(\|d\|<.5\). Set \(H_0=A_f+1.5\sum b\ell^T\ell\).

Here is a common matrix operation. For transverse directions \(h=Mv=Zz\)
with \(Z=M\Lambda^{-1/2}\), diagonal \(\Lambda>0\), and \(V=v\otimes z\),
let \(\mathcal L V\) be the stacked array
\[
 (\sqrt b\,q(h),\ \sqrt b\,(\ell h)^2,\ D(h)).
\]
Each quadratic uses one copy of \(M\) and one of \(Z\). The fourth-order
matrix is \(B_4=\gamma I+\mathcal L^T J_0\mathcal L\) with
\[
 J_0=\left(\begin{bmatrix}-a_0&1.5\\ 1.5&b_0\end{bmatrix}
 \otimes I_{210}\right)\oplus K/4.
\]
Both checkers verify that \(H=\gamma J_0^{-1}+\mathcal L\mathcal L^T\)
has 210 negative and 231 positive eigenvalues, by its trailing positive
block and a negative Schur complement. Since \(J_0\) has the same
inertia, the two Schur complements of
\(\left[\begin{smallmatrix}\gamma I&\mathcal L^T\\
\mathcal L&-J_0^{-1}\end{smallmatrix}\right]\) give \(B_4\succ0\).
The inverse used in the certificates is
\[
 B_4^{-1}=(I-\mathcal L^T H^{-1}\mathcal L)/\gamma .
\]

## 2. Annular exclusion

[verify.py](verify.py) works at \(R=.210\). Project the first 39 spatial
columns of `anchor.xz` onto the common kernel of \(U,W\) by
\(J-W^T(WW^T)^{-1}W\). Let \(Y\) be the first three columns and \(M\)
the remaining 36 followed by the 21 radial columns \(U^T\).
The diagonal weights for \(Z=M\Lambda^{-1/2}\) are the last 36 tangent
weights followed by copies of 5.5. The code checks that the squared
singular values of \([Y,M]\) lie in \((.9999999,1.000001)\),
\(\Lambda\succ .3025 I\) and \(Z^T H_0 Z\succ .9999999 I\).
These 60 columns span \(\ker W\).

Write \(d=Yy+Mv_0\), \(r=|y|\), so \(r^2+|v_0|^2\le R^2\).
Use a fourth-degree correction
\[
 p=Yy+M\sigma(y),\qquad h=d-p=Mv=Zz,\qquad
 v=v_0-\sigma(y),\qquad t=\ell d+\alpha(y).
\]
The proposal stores the degree-two through degree-four coefficients of
\(r_0,\alpha\) and a spatial array multiplied by \(M^T\) to form
\(\sigma\), all in units of \(10^{-13}\). No exact optimality of the
corrections is used. Write \(P_0=\mathcal P(p)\),
\(G=\partial_z\mathcal P(p+Zz)|_{z=0}\). The essential gain comes from
simultaneously treating the two mixed degrees \(y\otimes z\) and
\(y^{[2]}\otimes z\) and using the shifted norm \(|v+\sigma_2|\).
Here \(y^{[j]}_i=\sqrt{\binom ji}y^i\) for multi-indices \(|i|=j\),
and polynomial subscripts indicate homogeneous degree.

For the expansion set \(t_p=\ell p+\alpha\), \(u_p=\ell p+q(p)\),
\(x=\ell h\), \(Q_1=q(h)\), \(g=2q(p,h)\). In the next display use
\(t,u\) for \(t_p,u_p\). The pair terms of degrees two through five
in \(h\) before the factor \(b\) are
\[
\begin{aligned}
 &F(t)Q_1+F'(t)gx+(1.5+4.5t+3t^2+3u+3ut)x^2,\\
 &F'(t)Q_1 x+(2.5+3t+u)x^3+3(1+t)gx^2,\\
 &3(1+t)Q_1 x^2+x^4+gx^3,\qquad Q_1 x^3.
\end{aligned}
\]
For the row part expand \(D(p+h)=D(p)+2D(p,h)+D(h)\) directly.
The quadratic is \(z^TZ^T H_0 Zz+z^T A_2(y)z\) and the cubic is
\(2z^T C V+z^T A_3(y)\mathcal L V\), where both \(A_i\) have zero
constant. The pure cubic is
\[
 2z^T C V=D(h)^T B_f h+\sum b(3x Q_1+2.5x^3).
\]
In `joint.xz` the proposed coefficients have seven fractional decimal
digits. The verifier repairs the pure cubic exactly. If the residual
in \(z_i z_j z_k\) has fully symmetrized tensor \(T_{ijk}\), add
\(\sqrt{\Lambda_i}T_{ijk}/2\) in the slot multiplying \(2v_i z_j z_k\).
For the linear part of \(A_2\) only skew contributions are free. The
additional six skew blocks with \(y^{[2]}\) also vanish identically.

For clarity define
\[
 u_*=\sqrt{R^2-r^2},\quad s_*=1.5r^3+8.8r^4,\quad
 c=u_*+1.35r^2+s_*,\quad x_*=1.733c,
\]
\[
 t_*=.674r+.744r^2+.781r^3+4.43r^4,\qquad
 g_*=2.4r+3.8r^2+4.4r^3+21r^4.
\]
The certified bounds are \(|\sigma_2|\le1.35r^2\),
\(|\sigma_3|+|\sigma_4|\le s_*\), \(|v|\le c\),
\(\max |x|\le x_*\), \(\max|t_p|\le t_*\) and
\(\sum b g^2\le g_*^2 |z|^2\). In particular \(x_*+t_*<1\).
Put \(l=.75-(3t_*+x_*)^2/1.2>0\). By completing squares,
\[
 |(3t+x)Q_1 x^2|\le .30Q_1^2+((3t_*+x_*)^2/1.2)x^4,
 \quad |gx^3|\le l x^4+g^2 x_*^2/(4l).
\]
Thus use \(a_0=.30,b_0=.25\) in \(J_0\) at the cost of
\((x_*g_*)^2|z|^2/(4l)\).

The matrix in `lmi` checks nonnegativity on the independent blocks
\((z,y\otimes z,y^{[2]}\otimes z,V)\). Its quadratic form after
substitution is exactly
\[
\begin{aligned}
 &z^TA_{2,\le4}(y)z+2z^TCV+z^TA_{3,\le2}(y)\mathcal L V
 +V^T\mathcal L^TJ_0\mathcal L V\\
 &\quad+\left[.343+11.5(r^2+|v+\sigma_2|^2)+35(r^4-R^2r^2)\right]|z|^2.
\end{aligned}
\]
For degrees \(i+j\) distributed over the two homogeneous blocks of
orders \(i,j\), multiply coefficient \(A_{a+b}\) by
\(\sqrt{\binom{i}{a}\binom{j}{b}}/\binom{i+j}{a+b}\).
The multinomial convolution recovers the original polynomial.
The last block is eliminated by the inverse above with \(\gamma=11.5\).

For each remaining degree divide the coefficient matrices by square
roots of multinomial coefficients and stack them. Since
\(|y^{[j]}|=r^j\), the operator norm times \(r^j\) bounds the result.
Write \(F_2,F_3\) for the polynomials with the following coefficients.

| Polynomial | Degrees | Coefficients in ascending degree |
|---|---|---|
| \(F_2\) | 5 to 12 | 18, 66, 27, 197, 38, 40, 33, 109 |
| \(F_3\) | 3 to 8 | 21, 87, 17, 22, 20, 76 |

The respective norm bounds apply to \(A_2\) and \(A_3\mathcal L\).
For a stacked matrix \(N\) the latter test uses
\(V_0=\mathcal L\mathcal L^T\succ0\) and
\(V_0 N^T N V_0\prec b^2 V_0\), equivalent to \(\|N\mathcal L\|<b\).
On 5000 intervals of \(r\) the checker verifies
\[
 .9999999-.343-11.5(R^2+2s_*u_*+s_*^2)
 +35 r^2(R^2-r^2)-F_2(r)-c F_3(r)-(x_*g_*)^2/(4l)>.013.
\]
This uses \(r^2+|v+\sigma_2|^2\le R^2+2s_*u_*+s_*^2\).
Completing the square in \(z\) leaves
\[
 E(B)-U_0>.00000627+P_0-|G|^2/(4\cdot.011)+.002|z|^2 .
\]

The first three terms on the right exceed \(.0005r^2-.000005\).
To check this, charge all terms odd in \(y_1\) or \(y_2\) by their
absolute coefficients times \(R^{\rm degree}\). On 2048 intervals for
\(y_0\), use Horner evaluation and degree-16 Bernstein coefficients in
\(y_1^2,y_2^2\) over their triangle of size \(R^2-y_0^2\).
In general the contribution of \(v^i\) at index \(j\) on
\(\sum v_k\le b, v_k\ge0\), degree \(d\), is
\[
 b^{|i|}\prod_k\binom{j_k}{i_k}
 /\left(\binom d{|i|}\binom{|i|}{i}\right).
\]
The same formula on the unit simplex with degree 128 checks the squared
norms of the homogeneous corrections in the three squared coordinates.
When \(r\ge .10\) the result follows. At smaller \(r\) use the annulus
lower endpoint and \(|z|^2\ge .3025|v|^2\) to get
\[
 .002|z|^2\ge .002(.3025)
 \left(\sqrt{.162^2/1.000001-.10^2}-1.35(.10)^2-s_*(.10)\right)^2
 >.000005.
\]
This completes the strict exclusion.

## 3. Contraction of the affine projector score

Let \(\Pi=X(X^TX)^{-1}X^T\). The exact score is
\[
 D_X(B)=\|(I-\Pi)B\|_F^2=18-2\sum_{i<j}\Pi_{ij}t_{ij}(B).
\]
[cascade.py](cascade.py) verifies the existing Z weights to within two
integer units of \(-2^{43}\Pi_{ij}\). Hence either the exact test
or \(18+2^{-42}\sum w_{ij}t_{ij}\le .03629\) implies
\(D_X\le\epsilon=.0362900003\).

Start with the [projector lemma](../push/projector/README.md).
In its notation \(L=7.01\) and \(a=2.641\) are verified directly.
For \(e=\sqrt\epsilon\) take \(t\) from the larger root in
\(\sqrt{1+t}\) of
\[
 \sqrt a\,t=2\sqrt{1-a/L}\,e\sqrt{1+t}+e^2.
\]
The lemma and scalar checks give
\(S\le\epsilon+L(t/(1+\sqrt{1-t}))^2<.999999(.38)^2\).

The next four implications use \(E(B)\le U_0\). Put \(\mu=4.4\).
For each row of the table prove
\[
 S<.999999 R^2\quad\Longrightarrow\quad
 E(B)-U_0>\mu(S-\chi D_X(B)).
\]

| \(R\) | \(\chi\) | \(a_0\) | \(\gamma\) |
|---|---|---|---|
| .380 | 2.4 | .350 | 4.381 |
| .300 | 1.6 | .290 | 7.280 |
| .245 | 1.35 | .230 | 9.613 |
| .224 | 1.215 | .205 | 12.501 |

Use \(p=0,r_0=0,t=\ell d\) in the preceding expansion. Take \(h=d=Mv=Zz\)
in all 60 directions of \(\ker W\), projecting the stored columns by
\(I-W^T(WW^T)^{-1}W\). Each basis and diagonal weight table in
`cascade.xz` has scale \(10^{10}\). Check
\[
 M^TM\succ .999999I,\qquad
 Z^T\big[H_0+\mu((\chi-1)I-\chi\Pi\otimes I_3)\big]Z\succ .999999I .
\]
The shift subtracts \(\mu(S-\chi D_X)\) since
\((I-\Pi)X=0\). We have \(|v|<R\) and the checker bounds
\(|\ell d|<2a_0<1\). Apply
\(|x^3 Q_1|\le a_0(Q_1^2+x^4)\), so \(b_0=1-a_0\)
in \(J_0\).

To verify the cubic directly, write the fully symmetrized coefficients
in \(z\) as \(T_{ijk}\). With \(a_i=1/\Lambda_i\), use
\[
 C_{k,ij}=\frac{3\sqrt{a_i}\,T_{ijk}}{2(a_i+a_j+a_k)}.
\]
In \(2z^T C(v\otimes z)\) the three cyclic placements sum to the
desired cubic, since \(v_i=\sqrt{a_i}z_i\). The code uses the sum of
six raw tensor entries divided by four for the numerator factor
\(3T_{ijk}/2\). Completing the square in \(V\) and verifying
\[
 C B_4^{-1}C^T\prec(.999999-\gamma R^2)I
\]
gives the claim using \(|V|^2\le R^2|z|^2\).
After each step \(S<\chi\epsilon\), below the next input or below
\(.20999^2\) in the last step. This yields entry to Section 2.

## 4. Signed tests using 44 to 57 products

For any unit-row reference \(A\), put \(a_{ij}=A_i\cdot A_j\).
By convexity \(f(t)\ge f(a)+f'(a)(t-a)\), where \(f'(a)=f(a)^3\).
Take a symmetric matrix \(S\) with diagonal \(d_i\) and entries
\(S_{ij}=(f'(a_{ij})+w_{ij})/2\) elsewhere. Use zero for omitted
weights. If \(S\succ z(I-\Pi)\), \(z>0\), then
\[
 E(B)\ge\sum_{i<j}(f(a_{ij})-a_{ij}f'(a_{ij}))-\sum_i d_i
    +zD_X(B)-\sum_{i<j} w_{ij}t_{ij}(B).
\]
Indeed \(\operatorname{tr}(B^TSB)\ge zD_X(B)\).
[edges.py](edges.py) verifies the matrix comparison using \(P\) or
the exchanged reference in each row. Here \(w,d,z\) and the limiting
score are the integers in the file divided by \(10^8\).
At \(D_X=.03629\) and the limiting score, the right side is strictly
above \(U_0\). Thus \(E\le U_0\) and the signed test force
\(D_X<.03629\). No angle or contact information is needed for this
conclusion. A box test can use any single row, including when some of
its edges are absent in the realized contact graph.

## 5. Entry from 52 or 57 intervals

The angular check [angles.py](angles.py) places \(P\) in the candidate
record using \(r\) above. Suppose \(E(B)\le U_0\) and every product
is at most .792. The candidate edge and face lists below always refer
to index 8. For the 52-product test first give each shared edge its
interval of half-width .0038. The missing five are computed below.
For the 57-product test start directly with half-width .010 on each
candidate edge.

Write \(D(a,b,c)=1+2abc-a^2-b^2-c^2\).
For two unit anchors with product \(a\), and two more vectors with
anchor products \((b,c),(d,e)\), the same-side value of their mutual
product is
\[
 \frac{(b+c)(d+e)}{2(1+a)}
 +\frac{(b-c)(d-e)}{2(1-a)}
 +\frac{\sqrt{D(a,b,c)D(a,d,e)}}{1-a^2}.
\]
This follows by resolving along the anchor sum, difference and normal.
For each used pair of incident faces both determinants are positive and
this value exceeds .792. Hence their third vertices have to lie on
opposite sides of the plane of the anchors. The determinant bounds use
its value at the box center and interval bounds for its three first
derivatives.

For each missing edge \(ij\) take the vertex \(k\) in the table.
The link of \(k\) is a five-cycle. Traverse the four known sectors from
\(i\) to \(j\) along the complement of the deleted sector.
The opposite-side test along the three internal rays forces the four
turns to have the same sign. At radial products \(p,q\) and opposite
product \(s\), the unsigned turn is
\[
 \alpha=\arccos\frac{s-pq}{\sqrt{(1-p^2)(1-q^2)}}.
\]
With \(a=t_{ki},b=t_{kj}\), this gives
\[
 t_{ij}=ab+\sqrt{(1-a^2)(1-b^2)}\cos\left(\sum\alpha\right).
\]
The checker evaluates the expression at the center and encloses its
variation with the derivative on the whole product box, combining
the contributions to each variable before taking absolute values.
Here \(\partial_p\alpha=(q-ps)/((1-p^2)\sqrt D)\),
\(\partial_q\alpha=(p-qs)/((1-q^2)\sqrt D)\), and
\(\partial_s\alpha=-1/\sqrt D\).

| \(ij\) | \(k\) | Derived half-width in millionths |
|---|---|---|
| 0,4 | 5 | 36434 |
| 2,7 | 8 | 34533 |
| 4,10 | 11 | 37553 |
| 6,7 | 14 | 34533 |
| 9,17 | 16 | 37057 |

With all 57 intervals available, repeat the same-side test on every
candidate edge. Each vertex link is verified to be a cycle, so its
successive turns all have one sign and its total unsigned angle is at
least \(2\pi\) and a multiple of \(2\pi\). A small spherical face of
positive products \(x,y,z\) has area
\[
 A(x,y,z)=2\arctan\frac{\sqrt{D(x,y,z)}}{1+x+y+z}.
\]
By spherical excess, the sum of the 38 areas is the sum of all the
link angles minus \(38\pi\). This is an integer multiple of \(2\pi\)
at least \(4\pi\). The checked upper bound is \(<6\pi\), hence the
sum is exactly \(4\pi\). At \(P\) direct interval evaluation also
gives the sum within \(10^{-20}\) of \(4\pi\).

Put \(a=g(P),\Delta=g(B)-a\). Let \(c_e\) be the derivative of the sum
of candidate face areas in edge \(e\) at \(a\), extended by zero to
other pairs. Set \(\mu=3.878\). Build a stress matrix by putting
\(S_{ij}=(f'(a_{ij})+\mu c_{ij})/2\) and setting
\(S_{ii}=-\sum_{j\ne i}S_{ij}a_{ij}\). The verified matrix inequality is
\[
 S\succ1.15(I-\Pi)-.0004 I.
\]
Write \(R_e=f(a_e+\Delta_e)-f(a_e)-f'(a_e)\Delta_e\ge0\). The trace
argument now gives
\[
 E(B)\ge E(P)+1.15D_X(B)-21(.0004)-\mu c\cdot\Delta
   +\sum_{e\text{ candidate}} R_e .
\]
For each face the loss to bound is
\[
 \mu\big[A(a)+A'(a)\Delta-A(a+\Delta)\big]
   -\tfrac12\sum_{e\text{ in face}}R_e ,
\]
where the area arguments use just the three corresponding products.
Summing recovers the required loss up to \(\mu10^{-20}\).

For reproducibility, if \(q=y+z-x-1\), the derivatives used are
\[
 A_x=\frac q{(1+x)\sqrt D},\qquad
 A_{xx}=-\frac{y+z}{(1+x)^2\sqrt D}
        +\frac{q(x-yz)}{(1+x)D^{3/2}},\qquad
 A_{xy}=\frac{(1-z)(1+z-x-y)}{D^{3/2}}.
\]
The Hessian of the loss is \(-\mu A''-1.5\operatorname{diag}(f^5)\).
At displacement \(s\Delta\), bound its quadratic form on \(\Delta\)
by replacing negative diagonal upper bounds by zero. The resulting
quadratic is separately convex, so it suffices to test the box corners.
The off-diagonal signs have product one. On each interval
\([(i-1)/12,i/12]\) the Hessian is enclosed on the enlarged box
of widths multiplied by \(i/12\). The integral Taylor remainder
weights this bound by \((2(12-i)+1)/(2\cdot12^2)\).
For either input test, at \(D_X(B)\ge .03629\) the resulting lower
bound exceeds \(U_0+.001\). This contradiction proves entry to
Section 3 without imposing any remaining product restrictions beyond
the global cap.
