# Local uniqueness for 21 points

Normalize each integer row of `reference.txt` separately to obtain $P$. Use
$g(X)=(x_i\cdot x_j)_{i<j}$, $d(X,B)=\min_{O\in O(3)}\|BO-X\|_F$
and $E(X)=\sum_{i<j}|x_i-x_j|^{-1}$. The involution $\tau$ on the rows, in
zero-based notation, is

~~~
[1,0,5,3,9,2,20,16,8,4,19,11,13,12,15,14,7,17,18,10,6].
~~~

**Theorem.** A stationary tuple $X_*$ exists with $d(P,X_*)<10^{-99}$.
For any labelled tuple $B$ of 21 unit vectors satisfying either

$$
 \|g(B)-g(P)\|\le 0.2695 \quad\text{or}\quad d(B,P)\le 0.10199 ,
$$

we have

$$
 E(B)-E(X_*)\ge 0.0008\,\min\{d(B,X_*)^2,d(\tau B,X_*)^2\}.
$$

Equality of energies implies orthogonal congruence with **the original labels**.
The input labels are held fixed when testing membership. In the proof of
the larger estimate alone, one may exchange the labels by $\tau$ before
alignment, choosing whichever gives the smaller distance to $X_*$. The
exchanged copy lies outside both original membership tests. The estimate
asserts uniqueness of the minimum. The [stationary-point corollary](MIDPOINT.md)
shows that higher-energy stationary tuples also occur in the region.

With the smaller thresholds $0.2114$ or $0.07999$ respectively, one also has
$E(B)-E(X_*)\ge 0.0002\,d(B,X_*)^2$. Both estimates hold with squared Gram
distances in place of squared aligned distances if the coefficient is divided
by 15. A global proof still needs to place a minimizer in one of these regions,
allowing an initial arbitrary labelling.

Run `python3 -B check.py` with python-flint 0.8.0. The only inputs are
`reference.txt` from the 17–32 study and `basis.txt`, a rounded tangent basis
with scaling weights. `make_basis.py` is an optional numerical generator.
The verifier checks spanning and all norm and curvature claims directly.
It uses Arb at 420 bits for the reference and 180 bits for the comparison,
with strict positive interval pivots for symmetric elimination. Decimal
diagnostics and `replay.txt` are for display. The checked integer on the first
line of the replay equals $\lfloor 10^{100}E(X_*)\rfloor$.

## Alignment and passage to the theorem

The comparison below works about every unit-row $X$ within $10^{-43}$
coordinatewise of $P$. Align $B$ so $X^TB\succeq 0$ by singular value
decomposition. Let $d=B-X$, $S=\|d\|_F^2$, $M_0=d^Td$, $R=X^TX$,
$T=X^Td=T^T$ and $\delta=\|g(B)-g(X)\|$. Expansion gives

$$
\delta^2=\mathrm{tr}(RM_0)+\|T+M_0\|_F^2-\|M_0\|_F^2/2
=\|M_0+\sqrt2 T\|_F^2/2+
\mathrm{tr}\big[M_0(R+(2-\sqrt2)T)\big].
$$

Since $6.99I\prec R\prec 7.01 I$ and $T\succeq-R$, the second expression
gives $S\le 3\delta^2/6.99$. Then the first gives
$S(6.99-S/2)\le\delta^2$. The linear part of the full Gram change has
Frobenius norm at most $2\sqrt{7.01 S}$, hence
$\delta\le\sqrt{14.02 S}+S/\sqrt2$. Allowing $10^{-40}$ for the shift of
either center, the larger thresholds above imply $S<0.9999999(0.102)^2$,
and the smaller imply $S<0.9999999(0.08)^2$. In either case $\delta^2\le15S$.

We prove the comparison
$E(B)-E(X)\ge \nabla_S E(X)\cdot d+\mu S$
for the smaller bound with $\mu=0.0002$. The larger bound with $\mu=0.0008$
uses the closer of $B,\tau B$ before alignment, so the distance can only
decrease. To get $X_*$ first minimize on the closed smaller Gram ball, with
infinite energy at collisions. At $P$ the spherical gradient has norm
below $10^{-105}$. The comparison forces every such minimizer to be within
$10^{-99}$ of $P$ after alignment and of energy at least $E(P)-10^{-200}$.
The check encloses this entire energy interval between consecutive multiples
of $10^{-100}$. A minimizer is interior, hence stationary. Use it as $X$ in
both comparisons to obtain the stated growth estimates.

The alternative copy cannot give equality on the stated domain.
The checker gives $\|g(\tau X)-g(X)\|>0.28314$. It also constructs a
reflection $O=I-2vv^T/(v^Tv)$, $v=(2382255,7882202,5674130)^T$.
Write $F=(\tau X)O$ and $D=F-X$. Then $0.01144<\|D\|^2<0.01146$,
the symmetric part of $X^TF$ is positive definite, and its skew part has
Frobenius norm below $10^{-5}$. For any orthogonal $U$ the trace pairing with
the symmetric part is at most its trace by diagonalization. The skew part
contributes at most $\sqrt3\,10^{-5}$. Thus $d(X,\tau X)^2\ge
0.01144-4\cdot10^{-5}>(0.106)^2$. The margins absorb the shift from $X_*$ to $P$.

## A polynomial lower bound

Now stack the rows of $d$ as a 63-vector. Let $Ud=(x_i\cdot d_i)_i$,
$J=I-U^TU$, $Wd=\sum_i x_i\times d_i=0$, $D_i(d)=|d_i|^2$. The unit
constraints give $Ud=-D(d)/2$. For pair $ij$ put
$a=x_i\cdot x_j$, $b=(2-2a)^{-1/2}$ and

$$
 Ld=x_i\cdot d_j+x_j\cdot d_i,\qquad
 Q(d)=d_i\cdot d_j-a(D_i(d)+D_j(d))/2,\qquad
 l(d)=b^2LJd,\qquad q(d)=b^2Q(d).
$$

Quadratic forms with two arguments mean their symmetric polarizations.
The scaled Gram change is $u=l(d)+q(d)$. For any $t>-1$ the inequality

$$
 (1-2u)^{-1/2}\ \ge\ 1+u+\Phi(u,t),\qquad
 \Phi(u,t)=u(3t+3t^2+t^3)-1.5t^2-0.5t^3
$$

follows by factoring $(w-1)^2(w+2)\ge0$ at $w=(1+t)\sqrt{1-2u}$.
Collisions need no comparison. Define $d^TAd=\sum b^3Q(d)$, $k=5.5$,

$$
 A_f=JAJ+kU^TU,\qquad B_f=kU-UAJ,\qquad K=UAU^T+kI.
$$

The checker verifies $0\prec K\prec5.501I$. For any pair polynomial $\alpha$
and row polynomial $\rho$ to be specified, put $t=l(d)+\alpha$. After
subtracting $\nabla_S E(X)\cdot d=\sum b\,l(d)$ the energy difference is at
least

$$
 \mathcal P(d)=d^TA_fd+D(d)^TB_fd+D(d)^TKD(d)/4
 -\rho^T(Ud+D(d)/2)+\sum b\,\Phi(u,t).
$$

Indeed $d=Jd-U^TD(d)/2$ on the sphere and the terms involving $k$ add up to
$k\|Ud+D(d)/2\|^2=0$. All ensuing polynomials may be evaluated off the sphere.

## Three soft coordinates

Project the 39 input columns by $J-W^T(WW^T)^{-1}W$. Denote the first three
by $Y$ and the remaining 36 followed by $U^T$ by $M$. The matrix $[Y,M]$
spans $\ker W$ with squared singular values between $0.9999999$ and $1.000001$.
Write $Z=M\Lambda^{-1/2}$ with the 36 supplied weights followed by 21 copies
of $k$. All weights exceed $0.55^2$. Decompose $d=Yy+Mw_0$ and let $r=|y|$.
The two input regions give $r^2+|w_0|^2\le R^2$ for $R=0.08,0.102$ respectively.
In the larger case the choice of labelling gives $\|d\|\le\|d-D\|$, with
$D$ the reflected difference above. The first entry of $D^T[Y,M]$ is below
$-0.1065$, and the remaining entries have norm below $0.0102$. Thus
$D^Td\le0.01146/2$ implies $y_0\ge-0.066$.

Write $v=Yy$, $a_1=l(v)$, $a_2=q(v)+1.5a_1^2$ and set $\alpha=a_2$.
The cubic with $\alpha=\rho=0$ is

$$
 C(d)=D(d)^TB_fd+\sum b(3l(d)q(d)+2.5l(d)^3).
$$

Choose $\rho=U\nabla C(v)-kD(v)$ and
$R_h=-Z^T(\nabla C(v)-U^T\rho)/2$. The quadratic correction
$p_2=ZR_h$ approximately cancels the transverse gradient. Put

$$
 p=v+p_2,\qquad d=p+h,\qquad h=Zz=Mw,\qquad c=|w|,\quad H=|z|.
$$

The verifier bounds $\|\Lambda^{-1/2}R_h\|\le1.87r^2$, so
$c\le\sqrt{R^2-r^2}+1.87r^2$, $H\ge0.55c$ and $S\le1.1r^2+7H^2$.
The pair parameter satisfies $|t|\le0.70r+0.76r^2+1.74c<1$.

The checker computes the constant $\mathcal P(p)$ and linear coefficient
$\partial_z\mathcal P(p+Zz)|_{z=0}$ as ternary polynomials. For a homogeneous
part of degree $j$, divide its monomial columns by the square roots of the
multinomial coefficients. The resulting matrix norm times $r^j$ bounds
its value, since the rescaled monomial vector has norm $r^j$. The linear
contribution has magnitude at most $rH\,g(r)$ with

$$
 g(r)=10^{-10}(1+r)+3.73r^2+4.71r^3+2.1r^4+2.7r^5+0.4r^6(1+r).
$$

The constant is at least $\beta r^2$ with $\beta=0.00054$ in the smaller
region, $0.0012$ in the larger, and $0.0065$ for $r\ge0.075$ in the larger.
To check this, charge the sum of absolute coefficients odd in $y_1$ or $y_2$
times $r^2$, valid since every degree is at least two. Group the rest as
$x^2f+y_1^2g_1+y_2^2g_2$ with $x=y_0$. On 2000 intervals of $x$ use
$0\le y_1^{2j}y_2^{2k}\le(R^2-x^2)^{j+k}$. With a common lower bound $m$
for $g_1,g_2$, check the affine lower bound $m+(f-m)x^2/r^2$ at the endpoints
of the range of $x^2/r^2$. These are $x^2/R^2$ and 1, with the second
replaceable by $x^2/(0.075)^2$ when the extra lower bound on $r$ applies.

## Bounding the remaining coefficients

The pair norm below means $\|v\|_b^2=\sum b v^2$. Products of pair arrays
are entrywise. Reuse $t,u$ now at $p$ and write $X_1=l(h)$, $Q_1=q(h)$,
$G=2q(p,h)=G_1+G_2$ split by $p=v+p_2$. With $P(t)=3t+3t^2+t^3$, the
terms of degrees two through five in $h$ of
$\Phi(u+X_1+G+Q_1,t+X_1)$ are

$$
\begin{aligned}
 &P(t)Q_1+P'(t)GX_1+(1.5+4.5t+3t^2+3u+3ut)X_1^2,\\
 &P'(t)Q_1X_1+(2.5+3t+u)X_1^3+3(1+t)GX_1^2,\\
 &3(1+t)Q_1X_1^2+X_1^4+GX_1^3,\qquad Q_1X_1^3 .
\end{aligned}
$$

For the row part use $D(p+h)=D(p)+2D(p,h)+D(h)$ and discard the positive
squares $D(p,h)^TKD(p,h)$ and $D(h)^TKD(h)/4$. The checker proves the
following lower bounds on the sum.

* The pure quadratic is at least $0.9999999H^2$ by the metric
  $A_f+1.5\sum b\,l^Tl$ restricted via $Z$.
* The terms linear in $y$, quadratic in $h$ are at least $-4.3rH^2$.
  `H2` forms the coefficient of $h^2$ in $C(v+h)$, stacks its matrices,
  and checks their joint operator norm. The pure cubic is at least
  $-3.6cH^2$. To see the normalization, write $C(Zz)=\sum A_{ijk}z_i z_j z_k$.
  For the contraction $w_i z_j z_k$ use coefficients
  $(A_{ijk}+A_{jki}+A_{kij})\sqrt{\lambda_i}\lambda_i^{-1}/
  (\lambda_i^{-1}+\lambda_j^{-1}+\lambda_k^{-1})$.
  Cyclic summation recovers the cubic. `hard_cubic` bounds the operator
  from $z$ to the array indexed by $(i,j)$.
* The $y^2 h^2$ terms are at least $-6r^2H^2$ by symmetric elimination on
  $y\otimes z$. The matrix `mixed` combines `H2` at $p_2$, the row term
  $(KD(v)-\rho)^TD(h)/2$ and the remaining pair terms

$$
 3(a_2+a_1^2)Q_1+
 (4.5a_2+3q(v)+6a_1^2)X_1^2+6a_1G_1X_1.
$$

Here are details on the higher-order estimates used by `factor`. Each entry
in the following table is a matrix norm test by flattening the input tensors,
using $v=Yy$, $p_2$ linear in $y\otimes y$, and either $h=Zz$ or $h=Mw$.
In particular for a quadratic in $h$ use one copy of each. A stacked array
also bounds contraction against one of its row indices by Cauchy–Schwarz.

| Quantity | Upper bound |
|---|---|
| $\|Q_1\|_b,\ \|X_1^2\|_b,\ \max \lvert X_1\rvert$ | $2.34cH,\ 1.75cH,\ 1.74c$ |
| $\|G_1\|_b,\ \|G_2\|_b$ | $2.44rH,\ 3.85r^2H$ |
| $\|6a_1X_1\|_b,\ \|4a_1 X_1+3G_1\|_b$ | $3.7rH,\ 5.5rH$ |
| $\|D(h)\|,\ \|D(v,h)\|,\ \|D(p_2,h)\|$ | $1.09cH,\ 0.37rH,\ 1.04r^2H$ |
| $\|2D(v,p_2)\|,\ \|D(p_2)\|$ | $0.65r^3,\ 1.05r^4$ |

To check the remaining pair terms of degree two in $h$, let $a,b_0,c_0,d_0,e_0$
be per-pair monomial norm bounds for the coefficients of $t_1,t_2,u_2,u_3,u_4$,
subscripts indicating degree in $y$. Here $u_1=t_1$. With $\epsilon=0.11$ put
$T=a+\epsilon b_0$, $V=c_0+\epsilon d_0+\epsilon^2e_0$. Define

$$
\begin{aligned}
 A_0&=6ab_0+3\epsilon b_0^2+T^3,\\
 B_0&=3(d_0+\epsilon e_0)+3(2ab_0+\epsilon b_0^2)
      +3(b_0(a+\epsilon V)+aV),\\
 C_0&=6T+3\epsilon T^2,\quad D_0=6b_0+3T^2,\quad E_0=3b_0+V .
\end{aligned}
$$

After retaining degrees through two in $y$, the $Q_1,X_1^2$ residuals
are bounded absolutely by $r^3(A_0|Q_1|+B_0 X_1^2)$. The weighted sum of
the parenthesis is at most $28H^2$ by matrix comparison, using
$|Q_{ij}(h)|\le (D_i(h)+D_j(h))/2-(x_i\cdot x_j)h_i\cdot h_j$.
For the mixed term, $|P'-3|\le r C_0$ and $|P'-3-6t_1|\le r^2D_0$.
Also $|3t+u-4t_1|\le r^2 E_0$. The verified pair norms of $X_1$ times
$C_0,D_0,E_0$ are at most $6.1H,8.5H,6H$ respectively.

For clarity put $q_*=2.34$, $x_*=1.75$, $t_*=0.70+0.76r$,
$g_*=2.44+3.85r$, $k_*=5.501\cdot1.09$. The displayed formulas,
the table and Cauchy–Schwarz give losses bounded by
$(L_2r^3+L_3rc+L_4c^2)H^2$ with

$$
\begin{aligned}
 L_2={}&28+6.1\cdot3.85+8.5\cdot2.44+
 k_*(0.65+1.05r)/(2\cdot0.55),\\
 L_3={}&3.7q_*+5.5x_*+0.37k_*\\
 &+r(8.5q_*+6x_*+3(3.85+t_*g_*)x_*+1.04 k_*),\\
 L_4={}&(3+3rt_*+1.74c)q_* x_*+1.74r g_* x_* .
\end{aligned}
$$

The row contributions to $L_2,L_3$ come from
$(K(D(p)-D(v)))^TD(h)/2$ and $D(p,h)^TKD(h)$.
The pair term $X_1^4$ is nonnegative.

## Final scalar check

The total lower bound is
$\beta r^2-rH g(r)+F H^2$ with

$$
 F=0.9999999-4.3r-3.6c-6r^2-L_2r^3-L_3rc-L_4c^2 .
$$

Subtract $\mu(1.1r^2+7H^2)$. The verifier divides $[0,R]$ into 150
intervals. On each, with endpoints $l,u$, divide
$[0,\sqrt{R^2-l^2}+1.87u^2]$ into 50 intervals for $c$. The upper endpoints
give a lower bound for $F$ and an upper bound for $g(r)$. The quadratic in
$H/r$ is checked at its vertex or the lower endpoint
$0.55\,c_{\rm low}/u$ if the vertex lies below it. The verified positive
leading coefficient covers $r=0$ as well. This proves both comparisons.

