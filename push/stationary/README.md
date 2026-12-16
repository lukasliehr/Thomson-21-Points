# Local tests for the 36 difficult maps

These are certified stopping tests for a global search. Each one can also
be used with any other graph and any transported labelling satisfying its
hypotheses. **The computations do not prove that the entire domain of any
graph lies inside its test region.**

Normalize the integer tables row by row. As in the
[local theorem](../../local/PROOF.md), $d$ is the orthogonal Procrustes
distance, $g$ contains the 210 unordered products, $P$ is the normalized
[reference](../../local/reference.txt), and $X_*$ is stationary within
$10^{-99}$ of $P$ after alignment. Write $\delta_X(B)=\|g(B)-g(X)\|_2$.
All numbers used as bounds are rational.

## Results

1. **Candidate.** If $\delta_P(B)\le .4595$ or $d(P,B)\le .17399$, then
   $$
   E(B)-E(X_*)\ge .0001\,\min\{d(B,X_*)^2,d(\tau B,X_*)^2\}.
   $$
   The permutation $\tau$ is the diagonal exchange in the local theorem.
   Both labelled copies can occur. The conclusion identifies the minimum
   up to relabelling and orthogonal transformations. No scalar measurement,
   stationarity hypothesis on $B$, or graph restriction is required.
2. **Exchange table.** The same conclusion holds when
   $\delta_Z(B)\le .43035$ for $Z$ from [the bridge](../../bridge/saddle.txt).
   Indeed the two Gram centers $g(P),g(\tau P)$ are within .141738 of
   $g(Z)$ and their mean is within .006786. Averaging the squared distances
   to the two centers bounds their minimum by
   $\delta_Z^2+.141738^2+2(.006786)\delta_Z<.4595^2$.
3. **Another change of diagonals.** Let $T$ be [this table](second.txt).
   If $\delta_T(B)\le .3962$ or $d(T,B)\le .14999$, then
   $E(B)>E(P)+.00002$, without graph restrictions. In a numerical search
   $T$ arose by Newton iteration near record 9. The proof checks its
   energy and residual force directly and needs no exact saddle claim.
4. **Other records.** The 34 witnesses in [balls.xz](balls.xz) give
   $$
     E(B)+\sum_{i<j}\omega_{ij}(t_{ij}(B)-.44)>E(P)+m_0
     \quad\text{whenever}\quad \delta_X(B)\le b_0.
   $$
   Here $X$ is the normalized `shape` in the original graph order,
   $b_0=$ `rad` divided by $10^4$, $m_0=$ `margin` divided by $10^8$,
   and $\omega=$ `weights` divided by $10^9$ in lexicographic pair order.
   The radii are .3960 for record 13 and .5465 to .6905 for the other 33.
   On the stated graph, the sum is nonpositive. There are only zero to
   six nonzero coefficients. A changed graph is covered if the same
   signed comparisons hold, or even if the sum is at most $m_0$.

Indices are zero-based in [after.g6](../../hinges/after.g6).
[targets.py](targets.py) checks concrete permutations `p14` and `p9`.
Use $B_i=Y_{p[i]}$ when $Y$ is in record order. At record 14 this makes
the .44 threshold graph of $P$ exactly the given record. For record 9
this places all products of $T$ on the required side except the two
edges $(6,7),(11,17)$ near .43219, so the exclusion extends across both
of those thresholds. These identifications only guide the choice of
a comparison region.

## Replay

Run the [local theorem](../../local/check.py) for $X_*$ first. The additional
commands in this directory use Python 3.10+ and python-flint 0.8.0.

~~~sh
python3 -B check.py candidate
python3 -B check.py second
python3 -B checkballs.py
python3 -B targets.py
~~~

The first two separate comparisons took about 45–48 seconds each on
worldstream. For the 34 other comparisons an optional list of record
indices selects a subset. The [first](balls0.log), [second](balls1.log)
and [third](balls2.log) logs partition the 34 records by residue modulo
three and took under five minutes wall time running concurrently. The
[summary](targets.log) lists index, scaled radius, scaled margin and
number of priced pairs. Only interval and integer checks enter the
proof. The numerical proposals are optional.

## Shared polynomial inequality

We give details of the improvement over the earlier local theorem.
Use the alignment and stacked Cartesian notation there. For reference
$X$ align $B$ to minimize $S=\|d\|^2$ with $d=B-X$. Thus
$Wd=\sum x_i\times d_i=0$. Let $D_i(d)=|d_i|^2$,
$Ud=(x_i\cdot d_i)_i=-D(d)/2$, $J=I-U^TU$. To convert the input Gram
radius to $S<\eta R^2$ use $X^TX\succ\rho I$ and the two trace
inequalities $S\le 3\delta^2/\rho$, $S(\rho-S/2)\le\delta^2$ proved in
the local theorem. For `check.py` take $\eta=.9999999$ and
$R=.174,.15$ respectively, with room for a Gram center shift $10^{-40}$.
For `checkballs.py` take $\eta=.999999$ and $R=$ `r` divided by $10^4$.

Write $F=E+\sum\omega(t-.44)$, with $\omega=0$ for the candidate and
$T$. Suppress pair indices, and put $a=x_i\cdot x_j$, $b=(2-2a)^{-1/2}$,
$Ld=x_i\cdot d_j+x_j\cdot d_i$,
$Q(d)=d_i\cdot d_j-a(D_i+D_j)/2$, $\ell=b^2 LJ$, $q=b^2Q$.
Write $d^TAd=\sum(b^3+\omega)Q(d)$, $k=5.5$ for `check.py` and $5.8$
for `checkballs.py`. Put
$$
 A_f=JAJ+kU^TU,\quad B_f=kU-UAJ,\quad K=UAU^T+kI\succ0 .
$$
With $u=\ell d+q(d)$ and $t=\ell d+\alpha_2>-1$ the pair minorant is
$$
 (1-2u)^{-1/2}\ge1+u+\Phi(u,t),\qquad
 \Phi(u,t)=u(3t+3t^2+t^3)-1.5t^2-.5t^3.
$$
This follows by factoring $(w-1)^2(w+2)\ge0$ at $w=(1+t)\sqrt{1-2u}$.
As $d=Jd-U^TD(d)/2$, with arbitrary row vector of coefficients $r_2$,
$$
 F(B)-F(X)-\nabla_S F(X)\cdot d \ge
 d^TA_fd+D(d)^TB_fd+D(d)^TKD(d)/4
 -r_2^T(Ud+D(d)/2)+\sum b\,\Phi(u,t)=:\mathcal P(d).
$$
Collisions have infinite energy. Define
$H_0=A_f+1.5\sum b\,\ell^T\ell$ and
$C(d)=D(d)^TB_fd+\sum b(3\ell d\,q(d)+2.5(\ell d)^3)$.

## The joint matrix bound

Write $h=Zw=Mv$ here, where $Z=M\Lambda^{-1/2}$, $w$ is measured
in curvature coordinates, and $v=\Lambda^{-1/2}w$. In this section
$Z$ denotes a basis matrix. The checkers verify the spanning and norm
claims after projecting the input columns by
$J-W^T(WW^T)^{-1}W$ and appending the radial columns $U^T$.
Let $V=v\otimes w$ and form linear maps
$$
 Q_bV=(\sqrt b\,q(h))_{ij},\quad
 L_bV=(\sqrt b\,(\ell h)^2)_{ij},\quad D_bV=D(h).
$$
The maps use one copy of each of $M,Z$ in the quadratic forms.
To bound the cubic jointly with the quartic, represent $C(h)=2w^TC_w V$.
The free slots can be redistributed. If the proposed coefficients have a
residual cubic in $w$, fully symmetrize its tensor and multiply entry
$(i,j,k)$ by $\sqrt{\Lambda_i}/2$ before adding it in the slot
$v_i w_j w_k$. This repairs the diagonal polynomial exactly. In
`checkballs.py` the three cyclic placements instead receive weights
proportional to $1/\Lambda_i$, normalized by the sum of those three
weights. In either case substitution gives the exact cubic.

The matrix acting on $V$ is
$$
 B=\gamma I+L^T(W_0\otimes I_{210})L,\qquad
 L=\begin{bmatrix}Q_b\\ L_b\end{bmatrix}.
$$
For `check.py` the unshifted part is
$3Q_b^TL_b$ as a quadratic form plus $L_b^TL_b$.
It factors as $L'^T\operatorname{diag}(I,-I)L'$ using the two blocks
$L_b+1.5Q_b,1.5Q_b$. For `checkballs.py` the two-by-two matrix
$W_0$ is given below. In both cases its inertia is $(1,1)$.
Only products of the factors with their transposes are needed. For
$J_0=W_0\otimes I$ test that $\gamma J_0^{-1}+LL^T$ has exactly
210 positive and 210 negative eigenvalues, by a positive diagonal block
and a strictly negative Schur complement. This implies $B\succ0$ by
taking the two Schur complements of
$\left[\begin{smallmatrix}\gamma I&L^T\\L&-J_0^{-1}\end{smallmatrix}\right]$.
The remaining comparison uses
$$
 B^{-1}=(I-L^T(\gamma J_0^{-1}+LL^T)^{-1}L)/\gamma .
$$
All positive-definiteness checks use symmetric interval elimination.

## The 34 comparisons with linear prices

Here $h=d$ and $M$ spans $\ker W$ with $M^TM\succ\eta I$.
Set $\alpha_2=r_2=0$. Thus $|v|<R$ and $|\ell h|\le2R<1$.
For the saved shift $\lambda$ the checker tests
$$
 Z^T(H_0+\lambda I)Z\succ\eta I,\qquad
 F(X)-R\|\nabla_S F(X)\|-\lambda R^2>E(P)+m_0 .
$$
The fourth and fifth pair terms of $\mathcal P$ sum to
$\sum b[(\ell h)^4+(3+\ell h)q(h)(\ell h)^2]$.
Apply $2|uv|\le .74u^2+v^2/.74$ to the factor multiplied by $\ell h$.
A lower bound is the quadratic form on $(Q_b V,L_b V)$ with
$$
 W_0=\begin{bmatrix}-.74R&1.5\\1.5&1-R/.74\end{bmatrix}.
$$
Discard $D(h)^TKD(h)/4$. The final tested inequality
$C_w B^{-1} C_w^T\prec(\eta-\gamma R^2)I$ proves nonnegativity
of the remaining terms by completing the square in $V$, since
$|V|^2\le R^2|w|^2$. The positive margin follows. The checker reads the
graph6 bits in column order and verifies the price signs independently.

## The two soft comparisons

For the candidate choose the closer of $B,\tau B$ to $X=X_*$ before
alignment. For the other test use $X=T$ without changing labels.
Use $d=Yy+Mv_0$, where $Y$ contains the first three projected columns
and $M$ the other 36 plus the radial directions. Their combined squared
singular values lie between $\eta$ and $1.000001$. Thus
$r^2+|v_0|^2\le R^2$, $r=|y|$. For the candidate the reflected difference
of the local theorem has norm squared below .01146, first projection
below $-.1065$ and remaining projected norm below .0102. The closer
labelling therefore forces $y_0\ge-.072$.

Use exactly the quadratic correction in the local theorem. For $a_0=Yy$ set
$$
 \alpha_2=q(a_0)+1.5(\ell a_0)^2,\quad
 r_2=U\nabla C(a_0)-kD(a_0),\quad
 p=a_0-ZZ^T(\nabla C(a_0)-U^Tr_2)/2,\quad h=d-p .
$$
Then $h=Zw=Mv$ and
$c=|v|\le\sqrt{R^2-r^2}+s_0r^2$, with $s_0=1.38,1.88$ respectively.
For $T$ this uses the matrix norm of the quadratic correction in the
$M$ basis. For the candidate its squared norm has coefficients of the
pure fourth powers below $.84,.80,.80$ and of the three mixed even
powers below $.31,.46,5.91$. All other absolute coefficients are below
$10^{-10}$. Apply $y_1^2 y_2^2\le (y_1^2+y_2^2)^2/4$ to the excess
$5.91-1.6$ to obtain $s_0^2r^4$.

Write $P_0(y)=\mathcal P(p)$, $G(y)=\partial_w\mathcal P(p+Zw)|_{w=0}$.
For fixed $y$ expand the remaining terms by degree in $h$, using the
explicit formulas in [the local proof](../../local/PROOF.md#bounding-the-remaining-coefficients).
The degree-two part is $w^T Z^TH_0Zw+w^TA_2(y)w$ with
$Z^TH_0Z\succ\eta I$. Retain the square $D(p,h)^TKD(p,h)$ here.
The cubic part is $2w^TC_wV+w^TA_3(y)V$. Both polynomial matrices
have zero constant. In the program `A3` multiplies the stacked maps
$(Q_b,L_b,D_b)$ on the right, and `V0` is their joint Gram.
Use these parameters in order of the two comparisons.

| Bound | Candidate | Second |
|---|---|---|
| $\gamma$, cost $k_0$ | 11, .342 | 12, .290 |
| $\alpha$, reserved $\mu$ | .125, .0001 | .275, 0 |
| Norms of $A_2$ in degrees 3 through 6 | 4, 6.3, 1, 1 | 4.2, 7.5, 1.4, 1.6 |
| Norms of $A_3$ in degrees 2 through 4 | 13.6, 11, 10 | 17.7, 11, 14 |

Each degree bound uses stacked monomial coefficient matrices divided by
the square roots of multinomial coefficients. Frobenius bounds also
suffice for the last two cubic degrees. For the remaining terms test
the joint matrix on $(w,y\otimes w,V)$.
$$
 \begin{bmatrix}
 k_0 I&C_y&C_w\\
 C_y^T&\gamma I+A_{22}&A_{31}/2\\
 C_w^T&A_{31}^T/2&B
 \end{bmatrix}\succ0 .
$$
Here $A_{22}$ represents the degree-two part of $A_2$ on $y\otimes w$,
splitting mixed terms equally, and $A_{31}$ stacks the linear coefficients
of $A_3$. The blocks of $C_y$ have symmetric parts equal to half the
corresponding linear coefficients of $A_2$. The skew parts are free.
This single matrix thus pays for all the retained interactions with a
loss of at most $(k_0+\gamma(r^2+c^2))|w|^2$.

Let $m_t,m_x,m_q,m_2,m_g$ be bounds on $\max|\ell p+\alpha_2|$,
$\max|\ell h|$, $\|Q_bV\|/|w|$, $\|L_bV\|/|w|$ and
$\|2\sqrt b\,q(p,h)\|/|w|$. They are verified by the same coefficient
norm tests. Their respective forms are

| Candidate | Second |
|---|---|
| $.70r+.76r^2,\ 1.74c,\ 2.34c,\ 1.75c,\ 2.44r+3.85r^2$ | $.65r+.90r^2,\ 1.76c,\ 2.26c,\ 1.75c,\ 2.04r+4.06r^2$ |

In particular $m_t+m_x<1$. Discard the nonnegative pure row quartic.
Cauchy–Schwarz bounds the remaining fourth and fifth pair terms by a
loss $[(3m_t+m_x)m_qm_2+m_gm_xm_2]|w|^2$. The final scalar loop deducts
this, the joint loss, and the coefficient norms in the table multiplied
by $r^j$ for $A_2$ or $cr^j$ for $A_3$. At least $\alpha+7\mu$ remains
from $\eta$. It uses 5000 intervals of $r$ with upper endpoints for all
powers and lower endpoints in the square root bounding $c$.

Completing the square leaves
$$
 J_c=P_0-\|G\|^2/(4\alpha)
$$
plus $7\mu |w|^2$. For the candidate the test is
$J_c\ge .0002r^2$. Odd powers of $y_1$ or $y_2$ cost at most
$10^{-9}r^2$ by absolute coefficients. With $x=y_0$ use 1024 intervals
and the simplex $y_1^2+y_2^2\le R^2-x^2$. All Bernstein coefficients of
degree 8 of the difference are positive except that the pure $x$ term
is checked after factoring out $x^2$. Since $S\le1.15r^2+7|w|^2$ and
the reference is stationary, this proves the growth claim.

For $T$ the verified energy excess exceeds .00020946 and the gradient
norm is below $10^{-10}$. Retain parity classes even in all variables
or odd in both $y_0,y_2$ and even in $y_1$. All other terms and the
gradient cost less than .00000006. The retained part plus .0001894 is
$F(u)+y_0y_2 H(u)$ for $u_i=y_i^2$. The verifier proves $F>0$ and
$F^2-u_0u_2H^2>0$ by Bernstein coefficients of degrees 8 and 16 on
$\sum u_i\le R^2$. This gives the strict .00002 exclusion.
For either simplex, the coefficient at index $j$ contributed by $u^i$
on $\sum u_k\le b$ in degree $d$ is
$b^{|i|}\prod_k\binom{j_k}{i_k}/(\binom d{|i|}\binom{|i|}{i})$.


## Optional numerical search

For reproducibility, [search/generate.py](search/generate.py) proposes the
witnesses in a separate `proposed` directory. Run from this directory
with NumPy and SciPy, using a single BLAS thread for the saved platform.

~~~sh
export OPENBLAS_NUM_THREADS=1
python3 -B search/generate.py balls
python3 -B search/generate.py candidate
python3 -B search/generate.py second
~~~

For each regular graph proposal, take the three lowest nonconstant
eigenvectors of the graph Laplacian, normalize the rows and minimize
Coulomb energy with a quadratic penalty for product violations. The
boundary residuals suggest linear prices. For record 9, Newton iteration
on the tangent space orthogonal to rotations gives the second table.
The other two searches build the joint matrix after eliminating the
large block on the tensor product. They minimize its largest Schur
cost by a smoothed spectral gradient, projecting each step onto allowed
coefficient redistributions. The `second` proposal uses the saved
`second.txt`. Numerical regeneration may depend on the platform.
The checked witnesses above suffice independently of all searches.
