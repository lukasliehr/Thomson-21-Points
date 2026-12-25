# Part 5. The minimizer and nine balls

This part does not use the global reduction of Parts 1 to 4. It proves a local theorem about the trial configuration $P$, near which the minimizer $X_\ast$ lies. Then it treats all configurations near nine other explicit tables: a saddle point $Z$ between two copies of the minimizer, a table $T$, and seven tables $B1,\dots,B7$. The result is Theorem (I2) in Section 5, which Part 6 uses.

The programs and certificates are in [Certificates/part5_balls](../Certificates/part5_balls) and [Certificates/minimizer](../Certificates/minimizer).

| Step | Statement | Section |
|---|---|---|
| 5.1 | Local theorem: near $P$ the energy is at least $E(X_\ast)$, with quadratic growth | 3 |
| 5.2 | Existence, symmetry, coordinates and energy of $X_\ast$ | 3 |
| 5.3 | The ball about $Z$: $E\gt U$, or the configuration is near $P$ | 4 |
| 5.4 | The other eight balls: $E\gt U$, or the configuration is in the ball about $Z$ or $T$ | 4 |

**Notation.** A *table* is a file of integers with 21 rows. It stands for the matrix $X$ whose rows $X_i$ are the normalized rows of the file. A configuration $x$ has the unit vectors $x_i$ as rows. $U=167.6416224$ and $f(t)=(2-2t)^{-1/2}$. We use two distances,

```math
\Delta(x,X)=\min_{O\in O(3)}\Vert xO-X\Vert_F,\qquad\delta_X(x)=\Bigl(\sum_{i\lt j}(x_i\cdot x_j-X_i\cdot X_j)^2\Bigr)^{1/2},
```

the *aligned distance* and the *distance of the products*. For a permutation $p$ of the labels let $`(x\circ p)_i=x_{p(i)}`$. The energy does not change under orthogonal maps and relabellings. All decisions in the programs use integers or ball arithmetic (python-flint).

## 1. A polynomial lower bound for the energy

**Alignment.** Choose $O$ such that $X^T(xO)$ is symmetric and positive semidefinite (singular value decomposition). It attains the minimum in $\Delta(x,X)$. Let $d=xO-X$, a vector in $\mathbb R^{63}$ with the parts $d_i$, and $S=|d|^2=\Delta(x,X)^2$. Then $X^Td$ is symmetric, which means

```math
\mathsf Wd:=\sum_iX_i\times d_i=0 .
```

**Lemma 1.** If $X^TX\succ\varrho I$, then $S\le3\delta^2/\varrho$ and $S(\varrho-S/2)\le\delta^2$ for $\delta=\delta_X(x)$.

*Proof.* Put $M_0=d^Td$, $\Gamma=X^TX$ and $N=X^Td=N^T$. The matrix of all products changes by $Xd^T+dX^T+dd^T$, and its Frobenius norm is $`\sqrt2\,\delta`$. Expansion gives

```math
\delta^2=\mathrm{tr}(\Gamma M_0)+\Vert N+M_0\Vert^2-\tfrac12\Vert M_0\Vert^2=\tfrac12\Vert M_0+\sqrt2\,N\Vert^2+\mathrm{tr}\bigl(M_0(\Gamma+(2-\sqrt2)N)\bigr).
```

The first form and $\Vert M_0\Vert\le S$ give the second inequality. Since $\Gamma+N=X^T(xO)\succeq0$, one has $\Gamma+(2-\sqrt2)N\succeq(\sqrt2-1)\Gamma\succ\frac\varrho3I$, and the second form gives the first inequality. $\blacksquare$

The function $S(\varrho-S/2)$ is increasing for $S\lt\varrho$. So $3r^2\lt\varrho^2$ and $r^2\lt R_1^2(\varrho-R_1^2/2)$ show that $\delta_X(x)\le r$ implies $\Delta(x,X)\lt R_1$. In this way every statement about the aligned distance gives one about the products.

**The lower bound.** For a pair $ij$ put $a=X_i\cdot X_j$ and $b=f(a)$. (In this part $a$ and $b$ are not the constants of Parts 1 to 4.) Put

```math
(\mathsf Ud)_i=X_i\cdot d_i,\quad\mathsf J=I-\mathsf U^T\mathsf U,\quad D(d)=(|d_i|^2)_i,\quad(\mathsf Ld)_{ij}=X_i\cdot d_j+X_j\cdot d_i,
```

```math
l(d)=b^2\,\mathsf L\mathsf Jd,\qquad q(d)=b^2\bigl(d_i\cdot d_j-\tfrac a2(|d_i|^2+|d_j|^2)\bigr).
```

Since $X_i$ and $X_i+d_i$ are unit vectors, $\mathsf Ud=-\frac12D(d)$. So $d=\mathsf Jd-\frac12\mathsf U^TD(d)$, and the change of the product, multiplied by $b^2$, is

```math
u=b^2(x_i\cdot x_j-a)=l(d)+q(d).
```

The energy of the pair is $b(1-2u)^{-1/2}$. For every $s\gt-1$

```math
(1-2u)^{-1/2}\ \ge\ 1+u+\Phi(u,s),\qquad\Phi(u,s)=u(3s+3s^2+s^3)-\tfrac32s^2-\tfrac12s^3.\tag{1}
```

This follows from $(w-1)^2(w+2)\ge0$ for $w=(1+s)\sqrt{1-2u}$ after division by $2\sqrt{1-2u}$. Define a symmetric matrix $\mathsf S$ by $`d^T\mathsf Sd=\sum b\,q(d)`$, take $k=5.5$, and put

```math
\mathsf A=\mathsf J\mathsf S\mathsf J+k\mathsf U^T\mathsf U,\qquad\mathsf B=k\mathsf U-\mathsf U\mathsf S\mathsf J,\qquad\mathsf K=\mathsf U\mathsf S\mathsf U^T+kI .
```

Let $g$ be the gradient of $E$ at $X$ along the spheres, $`g\cdot d=\sum b\,l(d)`$.

**Lemma 2.** For all numbers $s_{ij}\gt-1$ and $\rho_i$

```math
E(x)-E(X)\ \ge\ g\cdot d+\mathcal P(d),
```

```math
\mathcal P(d)=d^T\mathsf Ad+D(d)^T\mathsf Bd+\tfrac14D(d)^T\mathsf KD(d)-\rho^T\bigl(\mathsf Ud+\tfrac12D(d)\bigr)+\sum_{i\lt j}b\,\Phi(u,s).
```

*Proof.* Sum (1) over the pairs with the factors $b$. The linear term is $`\sum b\,u=g\cdot d+d^T\mathsf Sd`$. Insert $d=\mathsf Jd-\frac12\mathsf U^TD(d)$ into $d^T\mathsf Sd$ and add $k|\mathsf Ud+\frac12D(d)|^2=0$ and $-\rho^T(\mathsf Ud+\frac12D(d))=0$. $\blacksquare$

$\mathcal P$ is a polynomial if $s$ and $\rho$ are chosen as polynomials. After the choice it may be expanded without using the constraint $\mathsf Ud=-\frac12D(d)$.

## 2. Soft and stiff coordinates

*Program: [expansion.py](../Certificates/part5_balls/expansion.py).*

**Coordinates.** A stored basis gives three *soft* directions, the columns of a $63\times3$ matrix $\mathsf Y$, and 36 further tangential directions. Together with the 21 radial directions, the columns of $\mathsf U^T$, the latter form the $63\times57$ matrix $\mathsf M$ of the *stiff* directions. The program projects the stored columns to the kernel of $\mathsf W$ and checks

```math
.9999999\,I\prec[\mathsf Y,\mathsf M]^T[\mathsf Y,\mathsf M]\prec1.000001\,I .
```

So the columns form a basis of the kernel of $\mathsf W$, which has the dimension 60. If $|d|^2\lt.9999999R^2$, then $d=\mathsf Yy+\mathsf Mv_0$ with $|y|^2+|v_0|^2\le R^2$. Let $\Lambda$ be the diagonal matrix of order 57 with 36 stored positive weights for the tangential directions and the weight $k$ for the 21 radial ones, and $\mathsf Z=\mathsf M\Lambda^{-1/2}$. For a polynomial map $\sigma$ without terms of degree 0 and 1 write

```math
d=p(y)+h,\qquad p(y)=\mathsf Yy+\mathsf M\sigma(y),\qquad h=\mathsf Mv=\mathsf Zz,\qquad v=v_0-\sigma(y),\quad z=\Lambda^{1/2}v .
```

The map $p$ describes a *soft surface*, on which the energy is small in the stiff directions.

**Expansion.** Choose polynomials $\alpha(y)$ for the pairs and $\rho(y)$ for the points, and take $s=l(d)+\alpha(y)$ in (1). For a pair put

```math
s_0=l(p)+\alpha,\quad u_0=l(p)+q(p),\quad\chi=l(h),\quad g_1=2q(p,h),\quad Q=q(h),\qquad F(s)=3s+3s^2+s^3,
```

where a quadratic form with two arguments means the symmetric bilinear form. The terms of $\Phi(u_0+\chi+g_1+Q,\ s_0+\chi)$ of degree 2 to 5 in $h$ are

```math
\begin{aligned}
&F(s_0)Q+F'(s_0)g_1\chi+\bigl(\tfrac32+\tfrac92s_0+3s_0^2+3u_0+3u_0s_0\bigr)\chi^2,\\
&F'(s_0)Q\chi+\bigl(\tfrac52+3s_0+u_0\bigr)\chi^3+3(1+s_0)g_1\chi^2,\\
&3(1+s_0)Q\chi^2+\chi^4+g_1\chi^3,\qquad Q\chi^3 .
\end{aligned}
```

With $D(p+h)=D(p)+2D(p,h)+D(h)$ the other terms are expanded in the same way. Put $V=v\otimes z$ and let $\mathcal L$ be the linear map with

```math
\mathcal LV=\bigl(\sqrt b\,Q,\ \sqrt b\,\chi^2,\ D(h)\bigr)\in\mathbb R^{210+210+21},
```

where each quadratic form takes one argument $\mathsf Mv$ and one argument $\mathsf Zz$. Then

```math
\mathcal P(p(y)+h)=P_0(y)+G(y)\cdot z+z^T\bigl(\mathsf Z^T\mathsf H_0\mathsf Z+A_2(y)\bigr)z+2z^TC_wV+z^TA_3(y)\mathcal LV+\text{terms of degree 4 and 5 in }h,\tag{2}
```

with $`\mathsf H_0=\mathsf A+\frac32\sum b\,l^Tl`$, polynomials $A_2$ and $A_3$ without constant terms, and the *pure cubic*

```math
2z^TC_wV=D(h)^T\mathsf Bh+\sum b\bigl(3Q\chi+\tfrac52\chi^3\bigr).
```

The matrix $C_w$ is not unique, because $V=v\otimes z$ depends on $z$. The certificates propose a matrix, and the program adds the symmetrized difference to the exact cubic form. So the identity holds exactly. The program checks $`\mathsf Z^T\mathsf H_0\mathsf Z\succ.9999999\,I`$.

**Norms.** If the coefficients $c_\beta$ of a homogeneous polynomial of degree $m$ in $y$ are divided by the square roots of the multinomial coefficients, the norm of the resulting matrix times $|y|^m$ bounds the value, because $\sum_\beta\binom m\beta y^{2\beta}=|y|^{2m}$. All norms that the programs use are verified as inequalities $AA^T\prec t^2I$ with interval elimination.

**Names in the programs.** $\mathsf A,\mathsf B,\mathsf K$ are `Af`, `Bf`, `Kr`. $s_0,u_0,P_0,G,A_2,A_3$ are the attributes `t`, `u`, `P0`, `G`, `A2`, `A3` of the class `Expansion`. $\mathsf Z^T\mathsf H_0\mathsf Z$ is computed from `metric`, $C_w$ by `cubic`, and $\mathcal L$ by `lift`.

## 3. The local theorem (steps 5.1 and 5.2)

*Programs: [local.py](../Certificates/part5_balls/local.py), [check.py](../Certificates/minimizer/check.py).*

Let $P$ be the table [reference.txt](../Certificates/minimizer/reference.txt), and let $\tau$ be the relabelling `TAU` in expansion.py, an involution. The configuration $P\circ\tau$ is close to $P$ but not a rotated copy: near $Z$ there are two copies of the minimizer whose labels differ by $\tau$.

**Theorem (local theorem).** There is a configuration $X_\ast$ with gradient zero and $\Delta(X_\ast,P)\lt10^{-99}$ such that

```math
E(x)-E(X_\ast)\ \ge\ .0001\,\min\bigl\lbrace\Delta(x,X_\ast)^2,\Delta(x\circ\tau,X_\ast)^2\bigr\rbrace
```

for every configuration $x$ with $\Delta(x,P)\le.17399$ or $\delta_P(x)\le.4595$. Moreover $E(P)-10^{-200}\le E(X_\ast)\le E(P)$.

### 3.1 The comparison

Put $R=.174$.

**Proposition.** Let $X$ be a table with unit rows whose entries differ from those of $P$ by at most $10^{-43}$. Let $\Delta(x,X)^2\lt.9999999R^2$ and $\Delta(x,X)\le\Delta(x\circ\tau,X)$. Then $E(x)-E(X)\ge g\cdot d+.0001|d|^2$ for the aligned displacement $d$.

The first assumption holds if $\Delta(x,P)\le.17399$ or $\delta_P(x)\le.4595$. The program checks this with Lemma 1 and with a reserve of $10^{-40}$ for the change of the center. If $x$ satisfies the first assumption, then $x$ or $x\circ\tau$ satisfies both: the closer one of the two has the smaller distance.

*Proof.* The program carries out the following calculation with the entries of $X$ as balls of radius $10^{-43}$. It checks $`6.99\,I\prec X^TX\prec7.01\,I`$. Write $r=|y|$ and $c=|v|$. All weights are above $.55^2$.

1. *The soft surface.* Here $\sigma$ is quadratic, $\alpha=q(\mathsf Yy)+\frac32l(\mathsf Yy)^2$, and $\rho$ and $\sigma$ are chosen such that the gradient $G$ vanishes to second order. The coefficients of $|\sigma|^2$ show $|\sigma(y)|\le1.38r^2$. For the term with $y_1^2y_2^2$ one uses $y_1^2y_2^2\le\frac14(y_1^2+y_2^2)^2$. So $c\le\sqrt{R^2-r^2}+1.38r^2$.

2. *The closer copy.* Let $D_0$ be the difference of a rotated copy of $X\circ\tau$ and $X$, for an explicit reflection. The program checks $.01144\lt|D_0|^2\lt.01146$, $D_0\cdot\mathsf Y_0\lt-.1065$ for the first soft direction, and that the projections to all other basis vectors have a norm below $.0102$. By assumption $|d|\le|d-D_0|$, so $d\cdot D_0\le.00573$. This implies $y_0\ge-.072$. The program also shows that $\Delta(X\circ\tau,X)\gt.106$: the symmetric part of $X^T(X+D_0)$ is positive definite and the skew part is below $10^{-5}$, so no other orthogonal map reduces $|D_0|^2$ by more than $4\cdot10^{-5}$.

3. *Bounds for the maps.* The program verifies

   ```math
   |s_0|\le.70r+.76r^2,\quad|\chi|\le1.74c,\quad\Vert\sqrt b\,Q\Vert\le2.34c|z|,\quad\Vert\sqrt b\,\chi^2\Vert\le1.75c|z|,\quad\Vert\sqrt b\,g_1\Vert\le(2.44r+3.85r^2)|z| .
   ```

   In particular $|s_0|+|\chi|\lt1$, so $s\gt-1$ in (1).

4. *A joint matrix inequality.* Consider the terms of degree 1 and 2 in $y$ of $A_2$, the pure cubic, the terms of degree 1 of $A_3$ and the terms $3Q\chi^2+\chi^4$. With $\gamma=11$ and $k_0=.342$ the program proves that

   ```math
   \begin{pmatrix}k_0I&C_y&C_w\\C_y^T&\gamma I+A_{22}&\frac12A_{31}\\C_w^T&\frac12A_{31}^T&\gamma I+\mathcal L^TJ_1\mathcal L\end{pmatrix}\succ0
   ```

   on the vectors $(z,\ y\otimes z,\ V)$. Here $2z^TC_y(y\otimes z)$ is the part of $A_2$ of degree 1, $A_{22}$ represents the part of degree 2, $A_{31}$ the part of $A_3$ of degree 1, and $J_1$ the form $3Q\chi^2+\chi^4$, which is $(\chi^2+\frac32Q)^2-(\frac32Q)^2$. The large block is eliminated with a system of order 420. So the sum of these terms is at least $-(k_0+\gamma(r^2+c^2))|z|^2$.

5. *The other terms.* The parts of $A_2$ of degree 3 to 6 have norms below $4,6.3,1,1$, those of $A_3\mathcal L$ of degree 2 to 4 below $13.6,11,10$. By Cauchy–Schwarz the remaining pair terms $(3s_0+\chi)Q\chi^2+g_1\chi^3$ are at least

   ```math
   -\bigl[(3m_s+m_\chi)(2.34)(1.75)c^2+(2.44r+3.85r^2)m_\chi(1.75)c\bigr]|z|^2,\qquad m_s=.70r+.76r^2,\ m_\chi=1.74c .
   ```

   The term $\frac14D(h)^T\mathsf KD(h)$ is nonnegative. The program checks on 5000 intervals of $r$ that $.9999999-k_0-\gamma(r^2+c^2)$ minus all these losses is above $.125+.0007$.

6. *The soft polynomial.* So $\mathcal P(d)\ge P_0(y)+G(y)\cdot z+(.125+.0007)|z|^2\ge P_0(y)-|G(y)|^2/.5+.0007|z|^2$. The program proves $P_0(y)-|G(y)|^2/.5\ge.0002r^2$ for $r\le R$ and $y_0\ge-.072$. The terms with odd powers of $y_1$ or $y_2$ are below $10^{-9}r^2$. The others form a polynomial in $y_0$, $y_1^2$ and $y_2^2$. On each of 1024 intervals of $y_0$ its Bernstein coefficients of degree 8 on the triangle $y_1^2+y_2^2\le R^2-y_0^2$ are positive.

Finally $|d|^2\le1.000001(r^2+|v_0|^2)$ and $|v_0|^2\le2c^2+2(1.38)^2r^4$ give $|d|^2\le1.15r^2+7|z|^2$, and $.0002r^2+.0007|z|^2\ge.0001(1.15r^2+7|z|^2)$. $\blacksquare$

### 3.2 The minimizer

*Proof of the local theorem.* The program shows $|g|\lt10^{-105}$ for the gradient at $P$. Let $x$ be a point where $E$ is minimal on the compact set $\Delta(x,P)\le.17399$. Then $E(x)\le E(P)$. If $x\circ\tau$ is closer to $P$ than $x$, replace $x$ by $x\circ\tau$. It lies in the same set and has the same energy. The proposition with $X=P$ gives

```math
.0001|d|^2\le E(x)-E(P)+10^{-105}|d|\le10^{-105}|d| .
```

So $|d|\le10^{-101}$ and $E(x)\ge E(P)-10^{-206}$. In particular $x$ is in the interior of the set, and its gradient is zero. Let $X_\ast=P+d$ be this configuration after the alignment. The proposition with $X=X_\ast$, applied to the closer one of $x$ and $x\circ\tau$, gives the theorem. $\blacksquare$

**Corollary.** If $p$ is a relabelling such that all products of $P\circ p$ agree with those of $P$ up to $10^{-97}$, then the products of $X_\ast\circ p$ and $X_\ast$ are equal.

*Proof.* $X_\ast\circ p$ satisfies the assumptions of the theorem and has the same energy as $X_\ast$. So $X_\ast\circ p$ or $X_\ast\circ p\circ\tau$ is an orthogonal copy of $X_\ast$. In the second case $X_\ast\circ\tau$ would be an orthogonal copy of $X_\ast\circ p$, which is near $X_\ast$. This contradicts $\Delta(X_\ast\circ\tau,X_\ast)\gt.106$. $\blacksquare$

**Description of $X_\ast$ (step 5.2).** [check.py](../Certificates/minimizer/check.py) uses the bounds of the theorem and the corollary. It proves the statements in [minimizer.json](../Certificates/minimizer/minimizer.json) for every configuration within $10^{-99}$ of $P$.

* The 57 pairs with products above $.44$ and the 38 triangles between them are the edges and faces of the convex hull. The smallest of these products is above $.44$ and the largest other product is below it.
* The graph has four automorphisms. All of them preserve the products of $X_\ast$. They are realized by the identity, two reflections and one rotation by $\pi$, a group of order 4 ($C_{2v}$). In coordinates where the axis is the third one and the mirrors are coordinate planes the file contains the 21 points with 95 decimals.
* $167.6416223992704\ldots\lt E(X_\ast)$ with 100 decimals, and $E(X_\ast)$ is less than one unit of the last decimal above this number.

## 4. The balls (steps 5.3 and 5.4)

*Program: [ball.py](../Certificates/part5_balls/ball.py).* For each table $C$ there are four files: `C.txt`, the coefficients `C_soft.xz` of the basis and of the soft surface, `C_stiff.xz` with the proposed matrix $C_w$, and `C_base.xz` with the soft polynomial in integers and a subdivision.

**Theorem (balls).** Let $R_C$ and $r_C$ be the numbers of the table, and let $\Delta(x,C)\le R_C-10^{-5}$ or $\delta_C(x)\le r_C$. Then $E(x)\gt U$, or a relabelling of $x$ is covered by another statement:

* for $C=Z$: $\Delta(x,P)\le.17399$ or $\Delta(x\circ\tau,P)\le.17399$,
* for $C=T$: $\Delta(x\circ p,Z)\le R_Z-10^{-5}$ for a relabelling $p$,
* for the other tables: $\Delta(x\circ p,Z)\le R_Z-10^{-5}$ or $\Delta(x\circ p,T)\le R_T-10^{-5}$ for a relabelling $p$.

| | Z | T | B1 | B2 | B3 | B4 | B5 | B6 | B7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $R_C$ | .245 | .235 | .225 | .215 | .212 | .225 | .22 | .22 | .225 |
| $r_C$ | .6462 | .6195 | .5931 | .5674 | .5594 | .5936 | .5804 | .5802 | .5937 |
| matrices of order 57 | 7,443 | 8,217 | 6,756 | 5,586 | 3,945 | 4,117 | 4,933 | 5,476 | 3,689 |
| boxes in item 5 | 5,144 | 1,520 | 612 | 388 | 557 | 644 | 519 | 663 | 562 |

*Proof.* Let $X$ be the normalized table and $R=R_C$. Lemma 1 reduces the second assumption to the first one. So $|d|^2\lt.9999999R^2$ and $|y|^2+|v_0|^2\le R^2$. The tables are not stationary, so the gradient $g$ is kept. The polynomials $\alpha$ and $\rho$ with terms of degree 2 to 4 are stored, and $\sigma$ is $\mathsf M^T$ times a stored polynomial with values in $\mathbb R^{63}$. Put $r=|y|$.

1. *Known balls.* Let $C'$ be a relabelled and rotated copy of the table of a ball that is treated before, with radius $R'$, and $w=C'-X$. For $d=\mathsf Yy+\mathsf Mv_0$

   ```math
   \Delta(x,C')^2\le|d-w|^2\le1.000001R^2-2y\cdot\mathsf Y^Tw+2\sqrt{R^2-r^2}\,|\mathsf M^Tw|+|w|^2 .
   ```

   If the right side is below $R'^2$ for all $y$ in a box, every configuration with soft coordinates in this box is in a known ball. The relabellings that are tried are listed in `relabellings.json`. They need no property. The rotation is proposed in double precision and improved by one Newton step, its defect is below $10^{-25}$, and $10^{-12}$ is added on the right side.

2. *Pair terms of degree 4 and 5.* Let $a_0=.22$, $b_0=.45$. For every pair let $X_1$ and $T_1$ be upper bounds for $|\chi|$ and $|3s_0+\chi|$, from $\chi=l(\mathsf Mv_0)-l(\mathsf M\sigma)$ and $|v_0|\le\sqrt{R^2-r^2}$. The program checks $|s_0|+|\chi|\lt1$ and $m:=1-b_0-T_1^2/(4a_0)\gt0$. Then

   ```math
   (3s_0+\chi)Q\chi^2+g_1\chi^3\ \ge\ -a_0Q^2-(1-b_0)\chi^4-\frac{X_1^2}{4m}g_1^2 .
   ```

   So the terms of degree 4 and 5 are at least $V^T\mathcal L^TJ_0\mathcal LV-\sum b\frac{X_1^2}{4m}g_1^2$, where $J_0$ has the pair blocks $`\begin{pmatrix}-a_0&\frac32\\\frac32&b_0\end{pmatrix}`$ and the block $\frac14\mathsf K$ for $D(h)$. The program bounds the last sum, the parts of $A_2$ of degree 7 to 12 and the parts of $A_3\mathcal L$ of degree 5 to 8 by a number $\ell$ times $|z|^2$, on 500 intervals of $r$.

3. *Elimination.* Add $\gamma(|v_0|^2+r^2-R^2)|z|^2\le0$. Since $v_0=v+\sigma$, one has $|v_0|^2|z|^2=|V+\sigma\otimes z|^2$. Now the block of $V$ is $B_4=\gamma I+\mathcal L^TJ_0\mathcal L$. It is positive definite: $J_0$ has 210 negative and 231 positive eigenvalues, and the program shows the same for $\mathsf H=\gamma J_0^{-1}+\mathcal L\mathcal L^T$. The inertia of the matrix $`\begin{pmatrix}\gamma I&\mathcal L^T\\\mathcal L&-J_0^{-1}\end{pmatrix}`$, computed with each of the two diagonal blocks, then gives $B_4\succ0$. Moreover $B_4^{-1}=(I-\mathcal L^T\mathsf H^{-1}\mathcal L)/\gamma$. Let $\Sigma=\sigma(y)\otimes I$, $W_0=C_w+\gamma\Sigma^T$ and $D_1=\frac12A_3$ with the terms up to degree 4. Completing the square in $V$ gives

   ```math
   E(x)-U\ \ge\ E(X)-U+g\cdot p(y)+P_0(y)+\bigl(G(y)+\mathsf Z^Tg\bigr)\cdot z+z^T\bigl(\mathcal Q(y)-\gamma R^2-\ell\bigr)z,\tag{3}
   ```

   ```math
   \mathcal Q=\mathsf Z^T\mathsf H_0\mathsf Z+A_2^{\le6}+\gamma(r^2+|\sigma|^2)-\tfrac1\gamma\bigl(W_0W_0^T+D_1F_1^T+T_0D_1^T-T_0\mathsf H^{-1}T_0^T\bigr),
   ```

   with $F_1=W_0\mathcal L^T$ and $T_0=F_1+D_1\mathcal L\mathcal L^T$. This is a symmetric matrix of order 57 whose entries are polynomials in $y$ of degree at most 8, with 165 coefficients. The terms $\gamma|\sigma|^2$ cancel.

4. *A grid.* Let $\alpha_0$ and $\beta_0$ be the numbers `alpha` and `reserve` of centers.json, and let $h_0$ be the step of a cubic grid. The program bounds the pure second derivatives of $\mathcal Q$ on all cells that meet the ball $r\le R$ by a number $K$. Interpolation in the three variables loses at most $\epsilon=\frac38h_0^2K$. At every node of these cells it proves

   ```math
   \mathcal Q(y)\succ\gamma R^2+\ell+\alpha_0+\beta_0+\epsilon,
   ```

   except for nodes for which the box of all adjacent cells lies in a known ball. So for all other $y$ the last term in (3) is at least $(\alpha_0+\beta_0)|z|^2$.

5. *The soft polynomial.* It remains to show that

   ```math
   J(y)=E(X)-U+g\cdot p(y)+P_0(y)-\frac{|G(y)+\mathsf Z^Tg|^2}{4\alpha_0}\gt0
   ```

   for $r\le R$ outside the known balls. This is a polynomial of degree 32 in three variables. The file `C_base.xz` contains its coefficients in the variables $y/R$ as integers in units of $2^{-80}$, and a tree that divides the cube. The program compares the coefficients with the ball arithmetic and adds the differences to the error. Every box of the tree is outside the ball $r\le R$, in a known ball, or the polynomial is positive on it: after the substitution of the center, the constant coefficient is larger than the sum of the absolute values of all others plus the error. This test uses integers only.

This proves $E(x)-U\ge J(y)+\beta_0|z|^2\gt0$ outside the known balls, for all tables except $Z$.

6. *The table for the saddle point.* For $C=Z$ the polynomial $J$ is not positive near $y=0$, because two copies of $X_\ast$ with $E(X_\ast)\lt U$ are nearby. Let $w_1,w_2$ be the displacements of the rotated tables $P$ and $P\circ\tau$ from $X$. The program checks $|w_i|\lt.05357$ and $|\frac12(w_1+w_2)|\lt.00251$. If $|d|\le.162$, the mean of $|d-w_1|^2$ and $|d-w_2|^2$ is at most $.162^2+.05357^2+2(.162)(.00251)\lt.17399^2$. So $\Delta(x,P)$ or $\Delta(x,P\circ\tau)=\Delta(x\circ\tau,P)$ is below $.17399$. If $|d|\gt.162$, the program uses $J(y)\gt.0005r^2-.000005$, which it proves as in item 5. For $r\ge.1$ this is enough. For $r\lt.1$ the stiff coordinates are not small,

   ```math
   |z|^2\ge.3025\Bigl(\sqrt{.162^2/1.000001-.01}-|\sigma|\Bigr)^2,
   ```

   and $\beta_0|z|^2\gt.000005$. $\blacksquare$

## 5. Result

**Theorem (I2).** Let $E(x)\le U$, and let $\delta_{C\circ q}(x)\le r_C$ for one of the nine tables $C$ of Section 4 and a relabelling $q$. Then $E(x)\ge E(X_\ast)$, with equality only if $x$ is a copy of $X_\ast$, up to an orthogonal map and a relabelling.

*Proof.* $\delta_{C\circ q}(x)=\delta_C(x\circ q^{-1})$. By the theorem of Section 4 some relabelling of $x$ is in the ball about $Z$ or $T$, or has $E\gt U$. The latter is excluded. The ball about $T$ leads to the ball about $Z$, and this one to $\Delta\le.17399$ from $P$. Then the local theorem applies. $\blacksquare$

This theorem holds for all configurations, not only for minimizers.
