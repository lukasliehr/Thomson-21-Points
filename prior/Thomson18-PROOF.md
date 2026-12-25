# The Thomson problem for eighteen points

**A computer-assisted proof of global optimality and uniqueness**

For distinct unit vectors $`x_i`$ in three dimensions put

```math
 E(X)=\sum_{i<j} f(t_{ij}),\qquad t_{ij}=x_i\cdot x_j,\qquad
 f(t)=(2-2t)^{-1/2}.
```

Each unordered pair contributes once. Let $`R(h,\phi)`$ be the vertices of a square on the latitude of height $`h`$. Its four longitudes are $`\phi+j\pi/2`$ for $`0\le j\lt 4`$.

**Theorem.** Up to orthogonal transformations and relabelling there is exactly one minimizer of $`E`$ for $`18`$ points. It consists of the two poles and

```math
 R(A,0),\quad R(B,\pi/4),\quad R(-B,0),\quad R(-A,\pi/4).
```

Its full symmetry group is $`D_{4d}`$ of order 16. Its convex hull has 48 edges and 32 triangular faces. The following lower endpoints all have error strictly between zero and one unit in the last displayed place.

```math
\begin{aligned}
 A &> 0.675147168450299624849663852419,\\[2pt]
 B &> 0.203410424343164995954981158919,\\[2pt]
 E_{\min} &> 120.084467447492318643087986380226.
\end{aligned}
```

Section 18 specifies the heights as the unique root of two equations in an explicit rectangle. The computation encloses the heights to 90 decimal places and the energy to 100.

## How the proof works

A minimizer exists by compactness, assigning infinite energy to collisions. The integer rows in `separation/p18.json`, normalized separately, give $`E\lt 120.0844674474923261`$ by integer square roots. Fix an arbitrary minimizer throughout the global reduction. Thus

```math
 E\le U=120.084467448,\qquad
 G_i=\sum_{j\ne i} f'(t_{ij})(x_j-t_{ij}x_i)=0,\qquad f'=f^3.
```

The force identity follows by differentiation along the sphere. The proof does not prescribe a pole, a symmetry or a graph for this minimizer.

Join pairs with product at least $`a=0.37`$. Force identities and positive kernels force a sphere map with at most five quadrilateral faces. An enumeration from the octahedron and nine inequalities on pair counts reduce the search to 2,612,771 graph records. A spectral bound uses the rank of the Gram matrix to eliminate 2,476,135 of these in one test each. Labelled comparisons reduce the rest to a single small Gram ball. A local comparison there proves uniqueness and then gives the symmetry.

The accompanying package contains the finite inequalities, the programs to check them and replay logs. All terminating decimals used as bounds denote rationals. The numerical construction of certificates has no role in the implications of the inequalities.

<!-- NEW_PAGE -->

# 1. Positive kernels and exact inequalities

Use Legendre polynomials $`P_\ell`$ normalized by $`P_\ell(1)=1`$. By the spherical harmonic addition formula $`[P_\ell(t_{ij})]`$ is positive semidefinite. In particular for any real symmetric positive semidefinite matrix $`Z`$,

```math
 0\le\sum_{i,j} Z_{ij}P_\ell(t_{ij})
 =\operatorname{tr}Z+2\sum_{i<j} Z_{ij}P_\ell(t_{ij}).
```

Class weights are allowed by pulling the matrix back along a map from labels to classes.

At each root $`i`$ identify its tangent plane with $`\mathbb C`$ in any orthonormal frame. Let $`\zeta_i(j)`$ be the coordinate of the projection of $`x_j`$. Use real column features $`\phi_{ik}(j,t)`$ which can depend on the directed pair and on a prescribed product interval. For $`k\ge0`$ put

```math
 S_{ik}=\sum_{j\ne i}\zeta_i(j)^k\phi_{ik}(j,t_{ij}).
```

An exponent zero gives one. For a real matrix $`F_{ik}\succeq0`$, $`S_{ik}^*F_{ik}S_{ik}\ge0`$. At one root and two other labels $`j,h`$ write $`u=t_{ij}, v=t_{ih}, w=t_{jh}`$. The factor multiplying the cross term is twice the real part $`Q_k`$ of $`(\overline{\zeta_i(j)}\zeta_i(h))^k`$. Hence

```math
 Q_0=1,\quad Q_1=w-uv,\quad
 Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
```

The diagonal factor is $`(1-u^2)^k`$. All expressions are polynomial in products if the features are polynomial. The feasible domain satisfies

```math
 \Delta(u,v,w)=1+2uvw-u^2-v^2-w^2\ge0
```

by the Gram determinant. Coplanar triples are included.

We also use $`G_i\cdot\sum_{j\ne i}F_{ij}(t_{ij})x_j=0`$ for arbitrary scalar multipliers. Each diagonal summand is $`F_{ij}(u)(1+u)f(u)/2`$. The two terms with distinct endpoints give

```math
 (w-uv)\big(f'(u)F_{ih}(v)+f'(v)F_{ij}(u)\big).
```

This explains how stationarity can strengthen a three-point bound without estimating forces numerically.

## Reading the polynomial checks

In each interval, Bernstein polynomials are nonnegative and sum to one. The least tensor Bernstein coefficient bounds a polynomial below. Midpoint subdivision preserves coverage. A box can be discarded if an upper bound on $`\Delta`$ is negative. Alternatively in normalized box coordinates the constant Chebyshev coefficient minus the absolute sum of the others is a lower bound. Radial comparisons use $`r=\sqrt{2-2t}`$ and clear positive powers of $`r`$. The code forms rational coefficients or uses integer enclosures with the losses deducted. A depth limit never licenses an uncharged error. Positive matrices are verified by elimination or specified as products of rational factors with their transposes.

<!-- NEW_PAGE -->

# 2. A marked pair and the separation bound

Put $`U_0=120.08446745\gt U`$. In `separation/check.py` a polynomial $`h=\sum h_\ell P_\ell`$ satisfies $`h\le f`$ everywhere, $`h_\ell\ge0`$ for $`\ell\gt 0`$, and $`h+g\le f`$ on $`[0.824,1)`$ for a positive gain $`g`$. If any pair has product at least $`0.824`$, §1 gives

```math
 E\ge 153h_0-9\sum_{\ell>0}h_\ell+g>U_0.
```

Each comparison is a univariate polynomial test after multiplication by the chord. To improve the bound, mark two endpoints $`X,Y`$ of product $`t`$. Write $`M=16`$, $`u=X\cdot z`$, $`v=Y\cdot z`$ for any other point. The two opening forces give

```math
 (1+t)f(t)+\sum_z R_z=0,\qquad
 R_z=(v-tu)f'(u)+(u-tv)f'(v).
```

Indeed, project the force at $`X`$ on $`Y`$ and conversely and add.

Use a minorant $`h`$ for interactions of the $`M`$ other points. Set $`p=(1+t)/2`$, $`q=(1-t)/2`$. In the frame along $`X+Y,X-Y`$ and their normal, write the coordinates of $`z`$ as $`\alpha=(u+v)/(2\sqrt p)`$, $`\beta=(u-v)/(2\sqrt q)`$ and $`\gamma`$. The real modes

```math
 \psi_{\ell k}=P_\ell^{(k)}(\alpha)\operatorname{Re}[(\beta+i\gamma)^k],
 \qquad n_{\ell k}=\frac{(\ell+k)!}{(1+\mathbf1_{k>0})(\ell-k)!}
```

occur in the addition formula with weights $`1/n_{\ell k}`$, where the superscript denotes differentiation. Use even $`k`$ and $`h_\ell\gt 0`$. Completing each square $`h_\ell(\sum_z\psi_{\ell k})^2/(2n_{\ell k})`$ supplies $`\sum_z L_z-C`$ in total, where

```math
 L_z=\sum_{\ell,k}w_{\ell k}p^{\ell/2}q^{k/2}\psi_{\ell k},\qquad
 C=\sum_{\ell,k}\frac{w_{\ell k}^2 p^\ell q^k n_{\ell k}}{2h_\ell}.
```

Thus the average over the $`M`$ points of the following expression is at most $`E-U_0`$.

```math
\begin{aligned}
 &(1+c(1+t)) f(t)+\binom M2 h_0-\tfrac M2\sum_{\ell>0}h_\ell-C-U_0\\[2pt]
 &\qquad +M\big(f(u)+f(v)+L_z+cR_z\big).
\end{aligned}
```

The factor on $`f(t)`$ is nonnegative since $`c\ge-1/2`$. Substitute its cubic Taylor lower bound at the left endpoint of each band, with the positive leading scale rounded down. Clear the cubed chords of $`u,v`$. For two witnesses take the linear interpolant of the entire inequalities in $`t`$. Bernstein subdivision proves strict positivity, discarding impossible boxes by $`(u\pm v)^2\le2\pm2t`$.

The four successive upper bounds are $`0.805,0.78,0.76,0.744`$. Each step uses the preceding bound for all third points. For a pair without a common contact, symmetry lets us take $`u\le a`$ separately for each $`z`$. The same test excludes $`[-0.08,0.56]`$ for $`t`$. Henceforth $`b=0.744`$ bounds every distinct product.

<!-- NEW_PAGE -->

# 3. Counting common contacts

Here we exclude $`[-0.18,-0.08]`$ and $`[0.56,0.60]`$ for a pair with zero common neighbors, and $`[0.25,0.45]`$ for a pair with exactly one. This step uses both tangent coordinates at the marked roots. It provides stronger pair intervals for every graph in the later proof.

## A three-point identity

Set $`N=18`$, $`M=N-2`$, $`C=\binom N3=816`$, $`K=12`$,
$`f(u)=(2-2u)^{-1/2}`$, so $`f'=f^3`$. For the JSON fields
`bound`, `tau`, `leg`, `force`, `opening`, `normal`, `charge` and
`blocks`, divide all integers by $`2^{52}`$. Write $`b_0,\tau`$ for the
first two. The checker verifies $`Cb_0\gt 120.08446745`$,
nonnegative Legendre multipliers $`\ell_j`$ and positive definite blocks by
rational elimination.

At each root $`x`$, take an orthonormal tangent frame and let $`\zeta_x(y)`$ be
the complex coordinate of the projection of $`y`$ in this frame. For $`u=x\cdot y`$
let $`B_k(u)`$ be the column of Chebyshev polynomials $`T_0,\dots,T_{K-k}`$ at
$`(250u+32)/218`$. Define

```math
p_{xk}(y)=B_k(u)\zeta_x(y)^k,\qquad S_{xk}=\sum_{y\ne x}p_{xk}(y).
```

Power zero is one. Let $`G_k`$ be the leading block of size $`K+1-k`$ in
witness block $`k`$. The rooted quantity
$`R_{xk}=S_{xk}^*G_k S_{xk}`$ is nonnegative. It is independent of the frame.

For a triangle write $`(u,v,w)`$ for its three inner products and use cyclic
sums in these variables. Let $`F(u)`$ be the `force` linear combination
of the first twelve Chebyshev polynomials at the argument above,
and $`P_j`$ the Legendre polynomial with $`P_j(1)=1`$.
Define $`Q_0=1`$, $`Q_1=w-uv`$ and
$`Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}`$. These are the real parts of
the angular products $`(\overline{\zeta_x(y)}\zeta_x(z))^k`$ at a root
with $`u=x\cdot y`$, $`v=x\cdot z`$, $`w=y\cdot z`$.
The unmarked slack is

```math
\begin{aligned}
L(u,v,w)={}&-b_0-\tau+\sum_{\text{cyc}}\bigg[
 \frac{f(u)}M-\sum_{j=1}^{12}\ell_j\left(\frac{2P_j(u)}M+\frac N{3C}\right)\\[2pt]
&-\frac2M(1-u^2)f'(u)F(u)
 -(w-uv)(f'(u)F(v)+f'(v)F(u))\\[2pt]
&-2\sum_{k=0}^K\left(Q_k B_k(u)^TG_k B_k(v)
 +\frac{(1-u^2)^k}{M}B_k(u)^TG_k B_k(u)\right)\bigg].
\end{aligned}
```

Each pair occurs in $`M`$ triangles. The $`F`$ terms sum to zero by dotting
the tangent force at every root with $`\sum_{y\ne x}F(x\cdot y)y`$. Thus

```math
E-Cb_0=C\tau+\sum_{\triangle}L
 +\sum_{x,k}R_{xk}
 +\sum_{j=1}^{12}\ell_j\sum_{x,y}P_j(x\cdot y).
```

The last sum is nonnegative by the spherical harmonic addition formula.

## A direction at each endpoint

Choose a marked pair $`A,B`$ of product $`t`$. At $`A`$ take the projected
direction of $`B`$ as first axis and conversely at $`B`$. Use the same unit
normal $`n`$ as second axis. When $`m=1`$ orient $`n`$ so the common neighbor
has nonnegative normal coordinate. For any third point $`z`$ put
$`a=A\cdot z`$, $`b=B\cdot z`$, $`s=n\cdot z`$. Then

```math
\zeta_A(z)=(b-ta)/\sqrt{1-t^2}+is,\quad
\zeta_B(z)=(a-tb)/\sqrt{1-t^2}+is,\quad
s^2=(1+2abt-a^2-b^2-t^2)/(1-t^2).
```


Here $`m`$ denotes the stipulated number of common neighbors. The remaining triangles still use the same $`L`$. The point of the two frames is that the real and imaginary parts of the endpoint sums can now be bounded separately.

<!-- NEW_PAGE -->

# 4. The marked inequality

For a witness with reference product $`t_0`$ let $`d`$ be the rational obtained
by rounding $`(1-t_0^2)^{-1/2}`$ down to 15 decimals. Multiply the extra
rows and columns of block $`k`$ by $`(d\sqrt{1-t^2})^k`$ by congruence.
Write $`c_k,e_k`$ for the columns adjoining $`G_k`$ and $`h_k`$ for the trace
of the trailing block after this operation. At $`k=0`$ only the cosine
column exists and we put $`e_0=0`$. Define
$`J_k(p)=c_k^T\Re p+e_k^T\Im p`$.
Testing the enlarged positive matrix on the real part of $`S_{xk}`$ with
extra entries $`(-1,0)`$ and on the imaginary part with $`(0,-1)`$ gives

```math
R_{xk}\ge2J_k(S_{xk})-h_k.
```

At $`k=0`$ only the first test is needed.

For $`M`$ triangles containing $`A,B`$ use the marked slack

```math
\begin{aligned}
L_*={}&L(a,b,t)+C\tau/M\\[2pt]
&+\sum_k\left[2J_k(p_{Ak}(z)+p_{Bk}(z))
  +\frac{4(1-t^2)^{k/2}c_k^TB_k(t)-2h_k}{M}\right]\\[2pt]
&+o\left((b-ta)f'(a)+(a-tb)f'(b)+(1+t)f(t)/M\right)\\[2pt]
&+v\,d\sqrt{1-t^2}\,s(f'(a)+f'(b))
  +q(\mathbf 1_{a,b\ge0.37}-m/M),
\end{aligned}
```

where $`o,v,q`$ are `opening`, `normal` and `charge`. The last three
terms sum to zero over the third points by the opening and normal force
equations and the definition of $`m`$. The $`4`$ term counts the two marked
endpoints' mutual contributions. Therefore
$`E-Cb_0\ge\sum_{\text{unmarked}} L+\sum_{\text{marked}} L_*`$.
On each closed band the two endpoint bounds can be combined with weights
linear in $`t`$, each one at its own endpoint and zero at the other.
Those weights are fixed throughout the sum for the marked pair.
The marked checker proves nonnegativity of the resulting weighted slack
on both signs for noncommon points and on the positive sign for a common
point. Section 5 gives the square-root test. Unmarked slack is tested for each endpoint separately.
This contradicts $`E\le120.08446745`$.

The endpoints of the bands in `threepoint/replay.py` are the following integers divided by 100. Consecutive entries within a row bound a closed band.

```math
 \begin{aligned}
 m=0&\qquad -18,-16,-14,-12,-8,\\[2pt]
 m=0&\qquad 56,58,60,\\[2pt]
 m=1&\qquad 25,27,29,31,33,35,37,39,41,43,45 .
 \end{aligned}
```

This gives 19 endpoint witnesses for 16 bands. Noncommon third points can be checked with $`a\le0.37`$ by symmetry of the two anchors. In §§3–5 the symbols $`a,b`$ in marked triangles denote the products with $`z`$. On the closed boundary the checks are made for every relevant designation. In particular a coplanar marked neighbor is allowed.

Combining with §2 gives the following rule. For a graph pair let $`c`$ count its common neighbors. Each listed interval is forbidden, including both endpoints.

| $`c`$ | Forbidden product | Upper bound on nonedges | Lower bound on edges |
|---:|:---:|:---:|:---:|
| 0 | $`[-0.18,0.60]`$ | $`-0.18`$ | $`0.60`$ |
| 1 | $`[0.25,0.45]`$ | $`0.25`$ | $`0.45`$ |

For the rest of the proof we relax strict endpoints to closed bounds.

<!-- NEW_PAGE -->

# 5. Exact verification of the marked bounds

## Unmarked triangles

`polynomial.py` forms $`2^{52}(r_1r_2r_3)^3L`$ exactly in centered variables
$`x_i\in[-1,1]`$ for chords $`r_i=(543+257x_i)/400`$ and inner products
$`1-r_i^2/2`$. This range covers $`[\sqrt{0.512},2]`$.
The polynomial is symmetric and has total degree 57. The checker floors
every coefficient and deducts the term count from the constant. This
gives a lower bound since all monomials have absolute value at most one.

`verify.cpp` checks the ordered region. A box can be pruned for invalid
ordering, a chord too short, or a negative upper bound on the Gram
determinant from outward rounded intervals at scale $`2^{35}`$. The
constant minus the sum of absolute nonconstant coefficients bounds the
value below. Terms with positive coefficient and all exponents even can
be omitted from this sum. Otherwise substitute $`x_i\mapsto(x_i\pm1)/2`$
by the binomial theorem and recurse. Each shifted integer contribution
loses less than a unit, so deduct a unit per contribution, plus absolute
values of any dropped small coefficients. A depth limit causes failure.

The initial coefficient norm is checked below $`2^{75}`$. Each exact
substitution is nonexpanding in coefficient 1-norm. Per level, fewer
than $`2^{24}`$ summands per child are rounded. The norm increases by
at most twice this count, including the deduction, since dropping a
term pays for its deduction. Through 71 levels the norm remains below
$`2^{76}`$. The largest binomial factor is below $`2^{51}`$, so signed
128-bit products fit. The sides split cyclically at most 24 times each,
which also bounds the integer arithmetic in the box tests.

## Marked triangles

After the rescaling, the angular powers use $`b-ta+i\sigma\sqrt\Delta`$ and $`a-tb+i\sigma\sqrt\Delta`$. Expanding by parity and clearing cubed chord denominators gives $`P+\sigma Q\sqrt\Delta`$. On $`[l,h]`$ combine the two full inequalities with weights $`(h-t)/(h-l)`$ and $`(t-l)/(h-l)`$. This also combines the unmarked bounds with the same weights.

`marked.py` forms exact rational polynomials in the three chords. In the first two variables it computes tensor Bernstein coefficients. In the centered third variable it takes degree-four Bernstein coefficients and bounds the tail by the sum of absolute power coefficients since the variable lies in $`[-1,1]`$. It rounds $`P,\sigma Q`$ downward and $`\Delta`$ in both directions. `marked.cpp` uses midpoint subdivision with directed integer rounding. If $`z=\sqrt\Delta`$ lies in $`[L,U]`$, then

```math
\frac{\Delta+LU}{L+U}\le z\le\frac{\Delta+(L+U)^2/4}{L+U}.
```

For any chosen constant $`v`$, split $`\sigma Qz=(\sigma Q-v)z+vz`$. For each coefficient of the first term choose the endpoint of $`[L,U]`$ giving the smaller product. For the second term use the lower bound if $`v\ge0`$ and the upper bound otherwise. The upper endpoint is rounded strictly up. The floating square root provides a starting estimate only, followed by exact integer comparisons. An unsuccessful leaf causes the checker to fail.

The signed 64-bit inputs for $`P,Q`$ have magnitude at most $`2^{57}`$ and those for $`\Delta`$ at most $`2^{34}`$ at scale $`2^{30}`$. Subdivision averages stay in range. The square-root endpoints are at most $`2^{32}+1`$. After clearing the common denominator the two products in the final sign test have combined magnitude below $`2^{126}`$ and use signed 128-bit integers.

## Other structural certificates

We use the same expansion from §1 in §§6–8 with different radial features and class weights. In these tests the checker groups pairs and triples into types with known incidences. It distributes each pair contribution among its incident triples, subtracts the rooted cross terms and includes the signed force terms. It verifies radial approximations for the potential with the diagonal force term and for $`f'`$ on each interval. A uniform error on $`f'`$ costs at most that error times the absolute sum of the multiplier's Chebyshev coefficients since $`|w-uv|\le1`$.

The files under `counts/ref` implement the rational polynomials and the directed Bernstein check. A per-type error or allowance, including any loss at a subdivision limit, is multiplied by the number of triples to which it applies. Only boxes proved infeasible may be discarded. A resulting constant is always understood after these deductions. Sections 6–8 detail the remaining bookkeeping. The angular bound in §9 and the map generation in §10 use no numerical discovery.

<!-- NEW_PAGE -->

# 6. Geometry of a crossing

Here $`a_0=0.35`$, $`a=0.37`$, $`b=0.744`$. We rule out a crossing of short arcs with four distinct endpoints and diagonal products $`u,v\ge a_0`$ satisfying $`u+v\ge a_0+a`$. This includes every crossing of contact edges and also one extra arc of product at least $`0.35`$ crossing a contact. No lower bound on the four side products $`s_i`$ is assumed.

At an intersection, convex combinations $`y,z`$ of the two pairs with weights $`(1\pm A)/2,(1\pm B)/2`$ are positively proportional. Set

```math
 p=(1+a_0)/2,\quad r=(1+u)/2,\quad X=A^2,\quad Y=B^2 .
```

Then $`\|y\|^2=r+(1-r)X`$, and similarly for $`z`$ with $`v,Y`$. Both squared norms are at least $`p`$. As $`y\cdot z=\|y\|\|z\|\le b`$, the norms are at most $`b/\sqrt p`$ and both diagonals are at most $`2b^2/p-1\le0.641`$. We use

```math
 t=0.246,\qquad c=0.1577,\qquad \lambda=0.852 .
```


For the endpoint of greater weight in $`y`$, its product with the crossing unit vector equals $`(r+(1-r)|A|)/\|y\|`$ and is at most $`b/\sqrt p`$ by using $`z`$. Its square is $`1-r(1-r)(1-|A|)^2/(r+(1-r)A^2)`$, increasing in both $`r\ge p\gt 1/2`$ and $`|A|`$. The checker compares at $`r=p`$ and $`|A|=t`$, obtaining $`|A|,|B|\lt t`$.

With $`h=t^2`$ and $`L=X+Y+XY`$, a quadratic estimate gives

```math
\sqrt{(p+(1-p)X)(p+(1-p)Y)}\ge p+cL.
```

Indeed, the difference of the squares is $`[p(1-p)-2cp](X+Y)+[(1-p)^2-2cp]XY-c^2L^2`$. Use $`XY\le h(X+Y)/2`$ and $`L^2\le 2h(1+h/2)^2(X+Y)`$, with the signs checked in the verifier.

**Diagonal slope.** Move $`u,v`$ up from $`a_0`$ with $`A,B`$ fixed. The partial derivative of $`4\|y\|\|z\|`$ in $`u`$ is $`(1-X)\|z\|/\|y\|`$. Along the entire rectangle the norms lie in $`[\sqrt p,b/\sqrt p]`$. Both partials are at least $`(1-h)p/b\ge\lambda`$. Thus

```math
4y\cdot z\ge 4p+4cL+\lambda(u+v-2a_0).
```

The four weights in $`4y\cdot z`$ are $`(1\pm A)(1\pm B)`$. Their deviations from one have sum zero and squared sum $`4L`$. Applying Cauchy–Schwarz and completing a square gives $`4y\cdot z\le\sum_i s_i+4cL+\sum_i(s_i-p)^2/(4c)`$. Consequently

```math
G=\sum_i\left(s_i-p+\frac{(s_i-p)^2}{4c}\right)-\lambda(u+v-2a_0)\ge0 .
```


**Side interval.** Write $`S`$ for $`0.390`$ and $`d=(b-S)/4`$. If some side product were below $`S`$, the weighted average $`y\cdot z`$ would be strictly below $`b-d(1-|A|)(1-|B|)`$. For $`w=|A|+|B|`$ and $`0\le d\le2c`$, one has

```math
 d(1-|A|)(1-|B|)+c(X+Y)
 \ge d-dw+\frac{2c+d}{4}w^2\ge\frac{2cd}{2c+d}.
```

The first inequality leaves $`(2c-d)(|A|-|B|)^2/4`$. The checker uses $`S\le b-8c(b-p)/(2c-(b-p))`$, so the right side is at least $`b-p`$. This contradicts $`y\cdot z\ge p+c(X+Y)`$. Thus each $`s_i\ge S`$.

All scalar comparisons in this argument are checked by `cross/verify.py`. In particular the geometry supplies the pair intervals $`[0.390,b]`$ and $`[0.35,0.641]`$ for sides and diagonals, respectively. Section 7 uses the additional information $`G\ge0`$.

<!-- NEW_PAGE -->

# 7. Crossing and degree certificates

## Four marked vertices

Use the four marked vertices as class $`A`$ and the remaining $`m=14`$ as class $`B`$. The pair types $`S,D,X,Y`$ are sides, diagonals, interclass pairs and pairs in $`B`$. They occur $`4,2,4m,\binom m2`$ times. The five triples $`SSD,SXX,DXX,XXY,YYY`$ have counts $`4,4m,2m,4\binom m2,\binom m3`$. Every pair of a type occurs in the same number of triples of each type, by the quadrilateral's dihedral relabelings and permutations of $`B`$.

At a root take the radial features $`T_0(t),\ldots,T_{10-k}(t)`$ for each angular order $`k\le10`$. Root class $`A`$ adds slots for types $`S,D`$, root class $`B`$ one for type $`X`$. At order zero these record the scaled box coordinate on the named pair type. At orders 1 through 5 they record its indicator. Unmatched slots are zero. Add the signed force terms and subtract the rooted forms and two-class Legendre sums. Subtract also $`\mu G+\sigma(u+v-a_0-a)`$ for verified $`\mu,\sigma\ge0`$.

For each pair type $`p`$ and triple type $`T`$, compute $`m_{pT}=n_T\#_T(p)/n_p`$. Free polynomial shares are assigned to selected types. The remaining type for $`p`$ receives the radial term minus the sum of the assigned shares with multiplicities, divided by its own $`m_{pT}`$. Each pair thus pays exactly its total contribution. The five checked triple bounds in `cross/N18-mixed.json` imply

```math
 E\ge\sum_T n_T(C_T-\epsilon_T)
 -\sum_\ell (4(Z_\ell)_{AA}+14(Z_\ell)_{BB})>120.084736798.
```

This contradicts $`E\le U`$. The short-arc contact drawing has no crossing. A third label on an arc of product at least $`0.35`$ would be a normalized convex combination of its endpoints, of original norm at least $`\sqrt{(1+0.35)/2}\gt b`$. Its products with the endpoints would average to that norm, an impossibility. This also prevents overlaps. The same argument for a short contact triangle gives $`\sqrt{(1+2a)/3}\gt b`$. Hence every triangle bounds an empty face and every edge has at most two common neighbors.

## One marked vertex

To exclude degree at most three at $`P`$, pad its neighbors to a class $`A`$ of size $`d=3`$. The rest form $`B`$ and have products with $`P`$ at most $`a`$. To exclude degree at least seven take any $`d=7`$ neighbors as $`A`$, using products at least $`a`$ there. In either case leave the unconstrained pole pairs and all ordinary pairs in $`[-1,b]`$.

Use §1 with extra features distinguishing $`A`$ at the pole and the pole at ordinary roots. The four weight polynomials on $`P\to A,P\to B`$, ordinary to pole, and ordinary to ordinary pairs are independent. The four triple tests $`PAA,PAB,PBB`$ and all-ordinary have multiplicities

```math
 \binom d2,\quad d(17-d),\quad\binom{17-d}2,\quad\binom{17}3 .
```

The next section records the distribution that lets the ordinary triples use one test.

<!-- NEW_PAGE -->

# 8. Face and degree counts

For $`n=18`$, a pair of classes $`i,j`$ and positive semidefinite class matrices $`M^\ell`$ put

```math
Z_{ij}(t)=\sum_{\ell}\left[M^\ell_{ij}P_\ell(t)+
   (M^\ell_{ii}+M^\ell_{jj})/(2(n-1))\right].
```

The sum of these quantities over unordered pairs is half a nonnegative addition-formula sum. Subtract it. The checker uses the following distribution among triples, with a pair always charged exactly once.

* Distribute the radial potential and diagonal angular terms of a pole pair evenly over the $`n-2`$ triples containing it. Do the same for its $`Z_{Pi}`$. A share correction for an endpoint in class $`i`$ has coefficient $`-(|B|-1_{i=B})/(n-2)`$ when the other endpoint is in $`A`$, and $`(|A|-1_{i=A})/(n-2)`$ when it is in $`B`$. The total is zero.
* Distribute the radial and diagonal angular terms of an ordinary pair over its $`n-3`$ ordinary triples, together with $`-Z_{BB}-h`$ for a freely chosen polynomial $`h`$. Assign $`Z_{BB}-Z_{ij}+h`$ to the triple containing that pair and the pole. Thus all ordinary triples share a single test.

The files `valence/final3.json` and `final7.json` give lower bounds respectively above $`120.08833538`$ and $`120.08582969`$. Thus $`4\le d_i\le6`$ at every vertex.

## Affine inequalities

Write $`m,T`$ for edge and triangle counts. Define

```math
 W=\sum_i\binom{d_i}2,\quad H=T-2m+64,\quad
 V=W-10m+270=\sum_i\frac{(d_i-5)(d_i-6)}2=n_4 ,
```

where $`n_4`$ is the number of degree-four vertices. In the one-class version of §1, use separate features and force weights on the two product intervals. For a triple with $`j`$ edges add

```math
 \alpha j/16+\beta\mathbf1_{j=3}+\gamma\binom j2+\delta/816-C.
```

Each edge belongs to 16 triples and each adjacent pair of edges determines exactly one triple. With per-triple loss $`\epsilon`$ and Legendre weights $`z_\ell`$ this gives

```math
 E+\alpha m+\beta T+\gamma W+\delta\ge816(C-\epsilon)-18\sum_\ell z_\ell.
```

Substitute $`E\le U`$ and the definitions of $`H,V`$. The first four files `dH`, `gm`, `hv`, `hvm` under `counts/certs` give $`H\le0,\ m\ge42,\ V\le6`$, and $`V\le52-m`$ for $`42\le m\le48`$. The comparisons with the integer ranges are rational in `N18/proof/front.py`. Planarity gives $`m\le48`$.

Count faces of each component separately. All triangles are facial on exactly one side by §7 and the degree bound. Every facial walk has length at least three. Summing Euler's identity in the $`c`$ components gives

```math
 H=8(c-1)+\sum_{F:\,|F|\ge4}(|F|-4).
```

Hence $`c=1`$, $`H=0`$, with $`48-m`$ quadrilaterals and all other faces triangles. At $`m=42`$ the identity $`n_6=V+2m-90`$ forces $`V=6,n_6=0`$. Now `widemd` also subtracts nonnegative polynomial weights on pairs times $`d_i+d_j-8`$, $`10-d_i-d_j`$, or on edges $`2-c_{ij}`$ for $`c_{ij}`$ common neighbors. These are obtained by counting the two other edges over the 16 triples, and their simultaneous presence. It excludes $`(m,H,V)=(42,0,6)`$. Thus $`43\le m\le48`$.

<!-- NEW_PAGE -->

# 9. Three-connectivity

## Angular spans

Put $`\beta=\arccos(a/(1+a))`$. In the link of a point $`u`$, the cosine of the smaller angle between neighbors with radial products $`p,q`$ is at most

```math
C(p,q)=\frac{b-pq}{\sqrt{(1-p^2)(1-q^2)}}.
```

For fixed $`q`$ its derivative in $`p`$ has the sign of $`bp-q`$. The maximum on $`[a,b]^2`$ occurs at a corner. The four exact checks in `gram.py` give $`C^2\lt (1+2a)/(2+2a)`$ there, hence every such angle exceeds $`\beta/2`$. For nonadjacent neighbors replace $`b`$ in the numerator by $`a`$. The derivative is then negative in each variable, giving a strict angle bound $`\gt \beta`$ since nonedges have product $`\lt a`$.

Consider a nonedge $`uv`$ with product $`t\lt a`$ and with a common neighbor $`x`$. Then $`t\gt -1`$ because $`a\gt 0`$. Put $`p=u\cdot x`$, $`q=v\cdot x`$. Let $`A_x`$ be the unsigned angle from $`uv`$ to $`ux`$ at $`u`$ and $`B_x`$ the analogous angle at $`v`$. Both are less than $`\pi/2`$ since $`q-tp,p-tq\gt 0`$. In fact

```math
A_x+B_x\le2\beta.
```

To prove it, put $`D=1+2tpq-t^2-p^2-q^2`$. For $`D\gt 0`$, differentiating the cosine formula gives

```math
\partial_p(A_x+B_x)=
\frac{t-pq-1+p^2}{(1-p^2)\sqrt D}<0,
```

because the numerator is at most $`-(1-p)(1+p-a)`$. The same holds for $`q`$. The segment from $`(p,q)`$ to $`(a,a)`$ is feasible. Indeed $`2a\le (u+v)\cdot x\le\sqrt{2+2t}`$ gives feasibility of $`(a,a)`$ and $`D\ge0`$ describes an ellipse. Its strict convexity and continuity cover the boundary cases. At $`(a,a)`$ both cosines are $`a\sqrt{(1-t)/((1+t)(1-a^2))}\ge a/(1+a)`$, proving the bound.

For **any subset** of the common neighbors let $`L_u,L_v`$ be their angular spans at the two anchors in the open half-planes facing the other anchor. Then

```math
L_u+L_v\le4\beta.
```

If the points are all on one closed side of the great circle $`uv`$, the sum is at most $`\pi\lt 4\beta`$. Otherwise the same neighbor is outermost at both ends on each side. Indeed project centrally to a plane with normal $`u+v`$, which has positive product with all these points. For two common neighbors on the same open side the two paths of length two from $`u`$ to $`v`$ do not cross, so the two triangles on that base are nested. The outer triangle has the larger angle at both ends, since central projection preserves the order of the rays. The two outermost neighbors therefore contribute at most $`2\beta`$ each. A neighbor on the base has zero angles and does not change this upper bound.

Consequently three common neighbors cannot be independent. Each endpoint would see two gaps exceeding $`\beta`$. Four common neighbors must induce a connected graph. Otherwise each linear order has a consecutive pair from different components, so one gap exceeds $`\beta`$ and two exceed $`\beta/2`$. Either violation gives $`L_u+L_v\gt 4\beta`$. Five common neighbors are impossible by the same sum, using four gaps each above $`\beta/2`$.

## A cut vertex is impossible

No face walk can repeat a vertex. The two closed subwalks would each have length at least three, since the graph is simple and a facial walk cannot backtrack at degree at least two. This rules out a cut vertex, where a transition between different components would cause such a repetition. The remaining issue is a cut of size two.

<!-- NEW_PAGE -->

# 9. Three-connectivity continued

Suppose deleting $`u,v`$ leaves at least two components. Each touches both anchors. The edges to any one component form a contiguous block in the cyclic order at $`u`$, and likewise at $`v`$. Indeed two such edges and a path in that component make a Jordan curve. All edges from $`u`$ to other components must be on the side containing $`v`$, since these components reach $`v`$ without crossing the curve. Regard a direct edge $`uv`$, if present, as a separate block. At a transition between distinct component blocks the intervening face is the union of two $`u`$–$`v`$ paths, one through each component. It must visit $`v`$ to pass from one to the other, and it visits each anchor exactly once. Each path has at least two edges. All such paths therefore have length two.

If $`uv`$ is an edge, there is a transition between two component blocks away from the single direct-edge block. A path $`u,x,v`$ there also bounds a facial triangle $`uxv`$ using the direct edge. The triangle and the intervening face occupy both sectors at $`x`$, forcing degree two.

If $`uv`$ is a nonedge, each component contributes two boundary paths. Their middle vertices are distinct, since otherwise the only attachments to both anchors are through a single vertex $`x`$ and $`x`$ is a cut vertex or has degree two. Choose two components. Their four middle vertices are common neighbors inducing a disconnected graph, contrary to the angular bound. The graph is therefore 3-connected.

# 10. Exhaustive map coverage

The aim is the following implication. Any graph satisfying §§7–9 either fails one of the nine inequalities of §11 or occurs up to a permutation in the supplied lists. We establish coverage independently of the software that first proposed those lists.

## Completing the quadrilaterals

A quadrilateral face $`abcd`$ has no chord in the map. A chord on its other side separates the two remaining corners on deletion of the endpoints, contradicting 3-connectivity. Call a diagonal admissible if its endpoints have just two common neighbors. At least one of the two diagonals is admissible.

Indeed, if both have a third common neighbor, draw the paths of length two through these extra vertices in the closed disk on the nonfacial side of $`abcd`$. They connect alternating boundary vertices. The paths must meet, so their two interior vertices are the same vertex. This is the center of a wheel. Each of the four triangles around it must be a face in the sector bounded by its two spokes and the corresponding rim edge, since the other side contains the other rim vertices. The wheel fills the disk. Its rim vertices have degree three, which is impossible here.

Add an admissible diagonal across the face. The only two new triangles are its two new faces, and all old triangular faces remain. The simple map remains 3-connected and has minimum degree at least four. Repeat to obtain a simple triangulation with every triangle facial, using $`48-m\le5`$ diagonals. At all intermediate steps, $`n_4\le6`$. After $`j`$ insertions each degree is at most $`6+j`$, and $`\sum_i(d_i-6)_+\le 2j`$.

The choice of a particular admissible diagonal is free at every step. For each intermediate map choose the **minimum score** among all admissible diagonals in all remaining quadrilaterals, with the score computed by `Traversal::score` on the map before insertion. It is an integer function of endpoint degrees and the degrees of their neighbors. It is invariant under relabelling. This freedom saves most of the reverse search. No tie-breaking decision is needed because the reverse search keeps all ties.

In particular a map with $`m`$ edges can be reached from its triangulation by $`48-m`$ deletions. The next step supplies all possible starting triangulations.

<!-- NEW_PAGE -->

# 10. Generating the triangulations

Call a triangulation eligible if it is simple, has at least six vertices and every triangle is a face. In such a triangulation every edge has precisely two common neighbors. Each vertex link is an induced cycle and has length at least four. A triangle among the neighbors of a degree-three vertex would separate that vertex from all other vertices off the triangle. For the same reason there is no four-clique. At six vertices the degree sum is 24, so all degrees are four. The complement is a matching, which gives the octahedron.

**Contraction lemma.** Every eligible triangulation with more than six vertices has an edge in no induced four-cycle.

If there is no induced four-cycle, choose any edge. Otherwise take a disk bounded by an induced four-cycle minimizing the number of vertices strictly inside, allowing either side of any such cycle. Its interior is nonempty because a triangulated disk on four boundary vertices alone has a diagonal. The interior vertices induce a connected subgraph. In fact each small triangle in the disk meets the interior, and crossing an internal edge from triangle to triangle retains an interior vertex, since there is no boundary chord. This proves connectedness by the connected dual of a triangulated disk.

If the interior has two or more vertices, choose an edge joining two of them. A four-cycle containing that edge cannot meet the exterior of the closed disk, since it would need at least two boundary vertices as well. If it were induced, its inside disk would contain fewer interior vertices than the chosen one. Thus this edge works.

Otherwise the disk is a wheel with sole interior vertex $`x`$. If every spoke lies in an induced four-cycle, each such cycle must reach the exterior, by minimality. It consists of $`x`$, two opposite boundary vertices and a common exterior neighbor of those two. Considering consecutive spokes forces exterior length-two paths for both opposite pairs, hence a single exterior vertex by the alternating-endpoints argument above. Facial triangles then fill the exterior wheel. This is exactly the octahedron, a contradiction.

Contract the edge furnished by the lemma and coalesce the two pairs of duplicate edges. The contracted edge had exactly two common neighbors, so the resulting sphere map is simple and triangular. A triangle not using the new vertex remains facial. A triangle through it is still facial when its two other vertices were both adjacent to one of the old endpoints. They survive as a face since the only removed faces are the two at the contracted edge. In all other cases those vertices together with the contracted edge form an induced four-cycle, contrary to its choice. Thus the new triangulation is eligible.

Conversely, an inverse move splits one vertex along two nonconsecutive neighbors in its link. The two chosen neighbors are both retained and copied to the new vertex. The vertices strictly along one of the two arcs move to the new vertex, and the two split vertices are joined. Interchanging the arcs only relabels the new endpoints. Both arcs have interior vertices because neither split vertex could have degree three. The split preserves eligibility. In particular there is no edge joining the chosen neighbors, and the two triangles on the split edge are its only triangles. This proves the generation by induction.

`tri.cpp` enumerates all inverse moves through order 18. Its labelling procedure starts at a directed triangular face and follows the cycle of common neighbors at each visited vertex. The key stored in the set is a relabelled full adjacency matrix. Even a poor choice of labelling can only produce redundant representatives. Distinct matrices can never be merged by a hash collision. The degree and excess bounds on completion are used only at order 18, where the program retains 421,525 starting triangulations.



<!-- NEW_PAGE -->

# 10. Reverse deletion and matching

`erase.cpp` tries deleting each remaining edge of a map. Its endpoints must have degree at least five and exactly two common neighbors. These neighbors are opposite corners of the new quadrilateral. Its boundary edges cannot be removed later in that path, since each has lost a common neighbor and at most one is left. The previous quadrilaterals therefore persist. Removing the edge cannot create a triangle. At depth $`d`$ the score comparison tests whether the last removed diagonal could have been selected by the completion rule. At most $`5-d`$ further deletions are possible, so cases with more than six degree-four vertices or excess above $`2(5-d)`$ can be dropped.

For an actual target, use the specific completion path above in reverse. Each deletion is present in the search. All score comparisons hold because the opposite pairs stored in the quadrilateral list are precisely the available diagonal candidates on this path. The continuation argument survives the initial relabelling of a triangulation because its embedding is determined by the triangles and its induced links. Hence the search visits a labelled copy of every target.

At every depth with degrees at most six and the required $`n_4`$ cap, require one of the following.

1. At least one independently verified histogram inequality of §11 excludes this adjacency matrix.
2. An explicit permutation agrees on **all** entries with a graph in the checked target lists.
3. A specific pair of vertices disconnects this graph on deletion, ruling it out by 3-connectivity.

Fingerprinting in step 2 only supplies candidates for comparison. Failure of all three tests aborts the program. There is no need to identify isomorphic visits. Counts in the replay log are numbers of visits including repeats.

## Domains attached to the matrices

For each pair let $`e`$ be its edge indicator, $`d`$ the sum of endpoint degrees and $`c`$ its common-neighbor count. A contact uses $`[a,b]`$ and a noncontact $`[-1,a]`$. Intersect with §4. If $`c\gt 0`$, write $`z`$ for the sum of the common neighbors. Then

```math
 (2ca)^2\le((x_i+x_j)\cdot z)^2\le (2+2t)c(1+(c-1)b)
```

by Cauchy–Schwarz. This gives

```math
 t\ge\frac{2ca^2}{1+(c-1)b}-1 .
```

For an additional improvement consider a nonedge with product at least $`0.35`$. By §7 its short arc cannot cross an edge, overlap an edge or pass through another vertex. It must lie in a single face, so it is a diagonal of a quadrilateral. Each of its four sides belongs to at most one triangle. Thus, retaining in the graph only edges with at most one common neighbor, the two nonedge endpoints must still have at least two common neighbors. If this condition fails use upper bound $`0.35`$.

All subsequent tests can use any enlargements of these domains. In the final labelled files the endpoints are rounded outwards in billionths. `study/grouped.py` reconstructs them by decoding every adjacency matrix and applying the indicated permutation. The graph names are short digests for indexing. The interface checks the underlying records.

<!-- NEW_PAGE -->

# 11. Pair counts and the rank-three bound

## A reusable three-point estimate

Modify the count test of §8 with no affine terms. For each constituent pair in a triple add $`h_{e,r}(t)`$, with $`r`$ the number of contacts among the other two pairs. These six free polynomials have a decisive advantage. For a fixed graph the multiplicities with which they occur depend only on $`v=35e+7(d-8)+c`$. Indeed the number of third vertices joined to both endpoints is $`c`$, while the sum of the two residual degrees is $`d-2e`$. Therefore

```math
 (m_0,m_1,m_2)=(16-d+2e+c,\ d-2e-2c,\ c).
```

After the four triple tests this gives

```math
 \begin{aligned}
 E-U&\ge B+\sum_{i<j}p_{v_{ij}}(t_{ij}),\\[2pt]
 B&=816(C-\epsilon)-18\sum_\ell z_\ell-U,\qquad
 p_v(t)=-\sum_{r=0}^2 m_r h_{e,r}(t).
 \end{aligned}
```


For each of nine certificates `special/verify_hist.py` proves by univariate Bernstein tests that $`p_v(t)\ge w_v-\epsilon'`$ for every possible pair type. Here even the weaker zero-neighbor exclusion $`[-0.08,0.56]`$ suffices. Common-neighbor counts run to 2 on edges and 6 on nonedges. Entries $`w_v`$ have denominator $`2^{49}`$. The C header rounds $`2^{49}(B-153\epsilon')`$ strictly down and is reconstructed byte for byte. Thus a nonnegative integer score proves $`E\gt U`$.

## A matrix for the remaining variation

The survivors have the following counts, with the two sets of six lists added.

| Edges | 48 | 47 | 46 | 45 | 44 | 43 |
|---:|---:|---:|---:|---:|---:|---:|
| Records | 115 | 4,309 | 74,061 | 508,211 | 1,247,956 | 778,119 |

A tenth witness, `N18/innerwork/shares.json`, keeps the dependence on $`t`$. Let $`G`$ be the full Gram matrix. For $`\eta=1/100`$ put $`q_v(t)=p_v(t)/\eta-t^2`$ and let $`m_v(x)`$ denote any lower bound for $`\min_{t\in I_v}(q_v(t)+2xt)`$ on the pair interval. For every symmetric matrix $`X`$ and real $`s`$,

```math
\begin{aligned}
 (E-U)/\eta \ge {} & B/\eta + \sum_{i<j} m_{v_{ij}}(X_{ij}) + \operatorname{tr}X -9 +18s\\[2pt]
 &+\tfrac12\|G\|_F^2-\langle X+sI,G\rangle .
\end{aligned}
```

This follows by summing and using $`G_{ii}=1`$. The last two terms are at least $`-\tfrac12\sum_{k=1}^3\max(0,\lambda_k(X+sI))^2`$ for eigenvalues in descending order. Apply the trace inequality and minimize three scalar quadratics over the nonnegative eigenvalues of $`G`$. All its other eigenvalues vanish because the ambient dimension is three.

<!-- NEW_PAGE -->

# 12. Certifying the spectral bound

For each pair type the rational polynomial $`q_v`$ has degree at most seven. Round the interval endpoints outwards to the grid of step $`2^{-10}`$. On one grid cell let $`b_k`$ be the degree-seven Bernstein coefficients rounded down in units $`2^{-38}`$. Subtract the smallest common nonnegative integer loss from both endpoint ordinates such that their chord has all its Bernstein coefficients at most $`b_k`$. At shared nodes take the lesser of the two ordinates. This gives a continuous piecewise linear lower bound. Passing to the lower convex hull of those nodes preserves validity. The minimum over the hull after adding $`2xt`$ occurs at a vertex. The C++ routine `minimum` searches these vertices with integer comparisons, after checking the hull's order and slopes. The normalized base $`B/\eta`$ is rounded down in the same units.

In `spectral.cpp` the numerical eigensolver and iteration merely propose $`X,s`$ and an auxiliary matrix $`V`$. The function `accept` receives the proposed data as integers in units $`2^{-24}`$. It forms


```math
 M=VV^T,\qquad D=V(X+sI)V^T,\qquad
 h=\min_i\big(M_{ii}-\sum_{j\ne i}|M_{ij}|\big),\qquad
 u_i=D_{ii}+\sum_{j\ne i}|D_{ij}|.
```


The row-sum bounds imply $`M\succeq h I`$ and $`D\preceq\operatorname{diag}(u_i)`$. A successful check has $`h\ge1/2`$, so $`V`$ is invertible. Let $`u_{[k]}`$ be the $`k`$th largest entry. On the coordinate subspace omitting the $`k-1`$ largest entries, the quotient $`y^TDy/(y^TMy)`$ is at most $`\max(0,u_{[k]})/h`$. The min-max principle applied after the invertible substitution $`V^Ty`$ proves the required upper bounds on all three positive parts. Their dyadic ceilings are squared and deducted. Strict positivity after this deduction excludes the graph.

For the integer arithmetic all entries of $`X,s`$ have absolute value at most 64 and those of $`V`$ at most 2. At the integer scale a row product for $`V(X+sI)`$ fits below $`19\,2^{55}`$ in magnitude. The row absolute sums used in the lower bound for $`M`$ are below $`18^2 2^{50}`$. These fit signed 64 bits. The corresponding sums for $`D`$ are below $`18^2\cdot19\cdot2^{80}`$ and use signed 128 bits. The checker limits scaled eigenvalue ceilings to $`2^{50}`$, so their squares and the complete sum in units $`2^{-49}`$ fit signed 128 bits. The support ordinates have magnitude at most $`2^{52}`$ at their integer scale and the affine corrections at most $`2^{45}`$.

## Accounting for the 2,612,771 records

The file `N18/innerwork/compact.zip` assigns a test to each record in input order. For the remaining tests a tag selects a numerical proposal or a stored matrix. Each proposed factor must pass the integer comparison of §13.

| Test | Records |
|:---|---:|
| Rank-three estimate | 2,476,135 |
| Degree-five Legendre, uniform start | 100,310 |
| Degree-five Legendre, fixed start | 31,897 |
| Degree-six Legendre, fixed start | 847 |
| Stored degree-five or degree-six factors | 79 |
| Passed to subdivision | 3,503 |

The 12 input files are reconstructed from `N18/proof/graphs.xz`. The output lists of 3,503 records are checked byte for byte. It suffices that each input passes its test or appears in the output. The quoted counts describe the supplied replay. The conclusion needs no success rate for the numerical search.

## Independent alternative

The direct route `N18/proof/direct.py` uses §13 alone throughout this pass. It reads stored factors and independently decodes every adjacency matrix in `direct.cpp`. It closes 2,608,372 records at order five and 896 at order six. The six remaining lists are identical to the ones above. This alternative bypasses the spectral inequality and all numerical factor reconstruction.

<!-- NEW_PAGE -->

# 13. Labelled Legendre bounds and subdivision

For matrices $`Z_\ell=F_\ell^T F_\ell`$ and chord intervals $`I_{ij}`$, §1 implies

```math
 E\ge-\sum_\ell\operatorname{tr}Z_\ell+
 \sum_{i<j}\min_{r\in I_{ij}}
 \left(\frac1r-2\sum_\ell(Z_\ell)_{ij}P_\ell(1-r^2/2)\right).
```

Use five or six orders with factor row counts $`9,3,4,3,2`$ and optionally $`4`$. Entries are signed 16-bit integers scaled by $`2^{-15}`$. All 18 labels have their own columns. The checker rounds chord endpoints out by integer square roots and uses a uniform partition of each interval. For subdivision the partition has 32 segments.

After multiplication by $`r`$ the numerator has degree at most $`2L+1`$ at order $`L`$. Divide its Bernstein coefficients componentwise by those of $`r`$, which are positive. The quotient at any point is a convex combination of the coefficient ratios, using the denominator contributions as weights. In `zonal/table.py` each ratio for the constant and Legendre components is rounded down in units $`2^{-26}`$. For a negative multiplier the integer kernel subtracts another unit times its absolute magnitude. The scaled components are bounded by $`2^{28}`$ and the sum of absolute multipliers including $`2^{30}`$ is checked below $`2^{34}`$. A row fits a signed 64-bit integer and the full sum with the trace deductions fits signed 128 bits. The final result rounded down to units of $`2^{-42}`$ must exceed $`U`$ strictly.

## Closing the first trees

A node splits one current interval at a strict interior segment boundary. The checker descends into both children including their shared endpoint. At every leaf it proves the inequality above for all products in the box. It requires the complete traversal and consumption of the factor stream.

`N18/proof/streams.py` reconstructs each graph from its graph6 record. It checks the full permutation for any transferred proof. Earlier tests may enlarge the nonedge cap from $`0.35`$ to $`0.36`$ or $`0.37`$ and use the weaker common-neighbor constraints of §2. The checker matches the 3,503 records, with 3,433 closed by 237,893 leaves. It reproduces the 70 remaining adjacency matrices.

## Fifty further exclusions

Using the full intervals of §10, `N18/alternatives/replay.py` closes 50 of these 70 graphs with 1,808,492 leaves. The minimum checked lower margin over $`U`$ on these trees is

```math
 \frac{624747517}{4294967296000000000}>1.45\cdot10^{-10}.
```

The strict comparison uses integers. The nine additional deletion trees in the ledger are redundant and omitted. Section 14 gives a substantially smaller joint bound for all fourteen deletions and the candidate itself.

<!-- NEW_PAGE -->

# 13. Ordered cuts on two graphs

Two of the remaining twenty graphs are handled by first narrowing their boxes. For this purpose even a subgroup of the permutations preserving the current interval box suffices. We never require equalities of pair products in the unknown configuration.

Number pair variables as in `cover.json` and use endpoints in units of $`10^{-9}`$. The 35 cut numbers index directions in that file. A row $`(i,j,w)`$ uses the direction of cut $`i`$ and the representative pair of index $`j`$, with halfwidth $`w`$ about the corresponding rounded center. Let $`G`$ consist of the candidate's permutations preserving the current **whole** labelled interval box. The permutations and their actions on pair indices are checked. In each stage, $`G`$ and the starting box are kept fixed for every row in the stage.

For an upper cut, if any product in $`G j`$ meets or exceeds the boundary, send its **largest** member to $`j`$. For a lower cut use the smallest. A permutation cannot change the energy. The image is in the tested interval box restricted by the violated cut and the inequalities saying that $`j`$ is extreme. Proving strict exclusion there allows a simultaneous cut on all of $`G j`$. The interval-preserving group suffices even for asymmetric alternative graphs, since each tested bound applies to all configurations obeying the indicated intervals. Equality is covered at the shared boundary. There is no equality hypothesis on distinct pair products.

For subdivision use chords $`r=(2-2t)^{1/2}`$ and a grid with 32 equal segments on each pair interval. The root chord endpoints are rounded outwards at scale $`10^9`$ by integer square roots. An upper order $`t_a\ge t_b`$ gives $`r_a\le r_b`$. Remove the branch if the lower end of $`r_a`$ exceeds the upper end of $`r_b`$. Otherwise shorten the admissible segment runs, rounding out and retaining at least one segment in an equality case. This is the operation in `Proof.narrow` in `cover18.py`.

The subgroup used for a split fixes $`j`$, preserves its extremum comparisons, and preserves both the root intervals and all current segment runs. On a split of $`k`$, the encoded common side restricts **every** image of $`k`$ under this subgroup. The other side restricts just $`k`$. Either all images are on the common side, or a permutation moves an offending product to $`k`$. The tree includes both children. No discarded order contradiction is inferred from floating-point endpoints.

The files in `N18/outerwork` implement this check. The rows below give the graph key, number of stages, number of cuts and number of energy leaves.

| Graph | Stages | Cuts | Leaves |
|:---|---:|---:|---:|
| `4aefe3edf5d3831e` | 10 | 267 | 33,937 |
| `80fe6380ba8b19d7` | 22 | 577 | 381,299 |

Each of these 415,236 energy leaves uses the preceding Legendre comparison, with a bound at least

```math
 264068536549613/2199023255552>U .
```

Each graph retains a terminal box. A single certificate in §14 covers both. The checker reconstructs the terminal intervals by applying the verified cuts to the original domains.

## Accounting convention

A box comparison is a statement about every tuple within closed product intervals. It remains applicable if reordering a tuple changes its original presentation. In particular a permuted tuple on a shared endpoint need not reproduce the original edge designations. All comparisons after the intervals are fixed use just the intervals, the Gram conditions and identities valid for any configuration. The conditional bounds used to derive those intervals are applied before this step.

<!-- NEW_PAGE -->

# 14. A labelled three-point comparison

Fix one interval for each of the 153 pairs. On an interval normalize the product $`t`$ affinely to $`x\in[-1,1]`$. At root $`i`$ and order $`k`$ use §1 with a vector $`\phi_{ik}(j,t)`$ of selected Chebyshev features on that labelled endpoint. Features belonging to other endpoints vanish, except for a global constant slot. For $`k=0`$ add a vector $`\rho_i`$ to $`S_{i0}`$, equal to one on the global slots and zero elsewhere. Write $`F_{ik}`$ for the positive matrix. Let $`Z_\ell`$ be positive matrices on labels. All are supplied as rational Gram factorizations.

For each pair let $`R_{ij}`$ collect the diagonal rooted terms and the two interactions with $`\rho`$, summed over the two orientations $`(i,j),(j,i)`$. The contribution at root $`i`$ is

```math
 \sum_k (1-t^2)^k\phi_{ik}(j,t)^TF_{ik}\phi_{ik}(j,t)
 +2\rho_i^TF_{i0}\phi_{i0}(j,t).
```

Assign a polynomial share $`p_{ij}^h`$ to each third label $`h`$. For each triple define

```math
 A_{ijh}=\sum_{\text{pairs}}p_{ij}^h
 -2\sum_{\text{roots}}\sum_k Q_k(u,v,w)\phi_{ik}(j,u)^TF_{ik}\phi_{ik}(h,v).
```

In each summand the labels are permuted to put the indicated pair or root first. Subtract sums of squares weighted by $`1`$, $`1\pm x`$ on any of the three axes, or the Gram determinant. These weights are nonnegative on feasible triples. Bound the exact residual by its constant Chebyshev coefficient minus the absolute sum of the others. This proves $`A_{ijh}\ge c_{ijh}`$.

For extra pair terms $`e_{ij}(t)`$, define

```math
 K_{ij}=\sum_{h\ne i,j}p_{ij}^h+R_{ij}+2\sum_\ell(Z_\ell)_{ij}P_\ell(t)-e_{ij}(t).
```

On an enclosing chord interval $`[r_0,r_1]`$ use its normalized coordinate $`\xi`$. Form the exact remainder

```math
 D=1-rK_{ij}(1-r^2/2)-(1+\xi)\sigma_+-(1-\xi)\sigma_- ,
```

where $`\sigma_\pm`$ are sums of squares. A Chebyshev lower bound $`d`$ on $`D`$ gives $`f\ge K_{ij}-\epsilon_{ij}`$ with $`\epsilon_{ij}=\max(0,-d)/r_0`$. Summing, restoring the nonnegative forms and charging their constant terms gives

```math
 E+\sum_{i<j}e_{ij}\ge\sum_{i<j<h} c_{ijh}
 -\sum_i\rho_i^TF_{i0}\rho_i-\sum_\ell\operatorname{tr}Z_\ell-\sum_{i<j}\epsilon_{ij}.
```

This is the formula in `N18/bridge/check16.py`. Orbit compression only reduces storage. The checker expands every label and verifies all pairs and triples individually.

<!-- NEW_PAGE -->

# 14. The last twenty graphs

## Five ordinary bounds

With $`e_{ij}=0`$, the preceding comparison gives the following lower bounds rounded down. The first three use entire graph boxes. The last uses a box containing both terminal boxes of §13.

| Graph or domain | Energy lower bound |
|:---|---:|
| `7ec43f949b6be987` | 120.088491809473857947 |
| `e2a918d7b6f87440` | 120.089266886320530219 |
| `732feb0c92ab30d1` | 120.088145833963175633 |
| Both terminal boxes | 120.084853750897060345 |

All four numbers exceed $`U`$. The full boxes are checked by `N18/typed/verify.py`, the shared terminal comparison by `N18/bridge/flip.py`.

## A single penalized comparison

Normalize each row of `N18/reference.txt` to obtain $`P`$ and put $`g(X)=(t_{ij})_{i\lt j}`$. Its Euclidean norm counts each pair once. The last fifteen graphs consist of the candidate `53584c2eb9183d90` and fourteen graphs obtained by deleting edges. The explicit labellings make $`(0,6)`$ a deleted edge in every deletion case.

The degree-ten comparison `N18/bridge/deletion.xz` uses $`e_{ij}=-(t-\tau_{ij})^2/5000`$ on a **single box covering all fifteen domains**. The checker verifies each inclusion, the common coefficient and all centers. Each center differs from the rounded reference center by less than $`10^{-10}`$, and the latter is within $`10^{-9}`$ of $`g(P)_{ij}`$. The bound is

```math
 E(X)-\frac1{5000}\|g(X)-\tau\|^2\ge120.084467273564365992 .
```

Since $`U-120.084467273564365992\lt (0.031)^2/5000`$, we obtain

```math
 \|g(X)-\tau\|<0.031,\qquad \|g(X)-g(P)\|<0.0311.
```

For each deletion the product at $`(0,6)`$ is at most $`0.37`$, while its rounded reference center exceeds $`0.4558`$. This contradicts the first inequality even allowing center error.

## Coverage concluded

`N18/proof/ledger.py` verifies that the full records split into disjoint sets of sizes $`50+3+2+14+1=70`$. Thus every minimizer can be labelled so that it belongs to the Gram ball of radius $`0.0311`$ about $`P`$. The only remaining task is to identify its minimum there. We prove uniqueness in a larger ball.

<!-- NEW_PAGE -->

# 15. Alignment and a local comparison

Put $`n=18`$, $`r=0.0375`$, $`\tau=0.0865`$ and consider

```math
 \mathcal D=\{Y\in(S^2)^{18}:\|g(Y)-g(P)\|\le\tau\}.
```

In this section $`\tau`$ denotes a radius. The local calculation `study/local.py` verifies its estimates for every unit tuple $`X`$ within $`10^{-43}`$ coordinatewise of $`P`$. It uses Arb ball arithmetic at 420 bits, checking matrix positivity by interval elimination with positive pivots.

## Alignment

For any such $`X`$, align $`Y`$ to maximize the sum of corresponding dot products over $`O(3)`$. Treat $`X,Y`$ as matrices with unit rows and write $`d_i=y_i-x_i`$, $`D_i=|d_i|^2`$, $`D=\sum D_i`$. The vector $`d`$ stacks all rows. Put

```math
R=X^TX,\qquad S=X^TY\succeq0,\qquad T=S-R,\qquad M=(Y-X)^T(Y-X).
```

The positive semidefinite symmetry of $`S`$ follows from the singular value decomposition. In particular $`\sum x_i\times d_i=0`$. Put $`\delta=\|g(Y)-g(X)\|`$. Direct expansion gives

```math
2\delta^2=2\operatorname{tr}(MR)+2\operatorname{tr}T^2+4\operatorname{tr}(MT)+\operatorname{tr}M^2.
```

Equivalently this is the trace of
$`(M+4T/3)^2+2T^2/9+4MS/3+2MR/3`$.
With $`R\succ\rho I`$, $`\rho=n/3-1/2`$, this proves $`D\le3\delta^2/\rho`$.

The linear part of the full Gram change has squared Frobenius norm $`2\operatorname{tr}(MR)+2\operatorname{tr}T^2`$. The remaining matrix has norm at most $`D`$. Hence $`\delta\ge \sqrt{\rho D}-D/\sqrt2`$. For $`\delta\le\tau`$ the first bound places $`\sqrt D`$ in the increasing range of this last quadratic, and $`\tau\lt r(\sqrt\rho-r/\sqrt2)`$ verifies $`\sqrt D\lt r`$. Here $`r`$ is a displacement radius.

## A univariate supporting inequality

For a fixed pair put $`s=x_i\cdot x_j`$, $`u=\sqrt{2-2s}`$, $`v=|y_i-y_j|`$,

```math
L=x_i\cdot d_j+x_j\cdot d_i,\qquad q=d_i\cdot d_j,\qquad z=L/u^2,\qquad w=q/u^2.
```

Then $`v^2/u^2=1-2(z+w)`$. The checks $`u^2\gt 0.38`$ and $`\sqrt2 r\lt 0.19`$ give $`|z|\lt 1/2`$. For $`h=(1+z)/u`$, the inequality $`1/v\ge (3h-v^2 h^3)/2`$ follows by factoring $`(vh-1)^2(vh+2)`$. Expanding gives

```math
\frac{u}{v}\ge 1+z+w+\frac32z^2+3zw+\frac52z^3+z^4+(3+z)z^2w.
```

The last two terms are at least $`-49w^2/16`$ by completing a square. Since $`\sum_{i\lt j}q^2\le D^2/2`$, their total energy cost is at most $`49 b D^2/32`$, where $`b\ge\max u^{-5}`$.

In the first use of this comparison $`X=P`$, so $`Y\in\mathcal D`$ suffices for the displacement bound. In the uniqueness step the displacement will already be known to be much smaller than $`r`$.

<!-- NEW_PAGE -->

# 16. Controlling the cubic term

In this section the letter $`U`$ denotes a linear map. The energy threshold will no longer be needed. The numerical parameters are

```math
 k=8,\qquad \mu=0.0115,\qquad \ell=-2,\qquad \sigma=26.2.
```


Let $`U`$ act by $`(Ud)_i=x_i\cdot d_i`$, $`J=I-U^TU`$ and $`Wd=\sum_i x_i\times d_i`$. Define the symmetric matrix $`A`$ by

```math
 d^T A d=\sum_{i<j}\left[ u^{-3}\left(q-\tfrac{s}{2}(D_i+D_j)\right)+\tfrac32 u^{-5} L^2\right].
```

The spherical gradient is $`G_i=\sum_{j\ne i}u_{ij}^{-3}(x_j-s_{ij}x_i)`$. Using $`Ud=-D_\bullet/2`$, where $`D_\bullet=(D_i)_i`$, gives exactly

```math
\sum_{i<j} u^{-3}(L+q)+\tfrac32\sum_{i<j}u^{-5}L^2=G\cdot d+d^T A d.
```

Split $`d=Jd-U^TD_\bullet/2`$. The cross term in $`d^TAd`$ is cubic and its radial term is $`D_\bullet^TUAU^TD_\bullet/4`$. The checker uses $`UAU^T\succ\ell I`$ and

```math
 B=JAJ+kU^TU+10W^TW-\mu I\succ0,\qquad k>\ell .
```

Define the symmetric tensor $`C`$ by its cubic polynomial

```math
 C[d,d,d]=\sum_{i<j}\big(3u^{-5}Lq+\tfrac52u^{-7}L^3\big)-D_\bullet^T UAJd.
```

As $`Wd=0`$ we obtain

```math
 E(Y)-E(X)\ge G\cdot d + d^TBd + C[d,d,d] + (\mu-KD)D,
 \qquad K=(k-\ell)/4+49b/32 .
```


Write $`C_i`$ for the matrix slices of $`C`$, indexed by scalar coordinates. The checker verifies

```math
 S_{ij}'=\operatorname{tr}(B^{-1} C_i B^{-1} C_j),\qquad S'\prec\sigma^2 I.
```

The squared Frobenius norm of $`B^{-1/2}(\sum d_i C_i) B^{-1/2}`$ is $`d^TS'd`$ with $`i`$ here ranging over scalar coordinates. The operator norm is at most the Frobenius norm, whence $`|C[d,d,d]|\le\sigma\sqrt D\,d^TBd`$. The final tests are $`\sigma r\lt 1`$ and $`\mu-Kr^2\gt 10^{-6}`$. In particular

```math
 E(Y)-E(X)\ge -\|G\|\sqrt D+10^{-6}D \qquad(\sqrt D\le r).
```


All these inequalities are uniform for the stated coordinate intervals. The absolute cubic estimate retains the metric of $`B`$ in the two contracted variables. This is what allows the comparison to remain positive at the required displacement radius.

<!-- NEW_PAGE -->

# 17. Identification of the minimum

## Uniqueness

Take a minimizer on the compact set $`\mathcal D`$, assigning infinite energy to collisions. The normalized reference is admissible and its gradient has norm below $`10^{-105}`$. The comparison with $`X=P`$ forces every such minimizer to lie within $`10^{-99}`$ of $`P`$ after alignment. Its energy is at least $`E(P)-10^{-210}/(4\cdot10^{-6})`$. The checker encloses even $`[E(P)-10^{-200},E(P)]`$ strictly within the printed decimal interval. The Gram change is at most $`2\sqrt{\binom n2}\,10^{-99}`$, so the minimum is interior and the spherical gradient there vanishes. Aligning another minimizing tuple to this one gives displacement at most $`2\cdot10^{-99}`$ by the triangle inequality. Applying the same comparison at the first minimizer gives congruence. This reasoning uses only differences from a verified base, without assuming that Newton iteration converged.

By §14 any global minimizer admits a labelling in $`\mathcal D`$. Consequently $`X_*`$, the minimum just obtained there, is global and unique up to simultaneous orthogonal transformations and relabelling.

## Exact symmetry

The normalized table has all products separated from $`0.37`$ by more than $`10^{-12}`$. Its graph has 48 edges and degree counts $`(n_4,n_5,n_6)=(2,8,8)`$, unchanged at $`X_*`$. The program `study/graph.py` enumerates permutations preserving this adjacency matrix by refining vertex colors with the multiset of neighbor and nonneighbor colors. Any compatible bijection respects this refinement. Trying every image in one color class therefore covers every bijection. Each leaf checks the full matrix.

There are 16 such permutations and each changes every product at $`P`$ by less than $`10^{-80}`$. Each permuted $`X_*`$ is therefore in $`\mathcal D`$ with the same energy. Uniqueness realizes it by an orthogonal map. The spanning condition $`X_*^T X_*\succ (11/2)I`$ makes that map unique. Every symmetry preserves the graph, so the group has exactly 16 elements.

In the zero-based labelling the poles are $`1,16`$ and the rings in order are

```math
 (12,6,0,17),\quad(14,15,3,13),\quad(7,4,11,8),\quad(9,10,5,2).
```

The checked generators shift each ring one place, reverse the azimuth, and exchange poles while reversing ring order with an azimuthal half-step. These are permutation statements. An orthogonal element of order four fixing the two distinct pole vectors must rotate by a quarter turn about their common axis, so the poles are antipodal. Choose its positive direction and the first upper vertex at longitude zero. The reversing element fixes the poles and that vertex, hence is the reflection in their plane. On each ring its fixed or exchanged indices force the phase modulo $`\pi`$. The reference products agree within $`10^{-13}`$ with the phase pattern $`0,\pi/4,0,\pi/4`$ at the heights on the first page rounded to 14 places. Products with the first upper vertex distinguish the two phase choices. The pole exchange forces opposite heights. These generators describe $`D_{4d}`$.

The products of pole 1 with vertices 12 and 14 give $`A,B`$. The strict enclosures in the replay allow for the displacement from $`P`$.

## Convex hull

The check in `N18/proof/front.py` also bounds every contact product strictly between $`0.4558`$ and $`0.6752`$, and every noncontact product below $`0.2035`$. For a contact $`ij`$, the linear functional with vector $`x_i+x_j`$ takes the value $`1+t_{ij}\gt 1.4558`$ on the endpoints and at most $`2(0.6752)`$ on every other vertex. It exposes the segment as an edge. All 18 points are extreme by strict convexity of the unit ball. The configuration spans three dimensions and has antipodal poles, so its affine hull is three-dimensional. Its 48 exposed edges attain the planar maximum. Euler's identity gives 32 faces, all triangles. This proves the theorem.

<!-- NEW_PAGE -->

# 18. An intrinsic specification in two variables

For prescribed heights $`a,b`$ let $`\mathcal E(a,b)`$ be the energy of the two poles and the squares on the first page. The following gives an alternative specification independent of the large table of reference coordinates.

```math
 \nabla\mathcal E(A,B)=0,\qquad
 (A,B)\in[0.675,0.676]\times[0.203,0.204].
```

**There is precisely one solution in this rectangle.** The minimizer of §17 solves the equations by stationarity. We give an independent small verification of the root, including the numerical enclosures.

Write each latitude and longitude as $`z_i,k_i\pi/4`$ and $`r_i=\sqrt{1-z_i^2}`$. The products and Hessian contributions are

```math
 \begin{aligned}
 t_{ij}&=z_i z_j+r_i r_j\cos((k_i-k_j)\pi/4),\\[2pt]
 \nabla^2 f(t_{ij})&=3 f(t_{ij})^5\nabla t_{ij}\nabla t_{ij}^T+f(t_{ij})^3\nabla^2 t_{ij}.
 \end{aligned}
```

The pole coordinates are constant. On the four rings $`r'(z)=-z/r`$ and $`r''(z)=-1/r^3`$. Summing over the 153 pairs, `N18/proof/rings.py` proves $`H=\nabla^2\mathcal E\succ I`$ on the whole rectangle by testing two principal minors. Hence $`\mathcal E`$ is strictly convex there.

## Enclosures

The following three numbers have been truncated down. The heights have nine groups of ten decimal digits. The minimum energy has ten groups of ten. Spaces separate groups.

~~~
A =   0.6751471684 5029962484 9663852419 6700191588 9084610756
        8140591326 6864667573 5583623115 4481285087
B =   0.2034104243 4316499595 4981158919 7545981299 7894601398
        8007288443 3375013381 5847215759 7407654700
E = 120.0844674474 9231864308 7986380226 0987762809 3418737290
        4043449409 9583336579 3260922595 0553234612 6945306232
~~~

Let $`m`$ be the vector of the two printed heights plus $`r=10^{-90}/2`$ in each coordinate. On the closed square $`\|x-m\|_\infty\le r`$, put

```math
 R=\frac1{6647}\begin{pmatrix}48&-29\\-29&156\end{pmatrix},
 \qquad T(x)=x-R\nabla\mathcal E(x).
```

The interval check gives $`\|R\nabla\mathcal E(m)\|_\infty\lt 0.845r`$ and $`\|I-RH(x)\|_\infty\lt 0.012`$ in maximum row-sum norm. Thus $`T`$ contracts the closed square into its interior. Since $`R`$ is invertible, its unique fixed point is the required critical point. Finally $`H\succ I`$ gives

```math
 \mathcal E(m)-\tfrac12\|\nabla\mathcal E(m)\|^2
 \le \mathcal E(A,B)\le \mathcal E(m).
```

The loss is less than $`10^{-170}`$. Both endpoints are strictly within the indicated energy interval of width $`10^{-100}`$.

<!-- NEW_PAGE -->

# Verification guide

The mathematical argument uses the following finite statements. The top-level command in `VERIFY.md` checks all of them. The program names are relative to the extracted proof package.

| Step | Check | Main source |
|:---|:---|:---|
| §§1–2 | Upper bound and pair separation | `separation/check.py` |
| §§3–5 | Marked and unmarked inequalities | `threepoint/replay.py` |
| §§6–7 | Mixed crossing | `cross/verify.py` |
| §§7–8 | Degree and count restrictions | `N18/proof/front.py` |
| §9 | Four corner bounds | `geometry/gram.py` |
| §10 | Triangulations and deletions | `N18/maps/run.sh` |
| §11 | Nine pair-count tables | `N18/proof/histograms.sh` |
| §12 | Rank and whole-graph tests | `N18/innerwork/replay.sh` |
| §13 | First subdivision | `N18/proof/streams.py` |
| §13 | Fifty larger trees | `N18/alternatives/replay.py` |
| §§13–14 | Two ordered boxes | `N18/bridge/flip.py` |
| §14 | Three full boxes | `N18/typed/verify.py` |
| §14 | Joint penalty | `N18/bridge/deletion.py` |
| §14 | Final partition | `N18/proof/ledger.py` |
| §§15–17 | Local and permutation tests | `study/local.py`, `study/graph.py` |
| §18 | Independent height calculation | `N18/proof/rings.py` |

## Arithmetic and scope

Numerical eigensolvers, optimization and symmetry reduction propose factors. Acceptance uses the reconstructed rational or integer inequalities and interval enclosures. The compact replay rebuilds large factor streams and checks their uncompressed digests. The alternate replay reads those streams from the retained archive. Both run the arithmetic tests and use numerical proposals in the spectral stage. The full archive option instead checks stored Legendre factors for the entire first pass as well. A reconstruction mismatch or an unsuccessful inequality stops verification.

This is a computer-assisted mathematical proof with an executable verification package. It depends on the stated mathematics and the implementation of the arithmetic and enumeration. It has not been independently peer reviewed or checked in a proof assistant.

## Sources and acknowledgments

The method builds on Lukas Liehr’s [15-point proof](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69) and [16-point proof](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be). The underlying three-point positivity is related to Henry Cohn and Jeechul Woo, [Three-point bounds for energy minimization](https://arxiv.org/abs/1103.0485). The exact revisions, borrowed components and new verifiers are identified in `SOURCES.md`.
