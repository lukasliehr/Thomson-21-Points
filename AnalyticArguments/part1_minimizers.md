# Part 1. Properties of global minimizers

This part derives necessary conditions for a global minimizer of the energy. The main result is step 1.9: the points of a minimizer are the vertices of a 4-connected triangulation of the sphere, the *completion*, which contains the contact graph up to a few prescribed changes. Part 2 enumerates these triangulations.

The programs and certificates are in [Certificates/part1_minimizers](../Certificates/part1_minimizers).

| Step | Statement | Section |
|---|---|---|
| 1.1 | The energy of the trial configuration $P$ is below $U=167.6416224$ | 1 |
| 1.2 | $t_{ij}\lt.7915$ for all pairs. Two points without a common contact have $t_{ij}\notin[.11,.60]$ | 3 |
| 1.3 | No three points have products $\ge.786$, $\ge.779$, $\ge.44$ | 4 |
| 1.4 | No point lies on a contact arc or in a contact triangle of others. Crossing contacts form a contact 4-clique. There is no contact 5-clique | 5 |
| 1.5 | All contact degrees lie between 4 and 7. With $m$ contacts, $T_3$ contact triangles and $n_k$ points of degree $k$: $H:=T_3-2m+76\le1$, $m\ge50$, $n_4+n_7\le8$ | 6 |
| 1.6 | The plane map $R$, which arises by deleting both diagonals of every contact 4-clique | 7 |
| 1.7 | With $q$ contact 4-cliques: $m-2q\ge50$, $H+q\le5$, $m-3q\ge47$ | 6 |
| 1.8 | Every unit vector $y$ has $\max_iy\cdot x_i\gt.806$. No point has nine products $\ge.299$. $`\sum_{j\ne i}(t_{ij}-.675)_+\lt.255`$ for every $i$ | 8 |
| 1.9 | The completion $T$ of $R$ | 9 |
| 1.10 | Bounds for the products of pairs that are no edges of $T$ | 10 |
| 1.11 | Two inequalities for the two faces at an edge of $T$ | 11 |

**Setting.** $x_1,\dots,x_{21}$ is a global minimizer. It exists, because the energy is continuous on the compact set of all 21-tuples with values in $(0,\infty]$. Its points are distinct, and $E\le E(P)\lt U$. Put $t_{ij}=x_i\cdot x_j$ and $f(t)=(2-2t)^{-1/2}$. Then $f'=f^3$. The derivative of $E$ with respect to $x_i$ along the sphere vanishes:

```math
\sum_{j\ne i}f'(t_{ij})(x_j-t_{ij}x_i)=0\qquad(1\le i\le21).\tag{1}
```

All statements of this part hold for every configuration of 21 distinct points with (1) and $E\le U$. Two points are *in contact* if $t_{ij}\ge a:=.44$, and $G$ is the graph of the contacts. We write $b=.7915$ and $h=.806$. Decimal constants are exact rational numbers. The programs of this part use the slightly larger number $167.64162241$ in place of $U$.

## 1. The trial configuration

$P$ is the table [reference.txt](../Certificates/minimizer/reference.txt) of integers with normalized rows. [energy_bound.py](../Certificates/part1_minimizers/energy_bound.py) bounds $E(P)$ from above with integer square roots: $E(P)\lt167.6416224$.

## 2. Tools

*Programs: [marked_pair.py](../Certificates/part1_minimizers/marked_pair.py) for the inequalities with two marked points, [triple_sums.py](../Certificates/part1_minimizers/triple_sums.py) for the sums over triples, [bernstein.cpp](../Certificates/part1_minimizers/bernstein.cpp) for the subdivision.*

**Legendre polynomials.** Let $P_l$ be the Legendre polynomial with $P_l(1)=1$. By the addition formula of the spherical harmonics the matrix $`(P_l(t_{ij}))_{ij}`$ is positive semidefinite. So for every positive semidefinite matrix $Z$

```math
\mathrm{tr}\,Z+2\sum_{i\lt j}Z_{ij}P_l(t_{ij})\ge0.\tag{2}
```

If the points are divided into classes, $Z$ may depend on the classes only.

**Rooted forms.** Fix a point $x_i$, the root, and identify its tangent plane with $\mathbb C$. Let $\zeta(j)$ be the complex coordinate of the projection of $x_j$. For real vectors $\phi(j)$ of functions of $t_{ij}$, a positive semidefinite matrix $F$ and $k\ge0$

```math
S^*FS\ge0,\qquad S=\sum_{j\ne i}\zeta(j)^k\phi(j).\tag{3}
```

With $u=t_{ij}$, $v=t_{il}$, $w=t_{jl}$ the real part of $\overline{\zeta(j)}^k\zeta(l)^k$ is $Q_k(u,v,w)$, where

```math
Q_0=1,\quad Q_1=w-uv,\quad Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1},
```

and $|\zeta(j)|^{2k}=(1-u^2)^k$. So (3) is a sum of polynomials in the products of pairs and triples if $\phi$ is polynomial. The root need not be a point of the configuration.

**Forces.** The product of (1) with $\sum_jg(t_{ij})x_j$ gives an identity for every function $g$. A pair contributes $(1-u^2)f'(u)g(u)=\frac12(1+u)f(u)g(u)$ at each of its ends, and a triple contributes $(w-uv)(f'(u)g(v)+f'(v)g(u))$ at each of its points. The function may depend on the classes of the two points.

**Checking polynomial inequalities.** The products $u,v,w$ of three unit vectors satisfy

```math
D(u,v,w)=1+2uvw-u^2-v^2-w^2\ge0.
```

To prove $p\ge0$ on the part of a box where $D\ge0$, the programs write $p$ and $D$ in the Bernstein basis, round the coefficients of $p$ down and those of $D$ up to integers, and look for a rational number $c\ge0$ such that all coefficients of $p-cD$ are nonnegative. Otherwise the box is halved. The midpoints are rounded in the same directions. If a number $\varepsilon$ instead of 0 is allowed, the program increases it until every box passes, and $p\ge-\varepsilon$ is proved. In inequalities with $f$ or $f'$ a chord $r=\sqrt{2-2t}$ is the variable, or $f$ and $f'$ are replaced by polynomials whose errors are verified in the same way.

## 3. Separation (step 1.2)

*Program: [separation.py](../Certificates/part1_minimizers/separation.py). Certificates: `separation.json`, `gap_60.json`.*

**First bound.** Let $g=\sum_lh_lP_l$ with $h_l\ge0$ for $l\ge1$, $g\le f$ on $[-1,1)$ and $g+\epsilon\le f$ on $[.88,1)$ with $\epsilon\gt0$. By (2) $\sum_{i\lt j}g(t_{ij})\ge210h_0-\frac{21}2\sum_{l\ge1}h_l$. If one product is at least $.88$, the energy is larger by $\epsilon$, and the certificate gives a contradiction to $E\le U$.

**Two marked points.** Let $X,Y$ be two points with product $t$, and let $z$ run through the other $M=19$ points, $u=X\cdot z$, $v=Y\cdot z$. The equations (1) at $X$ and $Y$, multiplied by $Y$ and $X$, give

```math
(1+t)f(t)+\sum_zR_z=0,\qquad R_z=(v-tu)f'(u)+(u-tv)f'(v).
```

Let $g\le f$ be as above. Put $p=(1+t)/2$, $q=(1-t)/2$ and let $\alpha=(u+v)/(2\sqrt p)$, $\beta=(u-v)/(2\sqrt q)$, $\gamma$ be the coordinates of $z$ in the frame along $X+Y$, $X-Y$ and their normal. The functions

```math
\psi_{lk}=P_l^{(k)}(\alpha)\,\mathrm{Re}(\beta+i\gamma)^k,\qquad n_{lk}=\frac{(l+k)!}{(1+\mathbf 1_{k\gt0})(l-k)!}
```

appear in the addition formula $P_l(z\cdot z')=\sum_k\psi_{lk}(z)\psi_{lk}(z')/n_{lk}+\dots$ with further nonnegative squares. For real numbers $w_{lk}$ (even $k$, $h_l\gt0$) completing the squares gives

```math
\sum_{z\lt z'}g(z\cdot z')\ \ge\ \tbinom M2h_0-\tfrac M2\sum_{l\ge1}h_l+\sum_zL_z-C,
```

```math
L_z=\sum w_{lk}\,p^{l/2}q^{k/2}\psi_{lk}(z),\qquad C=\sum\frac{w_{lk}^2\,p^lq^kn_{lk}}{2h_l}.
```

So for every $c\ge-\frac12$ the mean over the 19 points $z$ of

```math
(1+c(1+t))f(t)+\tbinom M2h_0-\tfrac M2\sum_{l\ge1}h_l-C-U+M\bigl(f(u)+f(v)+L_z+cR_z\bigr)
```

is at most $E-U\le0$. The program replaces $f(t)$ by its cubic Taylor polynomial at the left end of an interval, which is a lower bound because all derivatives of $f$ are positive, multiplies by $r^3s^3$ with the chords $r,s$ of $u,v$, and proves that the expression is positive on a box. Boxes with $(u\pm v)^2\gt2\pm2t$ are impossible. In an interval of $t$ two certificates are combined with weights that are linear in $t$. Then no pair has its product in this interval.

*Results.* Successive intervals give the upper bounds $.84$, $.82$, $.81$, $.805$, $.8$, $.795$, $.792$ and $.7915$ for all products. Each step uses the previous bound for $u$ and $v$. If $X$ and $Y$ have no common contact, one may assume $u\le.44$ for each $z$ by symmetry, and the same test excludes $t\in[.11,.60]$.

## 4. A forbidden triple (step 1.3)

*Program: [forbidden_triple.py](../Certificates/part1_minimizers/forbidden_triple.py). Certificates: `triple_786.json`, `triple_7915.json`.*

**Lemma.** No three points $X,Y,z_0$ satisfy $X\cdot Y\ge.786$, $X\cdot z_0\ge.779$ and $Y\cdot z_0\ge.44$.

*Proof.* The method is that of Section 3 with separate multipliers $c,e\ge0$ for the forces at $X$ and $Y$ and with even and odd $k$. A weight $w_{lk}$ multiplies the function $\psi_{lk}$ by $p^{(l-(k\bmod2))/2}q^{k/2}$, and its cost is $`w_{lk}^2n_{lk}\,p^{l-(k\bmod2)}q^k/(2h_l)`$. With the total cost $C$ put

```math
\begin{aligned}A(t)&=\Bigl(1+\frac{(c+e)(1+t)}2\Bigr)f(t)+171h_0-\frac{19}2\sum_{l\ge1}h_l-U-C,\\F(z)&=f(u)+f(v)+L_z+c(v-tu)f'(u)+e(u-tv)f'(v).\end{aligned}
```

Then $A(t)+\sum_zF(z)\le E-U\le0$. The program shows for a number $\eta$ that $A(t)+\eta+18F(z)\gt0$ for all $z$ and $F(z)-\eta\gt0$ if $u\ge.779$ and $v\ge.44$. The mean of the first inequality over the 18 points $z\ne z_0$ and the second one for $z_0$ give $A+\sum F\gt0$, a contradiction. Two certificates for $t=.786$ and $t=.7915$ are combined linearly in $t$, with their numbers $\eta$. $\blacksquare$

## 5. Arcs of contacts (step 1.4)

*Program: [crossings.py](../Certificates/part1_minimizers/crossings.py), integers.*

Draw every contact as the shorter great-circle arc between its points.

**No point on an arc or in a triangle.** A point on the arc between two points in contact, or in the closed spherical triangle of three points in contact, is the normalization of a convex combination $y$ of these points. If $x_l$ is such a point and not one of them, its product with $y$ is $\lVert y\rVert\ge\sqrt{(1+2a)/3}\gt b$. But this product is a convex combination of numbers below $b$. So arcs with a common end point do not overlap, and contact triangles contain no other point.

**Crossings.** If two contact arcs $02$ and $13$ cross, the four points are pairwise in contact.

*Proof.* Suppose the side $01$ is missing, so $t_{01}\lt a$. Put $u=t_{03}$, $v=t_{12}$, $w=t_{23}$. The Gram matrix of $x_0,-x_1,x_2,-x_3$ has a nonzero kernel vector with nonnegative entries, because the positive cones over the two arcs meet. Its entries are at least those of

```math
A(u,v,w)=\begin{pmatrix}1&-a&a&-u\\-a&1&-v&a\\a&-v&1&-w\\-u&a&-w&1\end{pmatrix}.
```

If $A(u,v,w)$ were positive definite, this would be impossible. $A$ is decreasing in $u,v,w$, and it is positive definite for $(u,v,w)=(t_0,t_0,t_0)$, $(b,b,s_0)$ and $(s_0,s_0,b)$ with $t_0=.786$ and $s_0=.779$. So the largest of $u,v,w$ is above $t_0$, and $w$ and one of $u,v$ are above $s_0$. In each case the largest of the three belongs to a side that has a common point with another side above $s_0$. The third pair of these three points is a diagonal and has a product $\ge a$. This contradicts Section 4.

**Five points.** *There are no five points pairwise in contact.* By Section 4 the pairs above $t_0$ form a matching, and a pair with a common point with one of them is below $s_0$. For each of the three possible sizes of the matching this gives an interval for each of the ten products. For the Gram matrix $B$ let $L_B(u\wedge v)=Bu\wedge v+u\wedge Bv$ on the exterior square of $\mathbb R^5$. The program proves that $L_B$ is positive definite at the $3\cdot2^{10}$ corners of the intervals. $L_B$ is affine in the products, so it is positive definite everywhere. But $B$ has rank at most 3, so it has two independent kernel vectors, and their wedge product is in the kernel of $L_B$.

**Consequences.**

* *Two common contacts of the ends of a contact edge on the same side of the edge are in contact.* Project centrally from one end. Of two triangles on the same side of their common base either one contains the third point of the other, or two sides cross. The first is impossible, and in the second case the crossing gives the contact.
* *A contact 4-clique is a convex quadrilateral without other points, with its two diagonals crossing.*
* *Two different contact 4-cliques have no common triangle.* Otherwise each of the two extra points lies beyond exactly one side of the triangle. Beyond a side chosen by neither, both extra points lie on the same side of that edge and are in contact. This gives a 5-clique.
* *The two points of a diagonal of a 4-clique have exactly two common contacts.* A third one would be in contact with one of the two other corners, and there would be two 4-cliques with a common triangle.
* So a diagonal of a 4-clique crosses only the other diagonal, and the sides of 4-cliques are not crossed.

## 6. Counting triples (steps 1.5 and 1.7)

*Program: [counts.py](../Certificates/part1_minimizers/counts.py). Certificates: `degree_3`, `degree_8`, `H440`, `m440`, `v440`, `m2q`, `Hq`, `m3q`.*

All bounds of this section have the same form. Start from $E=\sum f(t_{ij})$, subtract the nonnegative quantities (2) and (3), and add the force identities. Distribute the contribution of every pair over the triples that contain it, 19 triples for each pair. Then the energy is bounded below by the sum over all 1,330 triples of a function of the three products, plus a constant. The functions depend on the class of the triple. For each class the program proves a lower bound on all possible products.

**Degrees.** *Every point has between 4 and 7 contacts.* To exclude the degree $\le3$ take a point $x_0$ and a set $A$ of three points that contains all its contacts. The products of $x_0$ with the other 17 points are at most $a$. To exclude the degree $\ge8$ take eight contacts as $A$. Here the program uses the threshold $.43$ instead of $a$. This is a stronger statement. The triples with $x_0$ and two, one or no points of $A$, and the triples without $x_0$, are four classes with the multiplicities $\binom d2$, $d(20-d)$, $\binom{20-d}2$ and $1140$, where $d=|A|$. The lower bounds for $E$ are above $167.6424$ and $167.6570$.

**One class of points.** The functions $\phi$ and $g$ of Section 2 may be different for contacts and other pairs. A triple with $j$ contacts gets the additional term

```math
\frac{\alpha j}{19}+\beta\mathbf 1_{j=3}+\gamma\tbinom j2+\frac\delta{1330}.
```

Every contact lies in 19 triples, and two contacts with a common point determine a triple. With $W_2=\sum_i\binom{d_i}2$ the sum of these terms is $\alpha m+\beta T_3+\gamma W_2+\delta$. So lower bounds on the four classes $j=0,1,2,3$ give an inequality $\alpha m+\beta T_3+\gamma W_2\ge\text{const}$ for all configurations with $E\le U$. The numbers of triples in the classes are $1330-19m+W_2-T_3$, $19m-2W_2+3T_3$, $W_2-3T_3$ and $T_3$. So different losses in the classes also give an affine inequality. Put

```math
H=T_3-2m+76,\qquad V=\sum_i\binom{d_i}2-10m+315=\sum_i\frac{(d_i-5)(d_i-6)}2=n_4+n_7 .
```

* `H440` gives an affine inequality that is false for $H=2$ and all $0\le m\le210$, $0\le V\le2205$, and also for larger $H$. So $H\le1$.
* `m440` is false for $m\le49$, where $-22\le H\le1$ and $0\le V\le21$. So $m\ge50$.
* `v440` is false for $V\ge9$, where $50\le m\le73$ and $-70\le H\le1$. So $n_4+n_7\le8$.

**Triangles in 4-cliques.** Let $q$ be the number of contact 4-cliques. Each contains four contact triangles, and by Section 5 no triangle belongs to two of them. These $4q$ triangles form a fifth class with an additional term. Let $u,v$ be the products of the two diagonals of a 4-clique and $s_1,\dots,s_4$ those of its sides. With $p=.72$, $c=.1336$, $\lambda=.823$ and $g(s)=s-p+(s-p)^2/(4c)$

```math
\Gamma:=\sum_{i=1}^4g(s_i)-\lambda(u+v-2a)\ge0.\tag{4}
```

*Proof of (4).* At the crossing point convex combinations $y$ and $z$ of the two pairs, with weights $(1\pm A)/2$ and $(1\pm B)/2$, have the same direction. Put $X=A^2$, $Y=B^2$, $r=(1+u)/2$. Then $\lVert y\rVert^2=r+(1-r)X\ge p$, and the same for $z$. Since $y\cdot z=\lVert y\rVert\lVert z\rVert\le b$, both norms are at most $b/\sqrt p$. The end point with the larger weight in $y$ has the product $(r+(1-r)|A|)/\lVert y\rVert$ with the common direction, and by using $z$ this is at most $b/\sqrt p$. It is increasing in $r$ and in $|A|$. With $t=.307$ the inequality $p(p+(1-p)t)^2\gt b^2(p+(1-p)t^2)$ shows $|A|,|B|\lt t$.

Put $L=X+Y+XY$. For $u=v=a$ one has $\lVert y\rVert\lVert z\rVert\ge p+cL$: the difference of the squares is $`[p(1-p)-2cp](X+Y)+[(1-p)^2-2cp]XY-c^2L^2`$, and $XY\le t^2(X+Y)/2$, $L^2\le2t^2(1+t^2/2)^2(X+Y)$. If $u$ increases, the derivative of $4\lVert y\rVert\lVert z\rVert$ is $(1-X)\lVert z\rVert/\lVert y\rVert\ge(1-t^2)p/b\ge\lambda$. So $4y\cdot z\ge4p+4cL+\lambda(u+v-2a)$. On the other hand $4y\cdot z=\sum(1\pm A)(1\pm B)s_i$. The deviations of the four weights from 1 have the sum 0 and the sum of squares $4L$. By Cauchy–Schwarz $4y\cdot z\le\sum s_i+4cL+\sum(s_i-p)^2/(4c)$. The two estimates give (4). $\blacksquare$

A triangle of a 4-clique contains one diagonal with product $x$ and two sides with products $y,z$. Its additional term is $-D_0-\mu(g(y)+g(z)-\lambda(x-a))$ with $\mu\ge0$ and $D_0\gt0$. Every side and every diagonal lies in exactly two of the four triangles, so the sum over a 4-clique is $-4D_0-2\mu\Gamma$. In the resulting inequality $q$ appears with the coefficient $4(L_4-L_3-D_0)$, where $L_3,L_4$ are the losses of ordinary and marked triangles. The three certificates give, with rounded coefficients,

```math
.5m-q\gt24.574,\qquad.000781m-H+.000196V-.999414q\ge-5.5483,\qquad.333751m-.000312H+.000105V-q\ge15.3843 .
```

With $50\le m\le73$, $H\in\lbrace0,1\rbrace$ and $0\le V\le8$ they imply $m-2q\ge50$, $H+q\le5$ and $m-3q\ge47$. Here $H\ge0$ comes from Section 7.

## 7. The plane map $R$ (step 1.6)

In this section and in Section 10 the letters $U$ and $V$ denote points of the configuration.

Delete both diagonals of every contact 4-clique. Let $R$ be the remaining graph, drawn with the arcs of its edges. By Section 5 it is a plane graph. The face that arises from a 4-clique is called *marked*.

**Statement.** $R$ is a simple 3-connected plane map with degrees from 3 to 7. All its triangles are faces. Its other faces are $57-m+2q-2H$ quadrilaterals, among them the $q$ marked ones, and $H\in\lbrace0,1\rbrace$ pentagons.

**Degrees.** The two deleted edges at a corner belong to different 4-cliques, and between deleted diagonals at a point there are sides that remain. So $d_R\ge d_G/2$. Equality with $d_R=2$, $d_G=4$ would need two 4-cliques with the same triangle on the point and its two neighbours. So $d_R\ge3$.

**Faces.** Every contact triangle that remains is a face by Section 5. Deleting two diagonals removes two edges and four triangles, so $H$ can be computed from $R$: it is the number of triangles minus twice the number of edges plus 76. Count the faces of every component of $R$ separately. Since all degrees are at least 3, every boundary walk has length at least 3, and a triangle is a face on exactly one side. The sum of Euler's formulas for the $c$ components gives

```math
H=8(c-1)+\sum_{|F|\ge4}(|F|-4).
```

Since $H\le1$, the graph is connected, and it has at most one pentagon and no larger face. Counting the edges gives the number of quadrilaterals. A repeated vertex on the walk of a face would divide it into two closed walks of length at least 3 each, which is impossible for lengths up to 5. So $R$ has no cut vertex.

**Angles.** Put $\beta=\arccos(a/(1+a))$. The angle at a point between two edges of $R$ is larger than $\beta/2$, and larger than $\beta$ if their other ends are not in contact. To see this, note that the cosine of the angle is $(t-uv)/\sqrt{(1-u^2)(1-v^2)}$ with $u,v\in[a,b]$ and $t\lt b$, or $t\lt a$. For $t=b$ and fixed $v$ the maximum over $u$ is attained at an end point, and the squares of the four corner values are below $(1+2a)/(2+2a)=\cos^2(\beta/2)$, which crossings.py checks. For $t=a$ the value is at most $a/(1+a)$ in the same way.

Let $U,V$ be two points that are not in contact and $x$ a common neighbour. The angles at $U$ and $V$ between the base $UV$ and $x$ have a sum of at most $2\beta$. For the proof let $s\lt a$ be the product of $U,V$ and $u,v\ge a$ those of $x$. The derivative of the sum with respect to $u$ has the numerator $s-uv-1+u^2\le-(1-u)(1+u-a)\lt0$, and the same holds for $v$. So the maximum is attained for $u=v=a$, where both cosines are at least $a/(1+a)$. The point $(a,a)$ is feasible because $2a\le\lVert U+V\rVert$.

**3-connectivity.** Consider the common neighbours of two points $U,V$ in $R$, where $U,V$ are not in contact. In the central projection from the direction of $U+V$ the paths $UxV$ on the same side of the base $UV$ are nested. So the same outermost point has the largest angle at $U$ and at $V$, and the angles that the common neighbours occupy at $U$ and at $V$ have a sum of at most $4\beta$. Two of these common neighbours are not the ends of a deleted diagonal, because its common contacts would be $U$ and $V$, and $UV$ would be the other diagonal. It follows:

* three common neighbours cannot be pairwise nonadjacent in $R$, since both $U$ and $V$ would see two gaps larger than $\beta$,
* four common neighbours cannot induce a disconnected graph, since both points would see one gap larger than $\beta$ and two larger than $\beta/2$.

Suppose now that deleting $U,V$ disconnects $R$. Every component is adjacent to both points, and its edges at each of them are consecutive. Between two consecutive components lies a face that consists of two paths from $U$ to $V$, each of length at least 2. By the lengths of the faces all these paths have length 2, except possibly one of length 3. If $UV$ is an edge of $R$, treat it as a component of its own. Then there is a face between two other components with a boundary path $UxV$ of length 2. The triangle $UxV$ is a face as well. The two faces contain all edges at $x$, so $x$ would have degree 2 in $R$. If $UV$ is no edge, there are at least three common neighbours. A component with two boundary paths of length 2 has two different middle points, otherwise there would be a cut vertex or a point of degree 2. So $UV$ is not a deleted diagonal, whose ends have only two common contacts. The second item above excludes four common neighbours in different components. It remains that two points $y,z$ bound one component and a single common neighbour bounds the other one. By the first item $yz$ is an edge. Then $Uyz$ and $Vyz$ are facial triangles, and together with the face between the components they contain all edges at $y$. This face is not marked, because its opposite corners $U,V$ are not in contact. So $y$ has the degree 3 in $G$, a contradiction. $\blacksquare$

## 8. Caps and crowding (step 1.8)

*Program: [caps.py](../Certificates/part1_minimizers/caps.py). Certificates: `cap.json`, `crowding.json`, `degree_9.json`.*

**Empty caps.** Every unit vector $y$ has a product $y\cdot x_i\gt h=.806$.

*Proof.* Suppose all products $u_i=y\cdot x_i$ are at most $h$. Take $y$ as root in (3), a polynomial $\ell$, and multiply (1) at $x_i$ by $\ell(u_i)y$. The program proves

```math
f(t)-f'(t)\bigl(\ell(u)(v-tu)+\ell(v)(u-tv)\bigr)-R_{21}(u,v,t)\ge\frac{167.642}{210}
```

for $u,v\le h$, $t\le.795$ and $D\ge0$. Here, for $m$ points outside the root,

```math
R_m=2K(u,v,t)+\frac{K(u,u,1)+K(v,v,1)}{m-1}+2\sum_lz_l\Bigl(P_l(t)+\frac1{m-1}\Bigr),\qquad K=\sum_kQ_k(u,v,t)\,B_k(u)^TF_kF_k^TB_k(v),
```

with $z_l\ge0$ and vectors $B_k$ of Chebyshev polynomials. The sum of $R_m$ over all pairs is nonnegative by (2) and (3). The sum over all 210 pairs gives $E\ge167.642$.

**Crowding.** For every $i$ one has $`\sum_{j\ne i}(t_{ij}-.675)_+\lt.255`$.

*Proof.* Now $y=x_i$ is a point of the configuration, and $u_j=t_{ij}\le.795$. With $g(u)=f(u)(1-\ell(u)(1+u)/2)$, $`d(u)=(u-.675)_+`$ and a number $\mu\ge0$ the program proves

```math
f(t)-f'(t)\bigl(\ell(u)(v-tu)+\ell(v)(u-tv)\bigr)-R_{20}+\frac{g(u)+g(v)-\mu(d(u)+d(v))}{19}\ge\frac{167.642-.255\mu}{190}.
```

The sum over the 190 pairs of other points gives $E-\mu\sum d(u_j)\ge167.642-.255\mu$.

**Nine products.** No point has nine products $\ge.299$ with other points. This is the argument for the degrees in Section 6 with the threshold $.299$ and $d=9$.

## 9. The completion (step 1.9)

*The constants are checked by [completion.py](../Certificates/part1_minimizers/completion.py).*

**Theorem.** There is a 4-connected triangulation $T\supseteq R$ of the sphere on the same points, whose edges are drawn as shorter great-circle arcs, with the following properties.

1. All degrees lie between 4 and 8. All edges have products above $.299272=2h^2-1$.
2. In a marked quadrilateral $T$ contains the diagonal with the larger product, in case of equality one of them. It is called *retained*, the other one *omitted*. All other edges of $T$ that are not in $R$ have products in $(.299272,.44)$. They are called *weak*.
3. Let $W$ be the number of weak edges and $M=q$ the number of marked quadrilaterals. Then $W+M\le7$, $W+2M\le10$ and $M\le5$. If $R$ has no pentagon, the added diagonals lie in disjoint pairs of faces of $T$. A pentagon contains two weak edges with a common face.
4. Let $F$ be a face of $T$ in an unmarked quadrilateral or pentagon of $R$. The plane through its three points has a unit normal whose product with these points is above $h$ and at least as large as its product with the other corners of the quadrilateral or pentagon.

So the contact graph $G$ arises from $T$ by deleting the weak edges and adding the omitted diagonals. The omitted diagonals are the only pairs that are contacts but no edges of $T$.

*Proof of 3.* $R$ has $m-2q$ edges, a triangulation has 57. So $W+M=57-(m-2q)\le7$ and $W+2M=57-(m-3q)\le10$ by step 1.7, and $M\le5-H$.

### 9.1 Holes

A *hole* is a quadrilateral or pentagon of $R$ that is not marked. Two corners that are not neighbours on its boundary are not in contact: an edge of $R$ between them would give a cut of two vertices, and a deleted diagonal would lie in another face with the same two corners, which also gives such a cut. For the same reason two holes do not have a common diagonal.

Every point $y$ of a closed hole has a product above $h$ with one of its corners.

*Proof.* Put $s=\sqrt{(1+a)/2}$. Suppose all products with the corners are at most $h$. Every point of a boundary arc has a product at least $s\gt h$ with the nearer end, so $y$ is an interior point. By Section 8 some point $p$ of the configuration has $p\cdot y\gt h$. It lies outside. The arc from $y$ to $p$ meets the boundary at a point $z$, the normalization of a convex combination of two neighbouring corners, of norm at least $s$. So $y\cdot z\le h/s$ and $p\cdot z\le.795/s$. But $\arccos(h/s)+\arccos(.795/s)\gt\arccos h$, because $(s^2-h^2)(s^2-.795^2)\gt h^2(.795-s^2)^2$. This contradicts the additivity of the distances on the arc.

### 9.2 Triangulation of a hole

The boundary of a hole has a length of at most $5\arccos a\lt2\pi$. Let $A,B$ divide it into two halves. For every point of the boundary the distances to $A$ and $B$ have a sum below $\pi$, so $A+B$ has positive products with the whole boundary. The hole lies on the small side, because the opposite direction is not covered by the corners. So the hole lies in an open hemisphere, and a central projection maps it to a simple polygon in the plane.

On a boundary arc $uv$ only $u$ or $v$ has the largest product among all corners. At the midpoint of the arc every other corner $w$ has $w\cdot u+w\cdot v\lt a+b\lt1+a$, because it is not in contact with at least one of them, and $1+a\le1+u\cdot v$. On each half compare with the nearer end.

Take a fine triangulation of the polygon and label each vertex with a corner of largest product. On a boundary arc only the labels of its ends occur. By compactness, if the mesh is fine enough, every triple of different labels that occurs on a small triangle is a triple of simultaneous maximizers at some point $w$ of the closed hole, with a common product $H_w\gt h$.

Suppose first that no four corners lie in a plane. Then each such triple spans a facet of the convex hull of the corners and the origin, with the normal $w$. The central projections of these facets have disjoint interiors. Take the facets that occur an odd number of times. Their boundary modulo 2 is the boundary of the polygon, because inner edges of the mesh cancel and triangles with a repeated label contribute nothing. So they fill the polygon, and they form a triangulation with property 4.

In general move the corners slightly on the sphere such that no four of them lie in a plane. The assumptions used above are strict, so they remain true, with an intermediate number slightly above $h$. A subsequence has the same triangulation and convergent normals. In the limit each triangle lies in a plane at a distance above $h$ from the origin, so its three points are not collinear, and its orientation is preserved. So the limits form a triangulation with property 4. The normals lie in the closed hole.

In particular, every added diagonal of a hole is an edge of a face with such a normal $w$, so its product is at least $2H_w^2-1\gt2h^2-1$. It is not a contact, so it is below $a$. A contact has a product $\ge a$.

A marked quadrilateral is convex and can be divided by each of its diagonals.

### 9.3 No separating triangles

By Section 8 (nine products) all degrees of $T$ are at most 8. Suppose a 3-cycle of $T$ has a point $p$ of the configuration inside its small triangle. Let $x$ be a corner, $u=p\cdot x\gt0$, and choose for each side of the cycle a unit vector $w$ with equal products $H_w$ with its two ends: the direction of the midpoint for a contact, so $H_w\ge s$, and the normal of property 4 for a weak edge, so $H_w\gt h$. Put $d_0=w\cdot p$.

*Claim.* The angle at $p$ between $x$ and $w$ has a cosine of at least

```math
C(u)=\begin{cases}\sqrt{(h^2-u^2)/(1-u^2)},&u\le h^2,\\h\sqrt{(1-u)/((1-h^2)(1+u))},&u\ge h^2.\end{cases}
```

The cosine is $(H_w-d_0u)/\sqrt{(1-d_0^2)(1-u^2)}$. If $d_0\le h$, it is at least its value with $H_w=h$, whose minimum over $d_0\le h$ is attained at $d_0=u/h$ or $d_0=h$ and is $C(u)$. If $h\lt d_0\le H_w$, replace $H_w$ by $d_0$ and then $d_0$ by $h$. If $d_0\gt H_w$, then

```math
H_w\ge.795\,d_0+\sqrt{s^2-.795^2}\sqrt{1-d_0^2}.\tag{5}
```

For a contact this follows from Cauchy–Schwarz in the plane of $w$ and $p$, since the products of $p$ with the two ends are below $.795$ and $H_w\ge s$. For a weak edge $p$ is not a corner of the hole, because it lies inside the triangle and property 4 gives $d_0\le H_w$ for corners. It lies outside the hole, and $w$ lies in it. The arc from $w$ to $p$ meets the boundary at a point $z$ with $p\cdot z\le.795/s$ and $H_w\ge s(w\cdot z)$. So the angle between $w$ and $z$ is at most $\arccos d_0-\arccos(.795/s)$, which gives (5). From (5)

```math
\frac{H_w-d_0u}{\sqrt{1-d_0^2}}\ge\sqrt{s^2-.795^2}+\frac{d_0}{\sqrt{1-d_0^2}}(.795-u)\ge\frac{h(1-u)}{\sqrt{1-h^2}},
```

because $s^2-.795^2\gt h^2(1-.795)^2/(1-h^2)$ and $d_0\gt h$. Division by $\sqrt{1-u^2}$ gives the second case of $C(u)$, which is at least the first one where both are defined. This proves the claim.

Let $u_1,u_2,u_3$ be the products of $p$ with the three corners and $\beta(u)=\arccos C(u)$. The three tangent directions at $p$ surround the origin with gaps below $\pi$. A gap is at most the sum of the two angles to the vector $w$ of the side, so $\sum\beta(u_i)\ge\pi$. The function $C$ is decreasing, and $C(.675)\gt1-2C(.795)^2=\cos(\pi-2\beta(.795))$. So all $u_i\gt.675$. On $[.675,.795]$ the second formula for $C$ is concave, since $C''=C(1-2u)/(1-u^2)^2$, and the values at the end points give $C(u)\gt\frac12+1.16(.76-u)$. The cosine is concave on $[0,\pi/2]$, so $\sum C(u_i)\le3\cos(\pi/3)=1.5$. It follows that $\sum u_i\gt2.28=3(.675)+.255$. This contradicts the crowding inequality.

So every 3-cycle of $T$ bounds a face. A triangulation of the sphere with at least six vertices and without separating triangles is 4-connected. In particular all degrees are at least 4. $\blacksquare$

## 10. Pairs that are no edges of $T$ (step 1.10)

*Programs: `power_sum.py`, `gap.py`, `transfer.py`, `isolated.py`, `span.py`. Certificates: `power_0.json`, `power_1.json`, `gap_020.json` to `gap_110.json`.*

**Statement.** Let $UV$ be no edge of $T$ and $t=U\cdot V$. Let $c$ be the number of common neighbours in $T$, $r$ the number of edges between them, and $i$ the number of common neighbours that are adjacent to no other one. $H$ is the number of pentagons of $R$. If it is not known, the weaker bound holds.

| Condition | $H=0$ | $H=1$ |
|---|---:|---:|
| $c=0$ | $t\lt.02$ | $t\lt.02$ |
| $i\ge1$, for example $c=1$ | $t\lt.388$ | $t\lt.398$ |
| $i\ge2$ | $t\lt.334$ | $t\lt.351$ |
| $i\ge3$ | $t\lt.306$ | $t\lt.325$ |
| $c\ge3$ | $t\lt.485$ | $t\lt.460$ |
| $c=4$ | $t\lt.400$ | $t\lt.380$ |
| $r\ge1$ | $t\gt-.696$ | $t\gt-.707$ |
| $2(c-1)-r\ge2$ | $t\gt-.730$ | $t\gt-.730$ |
| $2(c-1)-r\ge3$ | $t\gt-.454$ | $t\gt-.454$ |
| $2(c-1)-r\ge4$ | $t\gt.230$ | $t\gt.290$ |
| $UV$ is an omitted diagonal | $t\lt.5458$ | $t\lt.5345$ |
| the retained diagonal of a crossing | $\lt.6594$ | $\lt.6353$ |

Two common neighbours on the same closed side of the great circle through $U,V$ are adjacent. So $c\le4$ and $i\le2$. Two points without a common contact have no product in $[.02,.60]$.

An omitted diagonal is a contact and has two or three common neighbours in $T$, none of them isolated: by the table it is not isolated and $c\lt4$, and the ends of the retained diagonal are two adjacent ones.

### 10.1 A sum of twelfth powers

Let $`w(s)=\bigl((s-a)_+/(b-a)\bigr)^{12}`$ and let $W_{12}$ be the sum of $w(t_{ij})$ over all pairs. Then $W_{12}\lt2.081$, and $W_{12}\lt1.696$ if $R$ has a pentagon. The program [power_sum.py](../Certificates/part1_minimizers/power_sum.py) uses the calculation of Section 6 for one class of points. A triple with $j$ contacts gets the additional term

```math
-\frac\varrho{19}\sum_ew(t_e)-\mu\Bigl(\mathbf 1_{j=3}-\frac{2j}{19}+\frac{76-H_0}{1330}\Bigr)
```

with $\varrho\gt0$, $\mu\ge0$ and $H_0\in\lbrace0,1\rbrace$. The sum over all triples is $-\varrho W_{12}-\mu(H-H_0)$. For $H\ge H_0$ the energy bound gives an upper bound for $W_{12}$.

### 10.2 The diagonals of a crossing

Let two contacts with products $u,v$ cross, and use the notation of the proof of (4): $X=A^2$, $Y=B^2$, $p=(1+u)/2$, $q=(1+v)/2$. Let $\alpha_j$ be the four products of the weights and $s_j$ the products of the sides. Then

```math
K:=\sqrt{(p+(1-p)X)(q+(1-q)Y)}=\sum_j\alpha_js_j,\qquad\sum_j\alpha_j^2=\frac{(1+X)(1+Y)}4 .
```

By Hölder's inequality and the concavity of the eleventh root

```math
(K-a)^{12}\le\Bigl(\sum_j\alpha_j^{12/11}\Bigr)^{11}\sum_j(s_j-a)_+^{12}\le\Bigl(\sum_j\alpha_j^2\Bigr)\sum_j(s_j-a)_+^{12}.
```

The quotient $(K-a)^{12}/((1+X)(1+Y))$ is increasing in $X$ and in $Y$: its logarithmic derivative in $X$ is $6(1-p)K/((p+(1-p)X)(K-a))-1/(1+X)\gt0$, since $K/(K-a)\ge1/(1-a)$ and $3(1-b)\gt1-a$. So the four sides satisfy

```math
\sum_jw(s_j)\ge4\,w\bigl(\sqrt{(1+u)(1+v)}/2\bigr).
```

Since this is at most $2.081$ or $1.696$, one has $\sqrt{(1+u)(1+v)}/2\lt.7729$ or $.76725$, which power_sum.py checks. The smaller diagonal product is below $2(.7729)-1$ or $2(.76725)-1$. For the larger one use that the smaller one is at least $a$. This gives the last two lines of the table.

Without the sum of powers, $K=\sum_j\alpha_js_j\le b$ shows that the smaller diagonal has a product of at most $2b-1=.583$.

### 10.3 Two points without a common contact

By step 1.2 their product is not in $[.11,.60]$. The program [gap.py](../Certificates/part1_minimizers/gap.py) excludes $[.02,.11]$ in the same way with a stronger form of the inequality. There are five certificates for $t_0=.02,.035,.05,.08,.11$. Between them the inequalities are interpolated linearly in $t$.

*The identity.* Let $B_k(u)$ be the vector of the Chebyshev polynomials $T_0,\dots,T_{14-k}$ at $(2u+1-b)/(1+b)$, $S_{xk}=\sum_{y\ne x}\zeta_x(y)^kB_k(x\cdot y)$ for $0\le k\le14$, $G_k$ the leading block of size $15-k$ of the $k$-th matrix of the certificate, $F$ a polynomial for the forces, $\ell_j\ge0$ for $1\le j\le16$, $b_0$ and $\tau$ the numbers `bound` and `tau` of the certificate, and $M=19$. For a triple with products $u,v,w$ let

```math
\begin{aligned}L(u,v,w)=-b_0-\tau+\sum_{\text{cyc}}\Bigl[&\frac{f(u)}M-\sum_j\ell_j\Bigl(\frac{2P_j(u)}M+\frac{21}{3\cdot1330}\Bigr)-\frac2M(1-u^2)f'(u)F(u)-(w-uv)(f'(u)F(v)+f'(v)F(u))\\&-2\sum_k\Bigl(Q_kB_k(u)^TG_kB_k(v)+\frac{(1-u^2)^k}MB_k(u)^TG_kB_k(u)\Bigr)\Bigr].\end{aligned}
```

Then $E-1330b_0=1330\tau+\sum_{\text{triples}}L+\sum_{x,k}S_{xk}^\ast G_kS_{xk}+\sum_j\ell_j\sum_{x,y}P_j(x\cdot y)$, and the last two sums are nonnegative. The certificate satisfies $1330b_0\gt167.64162241$.

*The marked pair.* Let $A,B$ be the two points, with product $t$. In the tangent planes at $A$ and $B$ take the direction to the other point as the real axis. The $k$-th matrix of the certificate has one further row and column, with the entries $c_k$ and $h_k$ on the diagonal. It is positive definite. Applied to the vector $(S,-1)$ it gives the linear lower bound $`S^\ast G_kS\ge2c_k^T\,\mathrm{Re}\,S-h_k`$ for $S=S_{Ak}$ and $S=S_{Bk}$. To make this expression polynomial in $t$, the additional row and column are multiplied by $(d\sqrt{1-t^2})^k$, where $d$ is a rational number close to $(1-t_0^2)^{-1/2}$. Then $`\sqrt{1-t^2}\,\zeta_A(z)=(B\cdot z-t\,A\cdot z)+i\sqrt D`$, and only the real parts of the powers occur, which are polynomials. The constants and the terms of the pair $A,B$ are distributed over the 19 triples with $A$ and $B$, and a multiple of the identity $(1+t)f(t)+\sum_zR_z=0$ of Section 3 is added. So $E-1330b_0$ is at least the sum of $L$ over the other triples and of a function $L_\ast$ over the 19 triples $A,B,z$. The program proves $L\ge0$ on all triples, and $L_\ast\ge0$ if one of the products $A\cdot z$, $B\cdot z$ is at most $.44$. This gives the contradiction.

*Arithmetic.* The chords of the three products are the variables, and the inequalities are multiplied by the cubes of the chords. For $L_\ast$ the program uses the test of Section 2. For $L$ the chords are $(529+271x)/400$ with $x\in[-1,1]$, and $2^{52}(r_1r_2r_3)^3L$ is a polynomial of degree at most 59 in each variable. A box is accepted if the constant coefficient exceeds the sum of the absolute values of the others. Terms with a positive coefficient and even exponents may be omitted in this sum. Coefficients are rounded down when a box is halved, and one unit for each summand is deducted.

### 10.4 No common neighbour in $T$

**Lemma.** If $c=0$, then $t\lt.02$.

*Proof.* $UV$ is not an omitted diagonal, since it would have common neighbours. So $t\lt a$. Suppose $t\ge.02$. By 10.3 there is a common contact $X$. At least one of $UX$, $VX$ is no edge of $T$, say $UX$. It is the omitted diagonal of a crossing with the other corners $Y,Z$, which lie on opposite sides of the plane of $U,X$. Let $Y$ be on the same closed side as $V$.

If two points $K_1,K_2$ have the products $(p,q)$ and $(r,k)$ with two points of product $s$, then

```math
K_1\cdot K_2=\frac{pr+qk-s(pk+qr)\pm\sqrt{D(s,p,q)D(s,r,k)}}{1-s^2},
```

with the plus sign if they lie on the same side of the great circle of the two points. For fixed $s$ the expression with the plus sign is concave and the other one convex, in $(p,q)$ and in $(r,k)$ separately. So bounds at the corners of a box are enough. The program [transfer.py](../Certificates/part1_minimizers/transfer.py) subdivides the possible products, where omitted diagonals lie in $[.44,.583]$ by 10.2.

* First, $YV$ is a contact. Use the points $U,X$. The retained diagonal satisfies $Y\cdot Z\ge U\cdot X$, the four sides are contacts, $U\cdot V\in[.02,.44]$ and $X\cdot V\in[.44,b]$. On every box one of these conditions fails, or $Y\cdot V\gt.44$, or the sum of $w$ over the seven pairs of $U,X,Y,Z$ and $XV$ exceeds $2.081$.
* Now $UY$ is an edge of $T$, so $YV$ is no edge of $T$ and is an omitted diagonal, too. Its two common contacts are the other corners of its quadrilateral, and $X$ is one of them. So there are two crossings whose quadrilaterals have the common side $XY$, with $U$ and $V$ on opposite sides of it. Use the points $X,Y$. On every box the order of the diagonals fails, or $U\cdot V\lt.02$, or the sum of $w$ over the sides and diagonals exceeds $2.081$. The quadrilaterals have no third common corner, so these pairs are different.

### 10.5 Angles in the link of a vertex

In a face of $T$ let $p,q$ be the products of two edges at a vertex and $s$ the third product. The angle at the vertex has the cosine $(s-pq)/\sqrt{(1-p^2)(1-q^2)}$. The angles at a vertex have the sum $2\pi$. If $p$ or $q$ is below $a$, the face lies in a hole, and the Gram matrix of the face minus $h^2\mathbf 1\mathbf 1^T$ is positive semidefinite by property 4 of the completion. With $d=1-h^2$ this gives

```math
s\le h^2+d\cos\Bigl(\arccos\frac{p-h^2}d-\arccos\frac{q-h^2}d\Bigr).
```

If $H=0$, no face has two weak edges.

[isolated.py](../Certificates/part1_minimizers/isolated.py) divides the possible products into bins and computes for each pair of bins a lower bound for $\alpha(p,q,s)+\lambda w(s)+\lambda w(p)$, where $\alpha$ is the angle and $\lambda\gt0$. A min-plus product of $k$ such matrices bounds paths of $k$ consecutive faces.

Let $X$ be an isolated common neighbour. In the link of $X$ both paths between $U$ and $V$ consist of at least three faces: one face would give the edge $UV$, and the middle point of a path of two faces would be a common neighbour adjacent to $X$. The degree of $X$ is at most 8, so each of them has at most five faces. One of the two has an angle $A\le\pi$. If $p,q$ are the products of $X$ with $U,V$, then $t=pq+\sqrt{(1-p^2)(1-q^2)}\cos A$. For $j$ isolated common neighbours the end edges of one path do not occur in the others. So for at least one of the $j$ paths the sum of all $w$, with its two end edges counted $j$ times, is at most $W_{12}$. This gives a lower bound for $A$ and the three lines of the table for $i\ge1,2,3$.

### 10.6 The span of the common neighbours

Now $c\ge2$, so $-.821\lt2(.299272)^2-1\le t\lt.546$. In the central projection from the direction of $U+V$ all points $U$, $V$ and the common neighbours are finite. The paths $UxV$ do not cross. On each side of the base $UV$ they are nested, so the common neighbours have the same order at $U$ and $V$. At most one common neighbour lies on the base: beyond an end it would have a distance of at least $\arccos(.546)+\arccos(b)\gt\pi/2$ from the other end, because $.546^2+b^2\lt1$.

For a common neighbour with products $p,q$ let $F_t(p,q)$ be the sum of its angles to the base at $U$ and $V$. Its derivatives are

```math
\partial_pF_t=\frac{t-pq-1+p^2}{(1-p^2)\sqrt{D(t,p,q)}}\lt0,\qquad\partial_tF_t=\frac{p+q}{(1+t)\sqrt{D(t,p,q)}}\gt0 .
```

Here the first numerator is negative because $.546+b(b-.299272)\lt1$. For $t\le.546$ and $p,q\in[.299272,b]$ the largest possible product $\cos(\arccos p-\arccos q)$ exceeds $t$. So $D(t,p,q)\gt0$, unless $t$ is smaller than $\cos(\arccos p+\arccos q)$. Then no point with the products $p,q$ exists. The program includes these pairs $p,q$ in its tests, with an angle of $\pi$ in place of a cosine below $-1$.

[span.py](../Certificates/part1_minimizers/span.py) computes the matrices of Section 10.5 with half of the weight for the sides opposite to the vertex. Let $D_k(p,r)$ be the smallest value for a chain of $k$ to seven faces between edges with products $p$ and $r$, with the weights of both ends. The chains at $U$ and at $V$ have different radial edges, and an opposite side occurs at most twice. So the sum of all weights is at most $\lambda W_{12}$.

* *Same side, not adjacent.* Let $(p,q)$ and $(r,s)$ be the products of the inner and the outer one. The chains between them have at least two faces, and their angles have the sum $F_t(r,s)-F_t(p,q)$. The program shows $D_2(p,r)+F_t(p,q)+D_2(q,s)-F_t(r,s)\gt2.081\lambda$ for all products and all $t$. So two common neighbours on the same closed side are adjacent. Three on one side are impossible: they are consecutive at both points, and the first and the third would be adjacent, with a third point in the triangle. So $c\le4$.
* *Three or four common neighbours.* For $c\ge3$ two common neighbours are on the same closed side. The same test with $D_1$ gives the bounds for $c\ge3$. If $c=4$, there are two such pairs with different edges. One of them uses at most half of the budget.
* *Lower bounds.* Take the outermost common neighbours on both sides. The chains through the base have at $U$ and at $V$ the angles $F_t(p,q)+F_t(r,s)$ in total and at least $n=2(c-1)-r$ faces each, because neighbours that are not adjacent are separated by at least two faces. For $n_0=2,3,4$ the program shows that $n\ge n_0$ and $t\le t_0$ exceed the budget.
* *Adjacent common neighbours.* For $r\ge1$ let $X,Y$ be two adjacent common neighbours, with the faces $UXY$ and $VXY$. If a face has at most one weak edge at $U$ or $V$, the two products have a sum of at least $.299272+.44$. At most one of the faces has two weak edges, and only if $H=1$. Then the normal of the face gives a sum of at least $2h^2-\sqrt{2(1-h^2)(1+b-2h^2)}\gt.710$. Now use $(U+V)\cdot(X+Y)\le2\sqrt{(1+t)(1+b)}$.

*Arithmetic.* Angles are integers in units of $1/20000$, products in units of $10^{-6}$. The cosine is computed by its Taylor polynomial of degree 30 with rational numbers.

## 11. Two inequalities at an edge (step 1.11)

Let $uvx$ and $uvy$ be the two faces of $T$ at the edge $uv$, with product $t=u\cdot v$. Put

```math
R_x=u\cdot x+v\cdot x-1-t,\qquad D_x=D(t,u\cdot x,v\cdot x),
```

and the same for $y$.

**Lemma.**

1. If $uv$ is weak, then $R_x/\sqrt{D_x}+R_y/\sqrt{D_y}\le0$.
2. If $uv$ is a contact and the pair $xy$ is opposite to no other edge of $T$, then $R_x+R_y\le0$.

*Proof of 1.* The edge lies in a hole, and both faces come from the triangulation of the hole. The normal of the plane through $u,v,x$, scaled to the product 1 with these three points, has a product of at most 1 with $y$ by property 4. Let $n$ be the unit vector perpendicular to $u,v$ on the side of $x$. The heights of $x$ and $y$ over the plane of $u,v$ are $z_x=\sqrt{D_x/(1-t^2)}$ and $-z_y=-\sqrt{D_y/(1-t^2)}$. The scaled normal is

```math
\frac{u+v}{1+t}-\frac{R_x}{(1+t)z_x}\,n .
```

Its product with $y$ is at most 1, which says $R_y+R_xz_y/z_x\le0$. Divide by $z_y$.

*Proof of 2.* Put $d=x\cdot y$. The pair $xy$ is no edge, because $T$ is 4-connected with 21 vertices. If $d\lt a$, then $d\le t$. Otherwise $xy$ is the omitted diagonal of a crossing. Its retained diagonal is an edge with the opposite pair $xy$, so it is $uv$, and again $d\le t$. By Cauchy–Schwarz $(u+v)\cdot(x+y)\le2\sqrt{(1+t)(1+d)}\le2(1+t)$. This is the claim. $\blacksquare$
