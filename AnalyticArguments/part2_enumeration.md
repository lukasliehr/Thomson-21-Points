# Part 2. The completion is one of 25 triangulations

By Part 1 the points of a global minimizer are the vertices of a 4-connected triangulation $T$ of the sphere, the completion. All its degrees lie between 4 and 8. There are 36,356,611 such triangulations. This part excludes all but 25 of them. The main tool is the *family inequality* of Section 4. It bounds $E-U$ from below for all configurations with a given completion. For each triangulation it needs only one vector of coefficients, and every positive value is a proof.

The programs and certificates are in [Certificates/part2_enumeration](../Certificates/part2_enumeration). The kernels and tables are in [Certificates/kernels](../Certificates/kernels).

| Step | Statement | Section |
|---|---|---|
| 2.1 | An inequality that depends only on the degrees of $T$ | 1 |
| 2.2 | Enumeration of all triangulations, 535,799 are left | 2 |
| 2.3 | The product of an edge is the same number in both faces, 256,874 are left | 3 |
| 2.4 | 256,386 of them are excluded by one vector each | 4, 5 |
| 2.5 | 463 of the other 488 are excluded by several vectors each | 6 |
| 2.6 | On the last 25: which edges can be weak, which crossings are possible, no pentagon | 7 |
| 2.7 | Intervals for the 210 products | 8 |

**Setting.** $x_1,\dots,x_{21}$ is a global minimizer with the completion $T$, so $E\le U=167.6416224$. $T$ has 57 edges and 38 faces, and $D_i$ is the degree of the vertex $i$. As in Part 1, $f(t)=(2-2t)^{-1/2}$, $a=.44$ and $h=.806$. An edge of $T$ is *weak* if its product is below $.44$. A pair that is no edge is *omitted* if its product is at least $.44$. These are the omitted diagonals of the crossings. $W$ is the number of weak edges and $M$ the number of omitted pairs. By step 1.9

```math
W+M\le7,\qquad W+2M\le10,\qquad M\le5 .
```

**Products in a face.** For a face with the vertices $v_0\lt v_1\lt v_2$ let $e_a$ be the side opposite to $v_a$, $t_a$ its product and $\alpha_a$ the spherical angle at $v_a$. Indices are taken modulo 3. Put

```math
D=1+2t_0t_1t_2-t_0^2-t_1^2-t_2^2,\qquad R_a=t_{a+1}+t_{a+2}-1-t_a .
```

The products of a minimizer satisfy the following conditions.

* All products in a face lie in $[.299,.792]$, and not all three sides are weak. A face with a weak side lies in a hole, and a quadrilateral or pentagon has no triangle of three diagonals.
* If a side is weak, the Gram matrix of the face minus $h^2\mathbf 1\mathbf 1^T$ is positive semidefinite (step 1.9). So with $y_a=t_a-h^2$ and $\varrho=1-h^2$

```math
\varrho^3+2y_0y_1y_2-\varrho(y_0^2+y_1^2+y_2^2)\ge0.\tag{1}
```

The minima over products in a face in this part are always taken over the set of these triples. The value $.44$ is allowed for a weak edge and for a contact.

## 1. An inequality for the degrees (step 2.1)

*Program: [degrees.py](../Certificates/part2_enumeration/degrees.py). Coefficients: `degree_coefficients.json`.*

Let $z_1,\dots,z_{10}\ge0$, $\Lambda_4,\dots,\Lambda_8\ge0$ and $p,q\ge0$. Put $\mathcal R(t)=f(t)-2\sum_lz_lP_l(t)$. Since $\sum_{i,j}P_l(t_{ij})\ge0$, one has $E\ge-21\sum_lz_l+\sum_{i\lt j}\mathcal R(t_{ij})$. Add $p(W+M-7)\le0$, the identity $\sum_F\sum_a\Lambda_{D(v_a)}\alpha_a=2\pi\sum_i\Lambda_{D_i}$ and, for every weak edge, $q$ times the inequality 1 of step 1.11. Give one half of the terms of an edge to each of its two faces. The result is

```math
E\ \ge\ -21\sum_lz_l-7p-2\pi\sum_i\Lambda_{D_i}+153\,m+\sum_F\min\mathcal B_F ,
```

```math
\mathcal B_F=\sum_a\Bigl[\tfrac12\bigl(\mathcal R(t_a)+p\mathbf 1_{t_a\lt.44}\bigr)+\Lambda_{D(v_a)}\alpha_a+q\,\mathbf 1_{t_a\lt.44}\frac{R_a}{\sqrt D}\Bigr],\qquad m=\min\Bigl\lbrace\min_{[-1,.44]}\mathcal R,\ p+\min_{[.44,.546]}\mathcal R\Bigr\rbrace .
```

The number $m$ is a lower bound for the terms of a pair that is no edge, because an omitted diagonal is below $.546$ by step 1.10. The minimum of $\mathcal B_F$ depends only on the three degrees in the face. So one table with 35 numbers for the faces, five numbers for the vertices and one constant gives a lower bound for every triangulation. The program computes these numbers with the tables of Section 5, in integers with the unit $10^{-8}$, and compares them with `degree_table.json`.

## 2. Enumeration (step 2.2)

*Programs: [enumeration.py](../Certificates/part2_enumeration/enumeration.py), [filter.c](../Certificates/part2_enumeration/filter.c).*

plantri 5.8 by Brinkmann and McKay generates all 4-connected triangulations of the sphere with 21 vertices, one for each class of isomorphic ones, where reflections are allowed. The filter keeps those with maximum degree at most 8 and counts them.

| Degrees | Triangulations |
|---|---:|
| all at most 6 | 1,174 |
| one of 7 | 18,337 |
| two of 7 | 129,786 |
| at least three of 7 | 3,001,651 |
| at least one of 8 | 33,205,663 |
| together | 36,356,611 |

In the last three classes the filter applies the inequality of Section 1. The faces of $T$ are the triangles of the graph, since a 4-connected triangulation has no separating triangle. 535,799 triangulations are left.

**The completeness of the list of plantri is not proved here.** The rest of the proof uses it as an input.

## 3. Equal products (step 2.3)

*Program: [agree.cpp](../Certificates/part2_enumeration/agree.cpp).*

First, a pair with five common neighbours, or with three common neighbours that are adjacent to no other common neighbour, is impossible by step 1.10. This leaves 533,072 triangulations.

The inequality of Section 1 minimizes each face separately, but an edge has the same product in both of its faces. Divide $[.299,.44]$ into 6 and $[.44,.792]$ into 14 closed intervals. The program degrees.py also computes the minima of $\mathcal B_F$ if the three products lie in given intervals. For each edge and each interval add an arbitrary integer to the cost of one face and subtract it from the cost of the other face. The sum over the faces does not change for the products of a minimizer, if one interval is chosen for each edge. So the sum of the minima with the changed costs is still a lower bound.

The program starts with the prices zero. In three rounds it changes them by a fixed rule: 35 per cent of the difference between the two faces of the increase of the minimum, if the edge is forced into the interval. The rule is not important for the proof. 256,874 triangulations are left.

## 4. The family inequality

*Programs: [vectors.py](../Certificates/part2_enumeration/vectors.py), [family.cpp](../Certificates/kernels/family.cpp). The formula is evaluated directly in floating point by [evaluate.py](../Certificates/part2_enumeration/evaluate.py), which is not part of the proof.*

**Orientation.** The edges and faces of $T$ are numbered lexicographically. For an edge $e=ij$ let $o(e)$ be the pair of the two vertices that are opposite to $e$. The first of the two faces of $e$ has the sign $s=+1$, the second one $s=-1$. In a face put

```math
A_a=\frac{t_{a+1}+t_{a+2}}{\sqrt{2+2t_a}},\qquad B_a=\frac{t_{a+2}-t_{a+1}}{\sqrt{2-2t_a}},\qquad C_a=\sqrt{\frac{D}{1-t_a^2}},\qquad\tau=(1,-1,1).
```

**Coefficients.** They are arbitrary real numbers with the following conditions.

| Symbol | Condition | Position in a stored vector | Belongs to |
|---|---|---|---|
| $\kappa$ | $\gt0$ | 991 | the energy |
| $F_1,\dots,F_6$ | matrices with 21 columns and 9, 3, 4, 3, 2, 4 rows. $Z_l=F_l^TF_l$ | 0–524, row by row | Legendre polynomials |
| $\Lambda_i$ | | 525–545 | angles at the vertex $i$ |
| $V_e$ | | 546–602 | transfer between the two faces of $e$ |
| $u_e,v_e\in\mathbb R^3$ | | 603–944, six for each edge | the vertices opposite to $e$ |
| $p_i$ | | 945–965 | contact degree of $i$ |
| $\beta_1,\beta_2,\beta_3,\beta_4$ | $\ge0$ | 987–990 | $W+2M\le10$, $W+M\le7$, $M\le5$, $n_4+n_7\le8$ |
| $g_e,h_e$ | | 992–1048, 1049–1105 | transfer on the interval below $.44$ |
| $\delta_e$ | $\ge0$ | 1106–1162 | weak edges, step 1.11 |
| $\omega_e$ | $\ge0$, and $0$ if $o(e)$ is also opposite to another edge | 1163–1219 | contacts, step 1.11 |

The positions 966–986 are not used. A stored number $x$ stands for $x/2^{24}$.

**Functions.** For a pair $ij$ that is no edge, let $\sigma_{ij}=\sum_{o(e)=ij}|u_e|$ and $`\sigma'_{ij}=\sum_{o(e)=ij}|v_e|`$ and

```math
\mathcal N_{ij}(t)=\kappa f(t)-2\sum_l(Z_l)_{ij}P_l(t)-\sigma_{ij}\sqrt{2-2t}-\sigma'_{ij}\sqrt{2+2t}+\mathbf 1_{t\ge.44}\,(2\beta_1+\beta_2+\beta_3+p_i+p_j).
```

For an edge $e=ij$ let

```math
\mathcal R_e(t)=\kappa f(t)-2\sum_l(Z_l)_{ij}P_l(t)+\mathbf 1_{t\lt.44}\,(\beta_1+\beta_2-p_i-p_j).
```

For a face let $s_a$ be its sign at the side $e_a$ and

```math
\begin{aligned}\mathcal B_F(t_0,t_1,t_2)=\sum_{a=0}^2\Bigl[&\tfrac12\mathcal R_{e_a}(t_a)+s_aV_{e_a}(t_a-.65)+\mathbf 1_{t_a\lt.44}\,s_a\bigl(g_{e_a}+h_{e_a}(t_a-.44)\bigr)+\Lambda_{v_a}\alpha_a\\
&+(s_au_{e_a,1}+v_{e_a,1})A_a+\tau_a(s_au_{e_a,2}+v_{e_a,2})B_a+(u_{e_a,3}+s_av_{e_a,3})C_a\\
&+\mathbf 1_{t_a\lt.44}\,\delta_{e_a}\frac{R_a}{\sqrt D}+\mathbf 1_{t_a\ge.44}\,\omega_{e_a}R_a\Bigr].\end{aligned}
```

**Theorem (family inequality).** For a global minimizer with the completion $T$

```math
\begin{aligned}\kappa(E-U)\ \ge\ &-\kappa U-\sum_l\mathrm{tr}\,Z_l-2\pi\sum_i\Lambda_i-10\beta_1-7\beta_2-5\beta_3-8\beta_4\\&+\sum_i\Bigl(p_i\bigl(D_i-m(p_i)\bigr)-\max(0,|p_i|-\beta_4)\Bigr)+\sum_{ij\notin T}\min\mathcal N_{ij}+\sum_F\min\mathcal B_F ,\end{aligned}
```

where $m(p)=6$ for $p\ge0$ and $m(p)=5$ for $p\lt0$. The minimum of $\mathcal N_{ij}$ is taken over the following interval, where $c$ is the number of common neighbours of $i$ and $j$ in $T$.

* The lower end is $2c(.299)^2/(1+(c-1)(.792))-1$.
* If $ij$ is opposite to no edge, the upper end is $.02$ for $c=0$, $.398$ for $c=1$, $.351$ for $c=2$ and $.325$ for $c\ge3$.
* If $ij$ is opposite to an edge, the upper end is $.546$. If in this case $c\ge3$ and a common neighbour is adjacent to no other one, the interval for $c=1$ is used.

*Proof.* The intervals contain the products of the minimizer. The lower end follows from Cauchy–Schwarz for $x_i+x_j$ and the sum of the common neighbours. If $ij$ is opposite to no edge, no two common neighbours are adjacent, because an edge between them would have the opposite pair $ij$. So the upper ends are those of step 1.10 for isolated common neighbours. A pair with a product $\ge.44$ is an omitted diagonal, and it is below $.546$.

Start with $\kappa E=\kappa\sum_{i\lt j}f(t_{ij})$ and add the following quantities. Each of them is at most 0 for the minimizer.

1. $`-\sum_l\bigl(\mathrm{tr}\,Z_l+2\sum_{i\lt j}(Z_l)_{ij}P_l(t_{ij})\bigr)`$. This is $\le0$ by the addition formula (Part 1, Section 2).
2. $\sum_F\sum_a\Lambda_{v_a}\alpha_a-2\pi\sum_i\Lambda_i=0$, because the angles at a vertex have the sum $2\pi$.
3. *Opposite vertices.* Let $e=ij$ with $i\lt j$, and let $k,l$ be the opposite vertices in the first and in the second face. In the orthonormal frame along $x_i+x_j$, $x_i-x_j$ and the normal on the side of $x_k$, the point $x_k$ has the coordinates

   ```math
   \Bigl(\frac{t_{ik}+t_{jk}}{\sqrt{2+2t_{ij}}},\ \frac{t_{ik}-t_{jk}}{\sqrt{2-2t_{ij}}},\ \sqrt{\frac D{1-t_{ij}^2}}\Bigr)=:(A,B,C),
   ```

   and $x_l$ has the coordinates $(A',B',-C')$, because the faces lie on different sides of the edge. By Cauchy–Schwarz

   ```math
   u_e\cdot(A-A',B-B',C+C')\le|u_e|\sqrt{2-2t_{kl}},\qquad v_e\cdot(A+A',B+B',C-C')\le|v_e|\sqrt{2+2t_{kl}} .
   ```

   Add the left sides and subtract the right sides. The pair $kl$ is no edge, since $T$ is 4-connected with 21 vertices. In a face the order of the vertices gives the sign $\tau_a$ of the second coordinate.
4. $s_aV_e(t_e-.65)$ and, for weak edges, $s_a(g_e+h_e(t_e-.44))$. The two faces of $e$ have opposite signs, so the sum is 0.
5. $\beta_1(W+2M-10)+\beta_2(W+M-7)+\beta_3(M-5)\le0$.
6. Let $d_i$ be the contact degree of $x_i$. By step 1.5 it lies between 4 and 7, and at most eight points have the degree 4 or 7. So

   ```math
   \sum_ip_id_i-8\beta_4-\sum_i\max_{4\le d\le7}\bigl(p_id-\beta_4\mathbf 1_{d\in\lbrace4,7\rbrace}\bigr)\le0 .
   ```

   The maximum is $m(p_i)p_i+\max(0,|p_i|-\beta_4)$. The degree $d_i$ is $D_i$ minus the number of weak edges at $i$ plus the number of omitted pairs at $i$.
7. $\delta_e$ and $\omega_e$ times the left sides of the two inequalities of step 1.11.

Collect the terms of every pair that is no edge in $\mathcal N_{ij}$. Collect the terms of every edge in $\mathcal R_e$ and give one half to each of its faces. $\blacksquare$

If the right side is positive, $T$ is not the completion of a global minimizer, whatever its weak edges and omitted pairs are.

**Step 2.4.** The folder `vectors` contains one integer vector for each of 256,386 triangulations. The program checks that the right side is positive for each of them. Together with the 488 triangulations in `several.xz` they are exactly the 256,874 triangulations that step 2.3 leaves. The format is described in vectors.py.

A formal proof may use the stored vectors together with any other method for the lower bounds of the minima. The tables of the next section are only one possibility.

## 5. Tables

*Programs: [tables.py](../Certificates/kernels/tables.py) writes the tables, [family.hpp](../Certificates/kernels/family.hpp) uses them.*

**Principle.** Let $g$ be a function on a box with side lengths $s_i$ and with $\partial_i^2g\le K_i$. Then $g$ is at least its multilinear interpolant minus $\sum_is_i^2\max(K_i,0)/8$. To see this, apply the estimate for one variable to one coordinate after the other. Each interpolation is a convex combination. So the minimum of $g$ on the box is at least the smallest value at a corner minus this sum. The programs compute lower bounds for the values at the nodes of a grid, subtract the losses of the adjacent cells at every node, and take the minimum over the nodes. The numbers $.299,.44,.792$ are nodes, and $.44$ appears twice, once for weak edges and once for contacts. A grid with $n$ nodes on $[.299,.792]$ has $n/3$ nodes for weak edges.

**Functions of one product.** Let $s$ be the distance of the nodes, $t$ a node and $t^-,t^+$ its neighbours. The second derivatives are bounded on $[t^-,t^+]$ by

```math
f''\le3(2-2t^+)^{-5/2},\quad-\bigl(\sqrt{2-2t}\bigr)''\le(2-2t^+)^{-3/2},\quad-\bigl(\sqrt{2+2t}\bigr)''\le(2+2t^-)^{-3/2},\quad\pm P_l''\le\pm P_l''(t)+s\,P_l'''(1).
```

Here $P_l'''(1)=(l+3)!/(48(l-3)!)$ for $l\ge3$, and $|P_l'''|\le P_l'''(1)$ on $[-1,1]$, because the derivatives of Legendre polynomials are sums of Legendre polynomials with nonnegative coefficients.

**Functions of a face.** Let $l$ be the smallest and $b$ the largest product of a cell, $F=1-b^2$ and $r=\max(b-l^2,b^2-l)$. The determinant $D$ is concave in each variable, so its minimum $d$ on the cell is attained at a corner. Let $w$ be the product opposite to a corner of the face and $p,q$ the other two. The angle $\alpha=\arccos\bigl((w-pq)/\sqrt{(1-p^2)(1-q^2)}\bigr)$ satisfies

```math
\alpha_w=-\frac1{\sqrt D},\quad\alpha_{ww}=\frac{pq-w}{D^{3/2}},\qquad\alpha_p=\frac{q-pw}{(1-p^2)\sqrt D},\quad|\alpha_{pp}|\le\Bigl(\frac bF+\frac{2br}{F^2}\Bigr)\frac1{\sqrt d}+\frac{r^2}{Fd^{3/2}} .
```

$A=(p+q)/\sqrt{2+2w}$ and $B=(q-p)/\sqrt{2-2w}$ are affine in $p$ and $q$, and their second derivatives in $w$ are $3A/(2+2w)^2$ and $3B/(2-2w)^2$. For $C=\sqrt{D/(1-w^2)}$

```math
C_{pp}=-\frac{(1-q^2)\sqrt{1-w^2}}{D^{3/2}},\qquad C_{ww}=-\frac{(1-p^2)(1-q^2)}{D^{3/2}\sqrt{1-w^2}}+\frac{2w(pq-w)}{\sqrt D(1-w^2)^{3/2}}+\frac{(1+2w^2)\sqrt D}{(1-w^2)^{5/2}} .
```

The program uses the absolute values of these bounds, multiplied by the absolute values of the coefficients. For $R/\sqrt D$ with $R=p+q-1-w$ the second derivatives are

```math
\partial_i^2\bigl(RD^{-1/2}\bigr)=(R-\partial_iR\,\partial_iD)D^{-3/2}+\tfrac34R(\partial_iD)^2D^{-5/2}\le(r_0+2J)d^{-3/2}+3r_0J^2d^{-5/2},
```

where $r_0\ge R$ and $2J\ge|\partial_iD|$ are computed from the corners of the cell. The function $R$ is affine.

**The sum of the three angles.** $S=\alpha_0+\alpha_1+\alpha_2$ is concave in each product on $[.299,.792]^3$. So the common part $\max(0,\min_a\Lambda_{v_a})S$ of the angle terms has no loss. Only the remaining coefficients are charged.

*Proof.* Let $a,b,c$ be the products. Differentiation gives

```math
S_a=\frac{b+c-1-a}{(1+a)\sqrt D},\qquad S_{aa}=-\frac{b+c}{(1+a)^2\sqrt D}+\frac{(b+c-1-a)(a-bc)}{(1+a)D^{3/2}} .
```

Put $k=(1-b)(1-c)$ and $y=bc-a$. The numerator of the second term is $y(k-y)$. It is positive only if $0\lt y\lt k$, and then it is at most $k^2/4$, and $D=(1-b^2)(1-c^2)-y^2\ge2(b+c)k$. Since $(1+a)k\lt1\lt8(b+c)^2$, the second term is smaller than the absolute value of the first one. $\blacksquare$

**The condition (1).** On a cell $\prod[l_j,l_j+s_j]$ the left side of (1) differs from its trilinear interpolant by $\varrho\sum_j(y_j-l_j)(l_j+s_j-y_j)$, which is at most $\varrho\sum_js_j^2/4$. So the weights $w_c$ of the corners $c$ at a point with (1) satisfy $\sum_cw_cd_c\ge0$, where $d_c$ is the value of the left side at $c$ plus $\varrho\sum_js_j^2/4$. The minimum of a linear function of the weights under this condition is attained at a corner with $d_c\ge0$, or on a segment from a corner with $d_c\lt0$ to one with $d_{c'}\ge0$ at the point where the interpolated value is zero. The table lists these segments. The fraction is rounded down. A segment is only needed if the function increases along it, since otherwise its end point is smaller. In the inequalities of this part the condition is used for faces with a weak edge. The option `--all-faces` uses it for all faces, see Part 3.

**Arithmetic.** Table entries are integers in units of $2^{-28}$, rounded down with an error of at most two units. Coefficients have the unit $2^{-24}$. Norms are rounded up with integer square roots, and the coefficients $`-2(Z_l)_{ij}`$ are rounded down with a loss of at most $2^{-24}$ since $|P_l|\le1$. All errors are subtracted. Python computes the tables with balls (python-flint) and integers. The kernels use 64-bit integers for the sums at a node, whose absolute values are below $2^{62}$ by the checked bounds for coefficients and table entries, and 128 bits for the total.

## 6. Several vectors (step 2.5)

*Programs: [several.py](../Certificates/part2_enumeration/several.py), [price.py](../Certificates/part2_enumeration/price.py), [family_faces.cpp](../Certificates/kernels/family_faces.cpp).*

For 488 triangulations one vector is not enough. The kernel family_faces.cpp keeps more information. For every face $F$ and every set $\mu$ of weak sides of $F$ it computes the minimum $C_F(\mu)$ of $\mathcal B_F$ over the triples with these weak sides. There are seven possible sets. So with the sum $A$ of the other terms

```math
\kappa(E-U)\ge A+\sum_FC_F(\mu_F)
```

for the actual weak edges, where $\mu_F$ is the set of weak sides of $F$. An edge is weak in both of its faces or in none.

* *Prices.* For each edge an integer may be added to the values with this edge weak in one face and subtracted in the other face. The sum does not change for consistent sets $\mu_F$. The program performs five rounds that balance the two faces.
* *Implications.* If the sum of the minima becomes positive under the assumption that an edge $e$ is weak, then $e$ is a contact. If it becomes positive under the assumption that $e$ is a contact, then $e$ is weak. Such conclusions hold for the minimizer. So they may be used in all later steps, also with other vectors for the same triangulation. If both are excluded, or if the sum is positive without an assumption, the triangulation is excluded.
* *Tests.* For the edges in a given list the program first assumes that the edge is weak and derives a contradiction with all vectors. Conclusions that depend on this assumption are dropped afterwards.

The vectors have 1334 numbers. The last 114 are coefficients $`V'_e`$, $`V''_e`$ of $`s_a\bigl(V'_e(t-.65)^2+V''_e(t-.65)^3\bigr)`$ in the faces of $e$. Some vectors also have 96 free values for every edge, the values at the nodes of a function $s_a\varphi_e(t)$. The kernel uses the linear interpolants of these functions between the nodes. Their contributions to the two faces of an edge cancel exactly, because in the trilinear interpolant the weights of the other two coordinates have the sum 1. So no estimate of derivatives is needed.

This excludes 463 triangulations with 966 vectors. The other 25 are the *cases* $0,\dots,24$ of `cases.json`.

## 7. Weak edges, crossings and pentagons (step 2.6)

*Program: [weak.py](../Certificates/part2_enumeration/weak.py).*

The program considers the 25 cases. If $g$ is an automorphism of the graph $T$, then $x\circ g$ is a global minimizer with the completion $T$, too. So a statement about an edge that holds for every minimizer with this completion also holds for all images of the edge. No symmetry of the minimizer is assumed.

**Weak edges.** For an edge $e$ the assumption that $e$ is weak is excluded with a vector and the implications of Section 6. Then $e$ and all its images are contacts. A second list of vectors uses the results of the first one. In total 474 edges of the 25 cases can be weak.

**Crossings.** Let $e$ be the retained diagonal of a crossing. Then $e$ and the four sides of the quadrilateral, which are the other edges of the two faces of $e$, are contacts, and $o(e)$ is an omitted pair with $t\ge.44$. By step 1.10 the pair $o(e)$ has two or three common neighbours and none of them is isolated. The assumption is excluded with a vector. For the pair $o(e)$ the minimum of $\mathcal N$ is taken over $[.44,.546]$ only. In total 547 edges can be retained diagonals.

**No pentagon.** The graph $R$ of step 1.6 has no pentagon. Suppose it has one. The pentagon contains two weak edges $e,k$ of a common face (step 1.9). The three faces with these edges form the pentagon, and its five sides are contacts. The program lists all pairs $e,k$ up to automorphisms. The graph $R$ arises from $T$ by deleting the weak edges and the retained diagonals, and its degrees are at least 3. So the common point of $e$ and $k$ has at least the degree 5 in $T$, and a vertex that has the degree 3 after deleting $e$ and $k$ is on no other weak edge or retained diagonal. For each of these pairs vectors and implications give a contradiction. For the last four pairs the program also uses that an omitted pair needs a retained diagonal from the list above that does not touch the pentagon. There the contradiction may also be that more than seven edges must be weak.

So from now on $H=0$. In every face of $T$ at most one edge is weak, and the added diagonals of different holes and marked quadrilaterals lie in disjoint pairs of faces. The program uses 1,377 vectors.

## 8. Intervals (step 2.7)

*Program: [cases.py](../Certificates/part2_enumeration/cases.py). Result: `cases.json`.*

For every case and every pair the program computes an interval $[l,h)$ with $l\le t\lt h$, in units of $10^{-6}$.

* Edges: $[.44,.7915]$, or $[.299272,.7915]$ if the edge can be weak.
* Other pairs with common neighbours in $T$: the bounds of the table in step 1.10 for $H=0$. The upper end is $.5458$ if the pair is opposite to an edge that can be a retained diagonal, and $.44$ otherwise. The lower end is also at least

  ```math
  \frac{\bigl(\sum_{c\in C}(l_{ic}+l_{jc})\bigr)^2}{2\bigl(|C|+2\sum_{c\lt d}h_{cd}\bigr)}-1
  ```

  by Cauchy–Schwarz for $x_i+x_j$ and the sum of the common neighbours $C$. Here $l$ and $h$ are the lower and upper ends that are already known.
* Pairs without a common contact: if $i$ and $j$ have no common neighbour in $T$, or if they cannot have a common contact even with all possible omitted pairs, the upper end is $.02$. By steps 1.2 and 1.10 such a product is not in $[.02,.60]$, and a product above $.60$ belongs to an edge.

**Result of Part 2.** The completion of every global minimizer is one of the 25 cases of [cases.json](../Certificates/part2_enumeration/cases.json) in suitable labels, and its products lie in the intervals given there. $R$ has no pentagon. Only the listed edges can be weak, and only the listed edges can be retained diagonals of crossings.
