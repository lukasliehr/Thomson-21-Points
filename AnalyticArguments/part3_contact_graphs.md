# Part 3. From 25 completions to 63 contact graphs

By Part 2 the completion $T$ of a global minimizer is one of 25 triangulations, and every product lies in an interval listed in [cases.json](../Certificates/part2_enumeration/cases.json). This part shows that only three of the 25 are possible, and that the contact graph is one of 63 graphs. In suitable labels all 63 contain the same 54 contacts.

The programs and certificates are in [Certificates/part3_contact_graphs](../Certificates/part3_contact_graphs). The programs for boxes and leaves are in [Certificates/kernels](../Certificates/kernels). Parts 3 and 4 share them.

| Step | Statement | Section |
|---|---|---|
| 3.1 | Rules that tighten the intervals of the products | 1 |
| 3.2 | Leaf inequalities: lower bounds for $E-U$ on a box | 2 |
| 3.3 | Only the completions 3, 7 and 8 are possible | 4 |
| 3.4 | On them 390 contact graphs are possible, up to symmetry | 5 |
| 3.5 – 3.7 | 327 of the 390 are impossible | 6 |
| 3.8 | Bounds for the products at a crossing | 7 |
| 3.9 | Common labels for the other 63 | 8 |

**Setting.** $x=(x_1,\dots,x_{21})$ is a global minimizer with the completion $T$. Its points carry the labels of the vertices of $T$. If $g$ is an automorphism of the graph $T$, then $x\circ g$ is again a global minimizer with the completion $T$. A *box* consists of a half-open interval $[l_{ij},h_{ij})$ for each of the 210 products $t_{ij}$. The end points are integers in units of $10^{-6}$. An edge of $T$ is *weak* if $t\lt.44$. As in Part 1, $h=.806$, $a=.44$ and $b=.7915$, and all products are below $b$.

## 1. Rules for intervals

The program is `Domain.refine` in [boxes.py](../Certificates/kernels/boxes.py). It replaces the box of a minimizer by a smaller one that still contains its products. It may stop after any number of rounds.

### 1.1 The planes of the faces

**Lemma.** For every face of $T$ the Gram matrix $G_F$ of its three points satisfies $G_F-h^2\mathbf 1\mathbf 1^T\succeq0$.

This says that the plane through the three points has distance at least $h$ from the origin: the squared distance is the minimum of $\lambda^TG_F\lambda$ over $\lambda_1+\lambda_2+\lambda_3=1$.

*Proof.* A face with a weak edge has this property by step 1.9. Let all three products be at least $a$.

*Right or obtuse angle.* Suppose the chord triangle has an angle of at least $\pi/2$, opposite to the side with product $t$, and let $u,v$ be the other two products. Then $u+v\ge1+t$. In $[a,b]^3$ this inequality describes a simplex, because $t-a$, $b-u$ and $b-v$ are nonnegative and their sum is at most $2b-1-a$. Its vertices are

```math
(.44,.6485,.7915),\quad(.44,.7915,.6485),\quad(.44,.7915,.7915),\quad(.583,.7915,.7915).
```

At each of them the shifted Gram matrix is positive definite (`constants` in boxes.py). The set of positive semidefinite matrices is convex.

*Acute triangle.* The foot of the perpendicular from the origin is the circumcenter, and it lies in the chord triangle. Let $y$ be its direction. It has equal products with the three points. Suppose this product is at most $h$. By step 1.8 some point $p$ of the configuration has $p\cdot y\gt h$. It is not a corner of the face, so it lies outside the face, and the short arc from $y$ to $p$ meets a side of the face at a point $z$. Write $z$ as a normalized convex combination of the two end points of the side. The combination has norm at least $s=\sqrt{(1+a)/2}$ before normalization, so $y\cdot z\le h/s$ and $p\cdot z\le b/s$. The angular distances along the arc add up, so $\arccos(h/s)+\arccos(b/s)\le\arccos(p\cdot y)\lt\arccos h$. But $(s^2-h^2)(s^2-b^2)\gt h^2(b-s^2)^2$, which says that the left side is larger than $\arccos h$. $\blacksquare$

### 1.2 Points at distance four

**Lemma.** If two vertices $i,k$ of $T$ have distance at least four in the graph $T$, then $t_{ik}\lt-.30$.

*Proof.* At the vertex $i$ let $n$ be the unit normal of a face, $H\ge h$ its product with the three corners and $u\lt b$ the product of $x_i$ with a corner. The tangent directions at $x_i$ to $n$ and to this corner have an angle with cosine

```math
\frac{H}{\sqrt{1-H^2}}\sqrt{\frac{1-u}{1+u}}\gt.46 .
```

So the two sides of the face form an angle of at most $2\arccos(.46)$ at $x_i$, and every direction between them is within $\arccos(.46)$ of one of them. The faces at $x_i$ cover all directions. Take the direction to $x_k$ and an edge $ij$ within $\arccos(.46)$ of it, with product $u$. Since $i$ and $k$ have no common neighbour, $t_{ik}\lt.02$ by step 1.10. If also $t_{ik}\ge-.30$, then

```math
t_{jk}\ge t_{ik}u+\sqrt{1-t_{ik}^2}\sqrt{1-u^2}\cdot.46\gt-.30(.7915)+.95(.61)(.46)\gt.02 .
```

But $j$ and $k$ have no common neighbour either, so $t_{jk}\lt.02$. This is a contradiction. $\blacksquare$

### 1.3 Common neighbours

Let $i,k$ be no edge and $C$ a nonempty set of common neighbours. Cauchy–Schwarz for $x_i+x_k$ and $\sum_{c\in C}x_c$ gives

```math
t_{ik}\ge\frac{\bigl(\sum_{c\in C}(l_{ic}+l_{kc})\bigr)^2}{2\bigl(|C|+2\sum_{c\lt d}h_{cd}\bigr)}-1 ,
```

if the sum in the numerator is positive. If the upper bound for the denominator is not positive, the box is empty.

### 1.4 The two faces at an edge

Let $xy$ be an edge with product $t$ and upper end point $h_{xy}$, let $z,z'$ be the opposite vertices, and $P=(1+h_{xy})/2$. Let $H\ge h$ be the distance of the plane of the face $xyz$. Decompose $(x+y)/2$ and $z$ along the normal of this plane. Both have the normal component $H$. So

```math
(x+y)\cdot z\ge2h^2-2\sqrt{(P-h^2)(1-h^2)} .
```

By step 2.6 a face has at most one weak edge. So the two products of $z$ with $x$ and $y$ have the sum at least $.299272+.44$, and at least $.88$ if $xy$ is weak. Let $B$ be the largest of these bounds and of $l_{xz}+l_{yz}$, and $B'$ the same for $z'$. Then

* $t_{zz'}\ge(B+B')^2/(8P)-1$ by Cauchy–Schwarz for $x+y$ and $z+z'$,
* $t_{xz}\ge B-h_{yz}$, and the same with $x$ and $y$ exchanged, where $B$ stands for the bounds without $l_{xz}+l_{yz}$,
* the other four sides of the two faces are contacts if $xy$ is weak.

### 1.5 Crossings

A pair $q$ that is no edge of $T$ is a contact only if it is the omitted diagonal of a crossing. The retained diagonal $e$ is an edge of $T$ opposite to $q$ from the list in cases.json. By steps 1.9 and 1.10 it satisfies $t_e\ge t_q$ and $t_e\lt.6594$, and the four sides are contacts. So $t_q$ is below the largest upper end point of the edges $e$ that are still possible, or below $.44$ if there is none. If $q$ must be a contact and only one edge $e$ is possible, then $e$ and the four sides satisfy these inequalities.

## 2. Leaf inequalities

A leaf inequality bounds $E-U$ from below on a box. If the bound is positive, the box contains no minimizer. It is the family inequality of [Part 2](part2_enumeration.md#4-the-family-inequality) with the following changes. The notation is explained there: $\kappa$, $Z_l=F_l^TF_l$, $\Lambda_i$, $V_e$, $u_e$, $v_e$, $g_e$, $h_e$, $\delta_e$, $\omega_e$, and in a face $D$, $R_a$, $A_a$, $B_a$, $C_a$.

**Theorem.** Let a box and coefficients be given. For a minimizer with products in the box, $\kappa(E-U)$ is at least the right side of the family inequality with these modifications.

1. The minima are taken over products in the box. In a face at most one edge is weak (step 2.6), and all faces satisfy $\varrho^3+2y_0y_1y_2-\varrho(y_0^2+y_1^2+y_2^2)\ge0$ with $y_a=t_a-h^2$, $\varrho=1-h^2$ (Section 1.1).
2. For each edge $e$ and an arbitrary function $\varphi_e$ the term $s_a\varphi_{e_a}(t_a)$ may be added to the function of a face. The two faces of $e$ have opposite signs $s$, so these terms cancel. The kernels use $V_e(t-.65)+V_e'(t-.65)^2+V_e''(t-.65)^3$.
3. At a weak edge the coefficient $\delta_e$ is replaced by $\delta_e+\mu_e(.44-t)/.141$ with $\mu_e\ge0$, and at a contact $\omega_e$ is replaced by $`\omega_e\bigl((.59-t)_+/.15\bigr)^2`$. Both are nonnegative functions of the common product $t$ of the two faces, so the inequalities of step 1.11 still apply.

*Proof.* As for the family inequality. The minima are taken over sets that contain the products of the minimizer. $\blacksquare$

The Legendre polynomials have the degrees 1 to 6, except in the kinds P and T. The numbers of rows of $F_1,\dots,F_6$ are 9, 3, 4, 3, 2, 4.

### 2.1 Kinds L and H: tables of integers

The kernel is [leaf.cpp](../Certificates/kernels/leaf.cpp). The product of an edge has 96 nodes in kind L and 156 in kind H, every other product 640 or 768 nodes. The point $.44$ is a node of both sides. For an interval $[l,h)$ the program uses the nodes from the last one $\le l$ to the first one $\ge h$. This encloses the whole cell of every point of the interval, on the correct side of $.44$. The lower values at the nodes and the interpolation losses are those of [Part 2, Section 5](part2_enumeration.md#5-tables). There are two new terms.

* The factor $(.44-t)/.141$. Let $r_i$ be the lower nodal values of $R/\sqrt D$ in the direction of $t$. The product of the two linear interpolants differs from the interpolant of the products by $-s(1-s)\Delta r\Delta z$ with $0\le s\le1$. So the program subtracts the largest $|\Delta r|/(4n)$ of the two adjacent cells, where $n$ is the number of cells of the weak side. This remains true after averaging over the other two directions.
* The factor $`((.59-t)_+/.15)^2`$. The function $`R\,((.59-t)_+)^2/.15^2`$ is affine in the other two products. For $t\lt.59$ its second derivative in $t$ is $(2R+4(.59-t))/.15^2\le40$. For $t\gt.59$ it is zero, and the first derivative is continuous. The program subtracts $40(\Delta t)^2/8$ at the nodes of the affected cells.

Coefficients have 24 fractional bits, table values 28. The sums over faces stay below $2^{63}$, the total is accumulated in 128 bits.

**Redistribution.** The integer `cap` of a leaf allows the program to improve the bound. For every edge and every node it chooses a price of absolute value at most $C=10^{-6}\mathrm{cap}$ and adds it to one of the two faces and subtracts it from the other. The linear interpolant of the prices is a function $\varphi_e$ as in item 2, so every choice gives a valid bound. The value of a face changes by at most $3C$. So only candidates within $6C$ of the minimum matter, and the program keeps them in a list. It performs 40 rounds and takes the best bound. The prices are not stored. They follow from the program, which uses integers only.

### 2.2 Kind Q: adaptive subdivision in intervals

The kernel is [leaf_interval.cpp](../Certificates/kernels/leaf_interval.cpp). Here every edge is known to be weak or a contact on the whole box, $\kappa=1$, and the budgets and degree prices are zero. The coefficients have 34 fractional bits.

**Quadratic form in products and angles.** This term is optional. Give each edge a center $c_e$ and each corner of a face a center $a^0_{F,i}$, and put

```math
d_e=t_e-c_e,\qquad z_{F,i}=\alpha_{F,i}-a_{F,i},\qquad a_{F,i}=a^0_{F,i}+\frac{1}{\deg i}\Bigl(2\pi-\sum_{F'\ni i}a^0_{F',i}\Bigr).
```

The angles at a vertex have the sum $2\pi$, so $\sum_{F\ni i}z_{F,i}=0$. For each face let $K_F$ be a symmetric $6\times6$ matrix and $h_F=(d_F,z_F)$ the vector of the three products and three angles. The sum of the forms $h_F^TK_Fh_F$ is a quadratic form $\mathcal K$ in the 57 numbers $d_e$ and the 114 numbers $z_{F,i}$. If $\mathcal K$ is positive definite on the subspace where the angles at each vertex have the sum zero, then subtracting $\sum_Fh_F^TK_Fh_F$ gives a smaller number. The program `positive_definite` in [leaves.py](../Certificates/kernels/leaves.py) proves this: with an integer matrix $V$, a rounded inverse Cholesky factor, the exact matrix $V\mathcal KV^T$ has positive diagonal and is strictly diagonally dominant. This also shows that $V$ is invertible.

**Lower bound on a cell.** Let $\Phi$ be the function of a face, a sum of all its terms. On a cell with side lengths $s_1,s_2,s_3$ trilinear interpolation of the corner values has the error at most $`\sum_is_i^2\sup(\partial_i^2\Phi)_+/8`$. The program encloses the pure second derivatives of the *whole* function, so that the terms can cancel. With the three products $a,b,f$ of a face, $D=1+2abf-a^2-b^2-f^2$, $d=\sqrt D$, $e=bf-a$ and $S=1/(1-a^2)$, the derivatives with respect to $a$ are

```math
\alpha_a'=-\frac1d,\quad\alpha_a''=\frac e{d^3},\qquad\alpha_b'=\frac{(f-ab)S}d,\quad\alpha_b''=\frac{(2af-b(1+a^2))S^2}d-\frac{\alpha_b'e}{d^2},
```

```math
d'=\frac ed,\quad d''=-\frac{(1-b^2)(1-f^2)}{d^3},\qquad(\sqrt S)'=aS^{3/2},\quad(\sqrt S)''=(1+2a^2)S^{5/2},
```

```math
A''=\frac{3A}{(2+2a)^2},\quad B''=\frac{3B}{(2-2a)^2},\qquad\Bigl(\frac zd\Bigr)''=\frac{z''}d+\frac{z-2z'e}{d^3}+\frac{3ze^2}{d^5},
```

where $z$ is the numerator of the weak terms. The quadratic form contributes $-2(h')^TKh'-2(Kh)\cdot h''$. The minimum of $D$ on a cell is attained at a corner because $D$ is concave in each variable. Its maximum is at most the largest corner value plus $\sum s_i^2/4$, and at most 1.

**The shifted determinant.** On the cell the expression of item 1 differs from its trilinear interpolant by $\varrho\sum_i(t_i-l_i)(u_i-t_i)\le\varrho\sum s_i^2/4$. So the weights of the corners at a point of the domain satisfy a linear inequality: the weighted mean of the corner values plus $\varrho\sum s_i^2/4$ is nonnegative. The minimum of the interpolant under this inequality is attained at a corner that satisfies it, or on a segment between two corners at the point where equality holds.

A priority queue subdivides the cell with the smallest bound into eight parts. At every time the minimum of all current bounds is valid. The functions of one variable, for the 153 pairs that are no edges, are treated in the same way by bisection. The numbers `depth` and `tol` of a leaf control where the program stops. They do not influence the validity.

**Arithmetic.** [interval.hpp](../Certificates/kernels/interval.hpp) assumes IEEE double precision with rounding to nearest, without contraction and without fast math. Every result $v$ is widened by $(1+|v|)2^{-50}$. The rounding error of an operation is at most $2^{-53}|v|$, so this covers it, the rounding of the widening, and underflow. Angles are computed as $\frac\pi2-\arctan((a-bf)/d)$ with three halvings of the argument and the alternating series up to degree 23, with the remainder below $10^{-16}$.

### 2.3 Kind P: degrees up to 11

The matrices $`(P_l(t_{ij}))_{ij}`$ are positive semidefinite for every degree $l$. Kind P uses $l=1,\dots,11$ with 12, 10, 9, 9, 7, 6, 5, 4, 3, 2 and 1 rows. The rest is as in kind Q.

### 2.4 Kind T: the balance of forces

At a minimizer the tangential force at every point is zero. For an ordered pair $i,j$ the product of the equation at $x_i$ with $x_j$ is

```math
0=g(w)(1-w^2)+\sum_{k\ne i,j}g(v)(u-wv),\qquad w=t_{ij},\ v=t_{ik},\ u=t_{jk},\ g(t)=(2-2t)^{-3/2}.
```

A real multiple $r$ of the right side can be added to the energy. The terms depend on three products, and $i,j,k$ need not be a face. They are bounded below by functions of one product. Let $q,U_0,V_0$ be centers for $w,u,v$, $G=g(V_0)$, and $\lambda,\mu\gt0$. Then

```math
\begin{aligned}r\,g(v)(u-wv)\ \ge\ &r\,g(v)(U_0-qv)-\tfrac{|r|}2\bigl(\lambda(g(v)-G)^2+\mu(vg(v)-V_0G)^2\bigr)\\&+rG(u-U_0)-\tfrac{|r|}{2\lambda}(u-U_0)^2-rV_0G(w-q)-\tfrac{|r|}{2\mu}(w-q)^2 .\end{aligned}
```

*Proof.* For $r\ne0$ the difference of the two sides is

```math
\frac{|r|}2\left[\Bigl(\sqrt\lambda(g(v)-G)+\operatorname{sgn}(r)\frac{u-U_0}{\sqrt\lambda}\Bigr)^2+\Bigl(\sqrt\mu(vg(v)-V_0G)-\operatorname{sgn}(r)\frac{w-q}{\sqrt\mu}\Bigr)^2\right].\qquad\blacksquare
```

So one multiple of the force identity becomes a sum of functions of single products, which are added to the functions of the pairs. Each of them has the form $s_0(t)+g(t)s_1(t)+g(t)^2s_2(t)$ with quadratic polynomials $s_0,s_1,s_2$. With $A=1/(2-2t)$ its second derivative is

```math
s_0''+g(s_1''+6As_1'+15A^2s_1)+g^2(s_2''+12As_2'+48A^2s_2).
```

[force.hpp](../Certificates/kernels/force.hpp) computes the coefficients. A leaf of this kind excludes a box for stationary configurations only. This is enough, because minimizers are stationary.

### 2.5 Leaves with an additional function

Steps 4.6 and 4.7 exclude the part of a box where $\psi(x)\le0$ or $\psi(x)\lt0$, for a function $\psi$ that is linear in the products. At the leaves of such a tree $w\psi$ with a number $w\gt0$ is added to $\kappa(E-U)$. A positive lower bound for the sum shows $\psi(x)\gt0$ for every minimizer in the box of the leaf. This inequality is also used to tighten the boxes. A relabelled minimizer need not satisfy it. So these trees do not contain the cuts `B` and `S` of the next section.

## 3. Trees

A tree excludes a box. The formats are described in [leaves.py](../Certificates/kernels/leaves.py). After every cut the box is tightened with the rules of Section 1.

* **Cut `C`.** A product $t$ of the box and a number $v$. The left subtree treats $t\lt v$, the right subtree $t\ge v$.
* **Cut `B`.** The left subtree is the same. Let $g$ run through the automorphisms of $T$ that map the box to itself. If one of the images of the pair $t$ has a product below $v$, then a relabelling of the minimizer by $g$ gives a minimizer in the same box with $t\lt v$, and the left subtree applies. Otherwise all images have products $\ge v$, and the right subtree uses all these inequalities. No symmetry of the minimizer is assumed. This cut is only possible if the tree uses no further assumption about the minimizer apart from the box. The program checks this.
* **Simultaneous cut `S`.** Several edges are compared with the same $v$. Every choice of the edges below $v$ gives a box, and one representative of each orbit under the symmetries of the box is enough. The same restriction as for `B` applies.
* **Leaf.** A leaf inequality has a positive lower bound on the box.

Most files also contain SHA-256 digests of the first boxes of the trees. They are only a protection against mistakes in the bookkeeping.

## 4. Three completions

The program is [completions.py](../Certificates/part3_contact_graphs/completions.py), the certificate `completions.xz`. The completions are numbered from 0 to 24 as in cases.json.

For each completion the certificate has a list of cuts. A cut shows that $t\lt v$ (or $t\ge v$) is impossible for every minimizer with the completion $T$, in every labelling. So the opposite inequality holds for all images of the pair under automorphisms of $T$. The remaining box is tightened, and the next cut starts from it. After the cuts a tree excludes the rest in 22 cases.

The completions 3, 7 and 8 are left, with the boxes in [boxes.json](../Certificates/part3_contact_graphs/boxes.json). The certificate has 3,815 leaves.

## 5. Contact graphs on the three completions

The program is [assignments.py](../Certificates/part3_contact_graphs/assignments.py). Let $G$ be the contact graph. It differs from $T$ by a set $S$ of *changes*: weak edges, which are in $T$ but not in $G$, and omitted diagonals of crossings, which are in $G$ but not in $T$. Let $W$ and $M$ be their numbers. A pair can change only if its interval in boxes.json contains $.44$.

**Impossible combinations.** `changes.xz` contains 564 sets $A$ with trees that exclude the box in which all changes of $A$ happen, whatever the other pairs are. The images of $A$ under the symmetries of the box are impossible too.

**Enumeration.** The function `possible` lists all sets $S$ that satisfy the following necessary conditions.

* Different changes use different faces of $T$: the added diagonals lie in disjoint pairs of faces (step 2.6). A crossing requires a listed retained diagonal, whose interval allows $t_e\ge t_q$ and $t_e\lt.6594$, and four sides that can be contacts.
* $W+M\le7$, $W+2M\le10$, $M\le5$ (step 1.9). The graph $R$, which arises from $T$ by deleting the weak edges and the retained diagonals, has all degrees at least 3.
* The degrees of $G$ lie between 4 and 7, and at most eight of them are 4 or 7 (step 1.5).
* The two points of an omitted diagonal have exactly two common contacts (step 1.4).
* $S$ contains none of the impossible combinations.

This gives 1,258, 288 and 903 sets for the completions 3, 7 and 8.

**Single exclusions.** For a set $S$ let the box of $S$ be the box in which exactly the changes $S$ happen. All 210 pairs are on their side of $.44$. Now the common contacts of any two points are known. Without a common contact a product lies below $.02$ or above $.60$ (steps 1.2 and 1.10). For the other pairs that are no contacts Section 1.3 applies to sets of common contacts. `assignments.xz` contains 657 trees that exclude such boxes, one for each orbit. The remaining sets form 214, 83 and 93 orbits, together 390. [assignments.json](../Certificates/part3_contact_graphs/assignments.json) lists one representative for each. In the following a *row* is a pair case/index, for example 3/77.

`changes.xz` and `assignments.xz` have 3,190 leaves.

## 6. Exclusion of 327 rows

The program is [exclusions.py](../Certificates/part3_contact_graphs/exclusions.py). The files `excluded3.xz`, `excluded7.xz` and `excluded8.xz` contain a tree for each of 327 rows, which excludes the box of the row. They have 15,605 leaves of the kinds L, H and Q. The other 63 rows are 27 rows of the completion 3, 12 of 7 and 24 of 8.

## 7. Crossings

The program is [crossings.py](../Certificates/part3_contact_graphs/crossings.py). Let two contacts cross, with products $u\ge v\ge a$. The four sides of the quadrilateral are contacts (step 1.4).

**Lemma.** All four sides have products above $.4649$, and $u\lt.659054$, $v\lt.545743$. If there are two crossings whose quadrilaterals have one common side and different diagonals, then all sides are above $.4695$, the common side is above $.5636$, and $u\lt.655751$, $v\lt.544190$.

*Proof.* Let $`w(t)=\bigl((t-a)_+/(b-a)\bigr)^{12}`$. By step 1.10 the sum of $w$ over all pairs is below $2.081$. Here $R$ has no pentagon, by step 2.6.

*Sides.* The two arcs meet at a point $y$. It is a normalized convex combination of the end points of each arc, with weights $(1\pm\xi)/2$ and $(1\pm\eta)/2$. Put $p=(1+u)/2$ and $q=(1+v)/2$. The product of the two unnormalized combinations is

```math
K=\sqrt{(p+(1-p)\xi^2)(q+(1-q)\eta^2)},
```

and it is also the mean of the products of the four sides with the weights $\alpha,\beta,\gamma,\delta=(1\pm\xi)(1\pm\eta)/4$. Choose the order of the end points such that a given side has the weight $\alpha=(1+\xi)(1+\eta)/4$, let $\beta,\gamma$ be the weights with mixed signs and $\delta$ the last one. Put $m=(\xi+\eta)/2$, $z=(\xi-\eta)^2/4$, $P=.72$, $C=.28$ and $J=P+Cm^2$. Since $p,q\ge P$,

```math
K^2\ge J^2+2C(P-Cm^2)z+C^2z^2 .
```

In particular $J\le K\lt b$, so $|m|\lt.51$. Then $C(P-Cm^2)\gt.22J$ and $K\ge J+.22z$.

Suppose the given side has a product at most $s$, and let $V$ be the sum of $w$ over the other three sides. With $K_1=J+.22z-a-\alpha(s-a)$ Hölder's inequality gives, if $K_1\gt0$,

```math
K_1^{12}\le(b-a)^{12}\,V\,\bigl(\beta^{12/11}+\gamma^{12/11}+\delta^{12/11}\bigr)^{11},\qquad\beta^{12/11}+\gamma^{12/11}\le\bigl((\beta+\gamma)^{10}(\beta^2+\gamma^2)\bigr)^{1/11}.
```

With $e=1-m^2+z$ one has $4\alpha=(1+m)^2-z$, $4\delta=(1-m)^2-z$, $4(\beta+\gamma)=2e$ and $16(\beta^2+\gamma^2)=2(e^2+4z)$. So this is a lower bound for $V$ that depends on $m$ and $z$ only. The program `required` proves the following bounds by subdivision of the rectangle $|m|\le.51$, $0\le z\le1$ with integers.

| Assumption: one side has a product at most | Then for the other three sides |
|---|---|
| $.4649$ | $V\gt2.081$ |
| $.4695$ | $V\gt2.0235$ |
| $.5636$ | $V\gt1.0405$ |
| $.7915$ (always true) | $V\gt.0575$ |

The first line proves the bound for one crossing. If there are two crossings with a common side, the three other sides of one of them need more than $.0575$. So less than $2.0235$ is left for the other one, and the second line applies. If the common side were at most $.5636$, both triples of other sides would need more than $1.0405$, together more than $2.081$.

*Diagonals.* By step 1.10 the four sides need at least $4w(\sqrt{(1+u)(1+v)}/2)$. The number $4w(\sqrt{(1+u)(1+v)}/2)+w(u)+w(v)$ is increasing in $u$ and in $v$. The program `diagonals` evaluates it at $(u,v)=(.659054,.44)$ and $(.545743,.545743)$, where it exceeds $2.081$, and at $(.655751,.44)$ and $(.544190,.544190)$, where it exceeds $2.0235$. $\blacksquare$

## 8. Common labels

The program is [labels.py](../Certificates/part3_contact_graphs/labels.py). [labels.json](../Certificates/part3_contact_graphs/labels.json) contains a set $\mathcal C$ of 54 pairs of the labels $0,\dots,20$, three quadrilaterals with the diagonals

```math
\lbrace1,5\rbrace,\lbrace0,2\rbrace\qquad\lbrace7,16\rbrace,\lbrace11,17\rbrace\qquad\lbrace16,20\rbrace,\lbrace17,19\rbrace,
```

and for each of the 63 rows a bijection from these labels to the labels of the completion. The program checks for every row that in these labels

* the completion $T$ consists of $\mathcal C$ and of one diagonal of each quadrilateral,
* the pairs of $\mathcal C$ are contacts, and every other contact is one of the six diagonals.

So the contact graph of a row is described by a word of six symbols, one for each diagonal in the order above: 1 for a contact, 0 otherwise. The 63 rows have 33 different words.

**Result of Part 3.** Every global minimizer has a labelling and a row of [rows.json](../Certificates/part3_contact_graphs/rows.json) such that its 210 products lie in the intervals of the row, the 54 pairs of $\mathcal C$ are contacts, and among the other pairs exactly the diagonals marked in the word are contacts. This holds for every labelling in which the minimizer has the completion and the contact graph of the row. The intervals are those of the box of the row, tightened with the bounds of Section 7 at its crossings. No row has more than two crossings. If there are two, their quadrilaterals have a common side.
