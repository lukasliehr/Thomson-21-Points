# Part 6. The cells, and the theorem

Part 4 puts every global minimizer into one of 55 boxes, statement (I1). Part 5 treats all configurations in nine balls around explicit tables, statement (I2). This part connects them. The 55 boxes are covered by 19 *cells* and their relabellings. On each cell a certificate shows that a configuration with $E\le U$ lies in one of the nine balls.

The programs and certificates are in [Certificates/part6_cells](../Certificates/part6_cells).

| Step | Statement | Section |
|---|---|---|
| 6.1 | A certificate gives a lower bound $B$ for the energy plus one polynomial for each pair | 1 |
| 6.2 | In each of the 19 cells: $E(x)\le U$ implies that $x$ lies in one of the listed balls | 2 |
| 6.3 | The images of the cells cover the 55 boxes | 3 |

**Notation.** $y=(y_0,\dots,y_{20})$ are unit vectors in $\mathbb R^3$, $t_{ij}=y_i\cdot y_j$, $f(t)=(2-2t)^{-1/2}$, $U=167.6416224$. For a relabelling $p$, a permutation of the labels, $`(y\circ p)_i=y_{p(i)}`$. $T_n$ are the Chebyshev and $P_n$ the Legendre polynomials. A *table* is a file of integers that stands for the unit vectors obtained by normalizing its rows. For a table $c$ let $\delta_c(y)^2=\sum_{i\lt j}(t_{ij}-c_i\cdot c_j)^2$.

## 1. Certificates (step 6.1)

*Programs: [certificate.py](../Certificates/part6_cells/certificate.py), and [independent_check.py](../Certificates/part6_cells/independent_check.py) as a second program that must return the same rational numbers.*

A certificate contains for every pair $i\lt j$ a rational interval $[l_{ij},h_{ij}]$ with $h_{ij}\lt1$ and a polynomial $e_{ij}$ with rational coefficients. The *box coordinate* of a pair is $x_{ij}\in[-1,1]$ with $t_{ij}=m_{ij}+r_{ij}x_{ij}$, where $m_{ij}$ is the midpoint and $r_{ij}$ half the length of the interval. The other data are

* rationals $0\lt s_0\lt s_1$ for every pair with $s_0^2\le2-2h_{ij}$ and $s_1^2\ge2-2l_{ij}$, so that $\sqrt{2-2t}\in[s_0,s_1]$ on the interval,
* for every pair and every third label $h$ a polynomial $p_{ij}^h(x_{ij})$, the *share* of $h$,
* for every pair two matrices $V_+$ and $V_-$, whose rows belong to Chebyshev polynomials,
* for every point $r$ and every order $k=0,\dots,3$ a list of *features* and a matrix $Y$ with one row for each feature. Put $F_{rk}=YY^T$. A feature $[j,d]$ is the function $T_d(x_{rj})$ of the label $j$. For $k=0$ the feature $[\mathrm g]$ is the constant 1 for every label,
* for $n=1,\dots,12$ a matrix $V^{(n)}$ with 21 rows. Put $C^{(n)}=V^{(n)}V^{(n)T}$,
* for every triple $a\lt b\lt c$ sums of squares $\sigma=|U^Tb|^2$ with weights $w$. Here $b$ is the vector of the products $T_\alpha(x_{ab})T_\beta(x_{ac})T_\gamma(x_{bc})$ up to some total degree, and $w$ is $1$, one of the functions $1-x^2$ of the three coordinates, or the Gram determinant of the triple,
* *clusters* of four labels $a\lt b\lt c\lt d$ with weighted sums of squares of the same kind in the six box coordinates, where the weights are $1$, $1-x^2$ and the Gram determinants of the four triples, and with a polynomial multiplier $q$ of the $4\times4$ Gram determinant,
* a list $G$ of relabellings that preserve all intervals: $l_{p(i)p(j)}=l_{ij}$, $h_{p(i)p(j)}=h_{ij}$.

**Theorem.** The program computes a rational number $B$ from these data such that

```math
\sum_{i\lt j}\bigl(f(t_{ij})+e_{ij}(t_{ij})\bigr)\ge B
```

for all unit vectors $y_0,\dots,y_{20}$ with $l_{ij}\le t_{ij}\le h_{ij}$ for all pairs.

This holds for any numbers in the file. No property of the certificate has to be assumed or checked apart from its format and the conditions listed above.

*Proof.* **Rooted forms.** Fix a point $r$ and identify the tangent plane at $y_r$ with $\mathbb C$. Let $\zeta(j)$ be the coordinate of the projection of $y_j$. With $u=t_{rj}$, $v=t_{rh}$, $w=t_{jh}$ the numbers $Q_k=\mathrm{Re}\bigl((\overline{\zeta(j)}\zeta(h))^k\bigr)$ satisfy

```math
Q_0=1,\quad Q_1=w-uv,\quad Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1},\qquad|\zeta(j)|^2=1-u^2 .
```

Let $\phi_{rk}(j)$ be the vector of the features at the label $j$, with zeros for the features of other labels, and let $\rho$ be the vector that is 1 at the constant feature and 0 otherwise. The vector $S_{rk}=\mathbf 1_{k=0}\rho+\sum_{j\ne r}\phi_{rk}(j)\zeta(j)^k$ satisfies $S_{rk}^\ast F_{rk}S_{rk}\ge0$. The sum over $k$ gives

```math
\rho^TF_{r0}\rho+\sum_{j\ne r}D_r(x_{rj})+2\sum_{j\lt h}\sum_kQ_k\,\phi_{rk}(j)^TF_{rk}\phi_{rk}(h)\ge0,\tag{1}
```

```math
D_r(x_{rj})=2\rho^TF_{r0}\phi_{r0}(j)+\sum_k(1-t_{rj}^2)^k\phi_{rk}(j)^TF_{rk}\phi_{rk}(j).
```

For a triple $abc$ let $\Phi_{abc}$ be the sum of $\sum_kQ_k\phi^TF\phi$ over the three choices of the root in the triple.

**Legendre forms.** By the addition formula

```math
\mathrm{tr}\,C^{(n)}+2\sum_{i\lt j}C^{(n)}_{ij}P_n(t_{ij})\ge0 .\tag{2}
```

**Clusters.** For a cluster $c$ let $\Pi_c(x)$ be the sum of its weighted squares plus $q$ times the $4\times4$ Gram determinant. The weights are nonnegative at the points of a configuration in the box, and four vectors in $\mathbb R^3$ are linearly dependent. So $\Pi_c\ge0$. Expand $\Pi_c$ in products of Chebyshev polynomials. A term that contains only coordinates of pairs in one of the four triples is assigned to the first such triple. This gives $\Pi_c=\sum_{\tau\subset c}h_{c,\tau}+r_c$. Since $|T_n|\le1$ on $[-1,1]$, the rest $|r_c|$ is at most the sum $\Vert r_c\Vert_1$ of the absolute values of its coefficients. So $\sum_\tau h_{c,\tau}\ge-\Vert r_c\Vert_1$. Apply this to $y\circ p$ for all $p\in G$. Its products lie in the same intervals. The mean over $G$ gives polynomials $H_\tau$ for all triples $\tau$ with

```math
\sum_\tau H_\tau\ge-\sum_c\Vert r_c\Vert_1.\tag{3}
```

$G$ need not be a group, and no symmetry of $y$ is assumed.

**Triples.** For $\tau=abc$ let

```math
\mathcal P_\tau=p_{ab}^c+p_{ac}^b+p_{bc}^a-2\Phi_\tau-\sum w\sigma .
```

Write $\mathcal P_\tau-H_\tau$ in products of Chebyshev polynomials, and let $c_\tau$ be the constant coefficient minus the sum of the absolute values of all others. Since $w\sigma\ge0$

```math
p_{ab}^c+p_{ac}^b+p_{bc}^a-2\Phi_\tau\ \ge\ \mathcal P_\tau\ \ge\ c_\tau+H_\tau .\tag{4}
```

**Pairs.** Let

```math
K_{ij}=\sum_{h\ne i,j}p_{ij}^h+D_i(x_{ij})+D_j(x_{ij})-e_{ij}+2\sum_nC^{(n)}_{ij}P_n .
```

Substitute $t=1-s^2/2$ and $s=\frac{s_0+s_1}2+\frac{s_1-s_0}2\xi$ with $\xi\in[-1,1]$. With $\sigma_\pm(\xi)=|V_\pm^T(T_0(\xi),T_1(\xi),\dots)|^2$ let $d$ be the constant Chebyshev coefficient of the polynomial

```math
1-sK_{ij}-(1+\xi)\sigma_+(\xi)-(1-\xi)\sigma_-(\xi)
```

minus the sum of the absolute values of the others. Then $1-sK_{ij}\ge d$ for $s=\sqrt{2-2t_{ij}}$. Division by $s\ge s_0$ gives

```math
f(t_{ij})\ge K_{ij}-\varepsilon_{ij},\qquad\varepsilon_{ij}=\max(0,-d)/s_0 .\tag{5}
```

**Sum.** Add (5) over all pairs, and use (1) for all points, (2) for all $n$, (4) for all triples and (3). The result is

```math
\sum_{i\lt j}(f+e_{ij})(t_{ij})\ \ge\ \sum_\tau c_\tau-\sum_r\rho^TF_{r0}\rho-\sum_n\mathrm{tr}\,C^{(n)}-\sum_{i\lt j}\varepsilon_{ij}-\sum_c\Vert r_c\Vert_1=:B.\qquad\blacksquare
```

**Storage.** A file contains one representative of every orbit of pairs, points and triples under a list of relabellings. The function `expand` writes out all 210 pairs, 21 points and 1,330 triples, and the theorem is applied to the result. A mistake in the list could only give a useless certificate, not a wrong bound.

**Size of the computation.** For each of the 17 certificates 1,330 polynomials in three variables, 210 in one variable and 175 to 932 polynomials in six variables of degree at most 6 are expanded. Then absolute values of rational numbers are added. The square roots occur only through the rational numbers $s_0,s_1$.

## 2. The cells (step 6.2)

*Program: [cells.py](../Certificates/part6_cells/cells.py). Data: `cells.json`, `envelope.json`, and the 17 pairs of files in `certificates`.*

`envelope.json` contains a box $\mathcal D$ of 210 intervals and eight relabellings that preserve it. These are the automorphisms of the graph $\mathcal C_0$ of Part 4. A *cell* consists of some further intervals $[a,b]$ for pairs, a list of relabellings and a list of balls. Its domain is

```math
\mathcal Q=\bigl\lbrace y:\ t_{ij}\in\mathcal D_{ij}\text{ for all pairs, and }t_{p(i)p(j)}\in[a,b]\text{ for every listed interval of a pair }ij\text{ and every listed }p\bigr\rbrace .
```

A ball is given by a table $c$ from Part 5, a relabelling $q$, a weight $\lambda\gt0$ and a radius $r$. It belongs to the table $c\circ q$. The program checks that $r$ is at most the radius for which (I2) is proved.

**Proposition.** Let $y\in\mathcal Q$ and $E(y)\le U$. Then $\delta_{c\circ q}(y)\lt r$ for one of the balls of the cell. If the cell has no ball, then $E(y)\gt U$ for all $y\in\mathcal Q$. For the two cells 1rS-a1' and 1rS-a2' the statement holds with $y\circ p$ in place of $y$ in the first inequality, where $p$ is the relabelling `via` in cells.json.

*Proof.* The intervals of the certificate contain those of $\mathcal Q$. The added polynomials satisfy $e_{ij}(t)=-\sum\lambda(t-c_{q(i)}\cdot c_{q(j)})^2$ up to an error in the coefficients, where the sum is taken over the balls. Let $\eta$ be the sum of the absolute values of all these errors, plus $10^{-15}$ for the rounding of the products of the tables. By step 6.1

```math
E(y)-\sum\lambda\,\delta_{c\circ q}(y)^2\ \ge\ B-\eta .
```

If $E(y)\le U$ and $\delta_{c\circ q}(y)\ge r$ for all balls, the left side is at most $U-\sum\lambda r^2$. The program checks $\sum\lambda r^2\gt U-B+\eta$, so this is a contradiction. $\blacksquare$

The cells 1rS-a1' and 1rS-a2' use the certificates of the cells 1rS-a1 and 1rS-a2 for the configuration $y\circ p$. The program compares the intervals of $y\circ p$ with those of the certificate.

| Cell | Balls about | Cell | Balls about |
|---|---|---|---|
| Nrr | Z | 1rr-e | all nine tables |
| 0NN, 0NX | T | 1rN-a | B4, B5, B7 |
| NLL | Z, T, B2 | 1rN-b | T, B6 |
| 1LL | none | 1rS-a1, 1rS-a1' | T |
| NrN | Z, B1, B5 | 1rS-a2, 1rS-a2' | B5 |
| NrS | B1 | 1rS-b | T |
| 1rr-a, 1rr-b, 1rr-c, 1rr-d | Z | | |

## 3. Coverage (step 6.3)

*Programs: [rows.py](../Certificates/part6_cells/rows.py) checks that `rows.json` contains exactly the boxes of (I1). [cover.py](../Certificates/part6_cells/cover.py) proves the proposition.*

**Proposition.** Let the products of $y$ lie in one of the 55 boxes of (I1). If the row is marked with `half`, let both products at its crossing be at most $.5$. Then $y\circ p\in\mathcal Q$ for the domain $\mathcal Q$ of a cell and one of the eight relabellings $p$ that preserve $\mathcal D$.

*Proof.* The program uses rational end points. It checks that every row is contained in $\mathcal D$ and that its intervals agree with its contact word. Then it looks for an image of a cell whose intervals contain those of the row. If there is none, it cuts the row at an end point of an interval of some image, and treats the two closed parts in the same way. $\blacksquare$

**Remark.** With the option `--words` the program shows that the individual intervals of a row are not needed. Let $W$ be a contact word, one symbol for each of the six diagonals. Consider the box of all products in $\mathcal D$ for which the 54 pairs of $\mathcal C$ and the diagonals in $W$ are contacts, all other pairs are no contacts, and both products at a crossing are at most $.5$. These boxes are covered for 45 of the 64 words, and the 32 words of the 55 rows are among them.

## 4. The theorem

**Theorem.** Every global minimizer of $E$ on the set of 21-tuples of unit vectors equals $X_\ast$ up to an orthogonal map and a relabelling.

*Proof.* A global minimizer $x$ exists, and $E(x)\le E(P)\lt U$. By (I1) it has a labelling with products in one of the 55 boxes, where the products at the crossing are below $.5$ if the row is marked. By step 6.3 a further relabelling puts it into a cell. By step 6.2 it lies, possibly after another relabelling, in a ball about a relabelled copy of one of the nine tables. Then (I2) gives $E(x)\ge E(X_\ast)$, with equality only if $x$ is a copy of $X_\ast$. Since $x$ is a global minimizer, equality holds. $\blacksquare$
