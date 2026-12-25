# Proof of the last step: the 50 remaining boxes

This note contains the complete argument for the programs of this folder. [README.md](README.md) has the tables of cells and balls and the replay, [../PROOF.md](../PROOF.md) the whole chain.

**Notation.** $Y=(Y_0,\dots,Y_{20})$ are unit vectors in $\mathbb R^3$, $t_{ij}=Y_i\cdot Y_j$, $f(t)=(2-2t)^{-1/2}$, $E(Y)=\sum_{i<j}f(t_{ij})$, $U=167.6416224$. For a table $c$ of 21 vectors
let $d(Y,c)=\min_{O\in O(3)}\Vert YO-c\Vert_F$ and $\delta_c(Y)^2=\sum_{i<j}(t_{ij}-c_i\cdot c_j)^2$. Tables are integer files, and a table means the unit vectors obtained by normalizing each row.
A relabelling $p$ acts by $`(Y\circ p)_i=Y_{p(i)}`$. Energy, $d$ and $\delta$ do not change if $Y$ and $c$ are relabelled by the same $p$.

## 0. What is used from the earlier stages

* **(I1)** Let $Y$ be a global minimizer. After a relabelling, its 210 products lie in one of the 50 boxes of [certificates/rows.json](certificates/rows.json). For every pair of crossing diagonals of a row
  (0–2 and 1–5, 7–16 and 11–17, 16–20 and 17–19) that are both contacts, i.e. have product at least $.44$, both products are below $.5$.
* **(I2)** If $E(Y)\le U$ and $d(Y,Z)\le.24499$ or $\delta_Z(Y)\le.6462$, then $E(Y)\ge E(X_\ast)$, with equality only if $Y$ equals the certified stationary configuration $X_\ast$ up to an orthogonal map and a relabelling.
  Here $Z$ is the table [../bridge/saddle.txt](../bridge/saddle.txt). This holds for every configuration, not only for minimizers.

(I2) is the union of three results: $E(Y)>U$ for $.162\le d(Y,Z)\le.24499$ ([../gate/README.md](../gate/README.md), section "Proof of the annulus"), the passage from $d(Y,Z)\le.162$ to the two copies of the candidate
([../extend21/README.md](../extend21/README.md), Section 1), and the comparison near these copies ([../push/stationary/README.md](../push/stationary/README.md), result 1, and [../local/PROOF.md](../local/PROOF.md)).
The candidate table $P$ satisfies $E(X_\ast)\le E(P)<U$.

## 1. Four-point certificates

[check4.py](check4.py) extends Theorem 1 of [../push/entry/STATEMENT.md](../push/entry/STATEMENT.md) by clusters of four points. The notation $l_{ij},h_{ij},x_{ij},e_{ij}$, $\mathcal P_T$ for the 1,330 triples $T$, and $B$ is taken from there.

**Data.** A cluster file (`four-point-clusters-1`) has a list $G$ of relabellings (`permutations`) and a list of clusters. A cluster has four labels $a<b<c<d$ (`v`), and blocks `{w,deg,F}`. The six box coordinates
$x=(x_{ab},x_{ac},x_{ad},x_{bc},x_{bd},x_{cd})$ are numbered 0 to 5, and $\phi$ is the vector of all products $T_{e_0}(x_0)\cdots T_{e_5}(x_5)$ of total degree at most `deg`, ordered by total degree and then lexicographically.
`F` is an integer matrix with a power of two as denominator, one row per square. The weight `w` is `one` $=1$, `["box",e]` $=1-x_e^2$, or `["minor",[i,j,k]]`, the $3\times3$ Gram determinant of three of the four points. `q` is an
optional polynomial multiplier for the $4\times4$ Gram determinant $D$ of the cluster.

**Theorem 2.** Assume that every $p\in G$ preserves the intervals, $l_{p(i)p(j)}=l_{ij}$ and $h_{p(i)p(j)}=h_{ij}$. Let $Y$ have $l_{ij}\le t_{ij}\le h_{ij}$ for all pairs. Then
$\sum_{i<j}(f+e_{ij})(t_{ij})\ge B'$ for the number $B'$ computed by `check4.verify`.

*Proof.* For a cluster $c$ put $P_c=\sum_{\rm blocks}w(x)\thinspace|F\phi(x)|^2+q\thinspace D$. At a configuration with products in the box the weights are nonnegative and $D=0$, because four vectors in $\mathbb R^3$ are dependent. So $P_c\ge0$.
Expand $P_c$ in the products of Chebyshev polynomials. A term that involves only the three coordinates of a triple $T\subset c$ is assigned to the first such triple in the order $abc,abd,acd,bcd$. This gives
$P_c=\sum_{T\subset c}h_{c,T}+r_c$, where $r_c$ collects all other terms. As $|T_e|\le1$, $|r_c|\le\Vert r_c\Vert_1$, the sum of the absolute values of its coefficients. Hence $\sum_{T\subset c}h_{c,T}\ge-\Vert r_c\Vert_1$.

Apply this to $Y\circ p$ for $p\in G$, whose products lie in the same intervals and whose box coordinates are $x_{p(i)p(j)}$, and average over $G$. If $H_T$ denotes $|G|^{-1}$ times the sum of all $h_{c,T'}$ transported to $T=p(T')$, then

```math
\sum_TH_T\ \ge\ -\sum_c\|r_c\|_1 .
```

Now write $\mathcal P_T=(\mathcal P_T-H_T)+H_T$ in (3) of STATEMENT.md and bound $\mathcal P_T-H_T$ from below by its constant Chebyshev coefficient minus the absolute sum of the others. All other steps are unchanged, and

```math
B'=\sum_T\bigl(\text{lower bound of }\mathcal P_T-H_T\bigr)-\sum_r\rho^TF_{r0}\rho-\sum_n\mathrm{tr}\,C^{(n)}-\sum_{i<j}\varepsilon_{ij}-\sum_c\|r_c\|_1.\qquad\blacksquare
```

$G$ need not be a group, and no symmetry of $Y$ is assumed. Everything is computed with rational numbers. [independent_check.py](independent_check.py) computes the same number $B'$ in another basis with other code.

## 2. The cells

[certificates/envelope.json](certificates/envelope.json) contains a box $\mathcal D$ of 210 intervals (millionths, pairs in lexicographic order) and eight relabellings that preserve it. A **cell** of
[certificates/cells.json](certificates/cells.json) consists of a list `permutations` (containing the identity), some intervals `box`, and a list of balls. Its domain is

```math
C=\{Y:\ t_{ij}\in\mathcal D_{ij}\ \text{for all pairs},\ t_{p(i)p(j)}\in[a,b]\ \text{for every entry }(i,j)\mapsto[a,b]\text{ of box and every }p\in\text{permutations}\}.
```

A ball is a table $c$ (`table`), a relabelling $q$ (`relabel`), a rational $\lambda>0$ and a radius $r$ (`radius`). It refers to the table $c\circ q$, whose products are $c_{q(i)}\cdot c_{q(j)}$.

**Proposition 3.** Let $Y\in C$ and $E(Y)\le U$. Then $\delta_{c\circ q}(Y)<r$ for one of the balls of the cell. If the cell has no ball, then $E(Y)>U$ on $C$.

*Proof.* `verify_cells.py` checks the following with exact arithmetic. The intervals of the certificate contain those of $C$. The added polynomials satisfy
$e_{ij}(t)=-\sum\lambda\thinspace(t-c_{q(i)}\cdot c_{q(j)})^2$ up to an error in the coefficients. The sum $\eta$ of the absolute errors over all coefficients and pairs, plus $10^{-15}$ for the rounding of the products of the tables, bounds the difference of the two sides, because $|t|\le1$. Finally

```math
\mu:=\sum\lambda r^2-(U-B'+\eta)>0 .
```

By Theorem 2, $E(Y)-\sum\lambda\thinspace\delta_{c\circ q}(Y)^2\ge B'-\eta$. If $E(Y)\le U$ and all $\delta_{c\circ q}(Y)\ge r$, the left side is at most $U-\sum\lambda r^2$, a contradiction to $\mu>0$. $\blacksquare$

Two cells (1rS-a1′ and 1rS-a2′) use the certificate of another cell after a relabelling `via` $=p$. Then the certificate is applied to $Y\circ p$, whose intervals $\mathcal D$, `box` transported by $p$ are compared with those of the certificate, and the conclusion holds for
$Y\circ p$. The program checks that $r$ never exceeds the radius proved in Section 4 or in (I2): $.6462$ for $Z$, $.6195$ for $T$ and the values of the table in README.md for the others.

## 3. Coverage

**Proposition 4.** Every configuration in one of the 50 boxes of (I1), with the additional bound $.5$ for crossing contacts, lies in $C\circ p$ for a cell $C$ and one of the eight relabellings $p$ that preserve $\mathcal D$.

*Proof.* `verify_cover.py`, with rational interval endpoints. It checks that the eight relabellings preserve $\mathcal D$, that every row is contained in $\mathcal D$, and that the contact word of a row (six symbols for the six diagonals) agrees with its intervals. For a row it then
looks for an image of a cell whose intervals contain those of the row. If there is none, it cuts the row at an endpoint of an interval of some image and treats the two closed parts in the same way (depth at most 14). $\blacksquare$

The intervals of [certificates/rows.json](certificates/rows.json) are those of `core/states.py` for the rows of `bend/live.json`. [mkrows.py](mkrows.py) writes this file and [verify_rows.py](verify_rows.py) compares it with the earlier stage.

**Remark.** The coverage does not use the individual intervals. It holds for the larger boxes that only record the envelope $\mathcal D$, the contact word, and the bound $.5$ at crossings ([verify_words.py](verify_words.py)).

## 4. The balls

**Proposition 5.** Let $c$ be one of the tables $T$ ([../push/stationary/second.txt](../push/stationary/second.txt)), W1, W2, V1, …, V6 ([tball/](tball)), and $R_c$ the number of this table.

| | T | W1 | W2 | V1 | V2 | V3 | V4 | V5 | V6 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $R_c$ | .23499 | .22499 | .21499 | .18999 | .21199 | .22499 | .21999 | .21999 | .22499 |
| $r_c$ | .6195 | .5931 | .5674 | .5015 | .5594 | .5936 | .5804 | .5802 | .5937 |
| grid matrices | 8,217 | 6,756 | 5,586 | 2,469 | 3,945 | 4,117 | 4,933 | 5,476 | 3,689 |
| boxes for (8) | 1,520 | 612 | 388 | 308 | 558 | 644 | 519 | 663 | 562 |

If $d(Y,c)\le R_c$, then $E(Y)>U$ or $d(Y\circ q,Z)\le.24499$ for some relabelling $q$. The same conclusion holds if $\delta_c(Y)\le r_c$.

The programs are [tball/annulus_T.py](tball/annulus_T.py) for $T$ and [tball/annulus_B.py](tball/annulus_B.py) for the others. The second kind may also end in the ball $d(Y\circ q,T)\le.23499$, which is settled by the first. They use Arb balls with 120 bits. The proof follows
[../gate/README.md](../gate/README.md), section "Proof of the annulus", which in turn uses the polynomial comparison of [../extend21/README.md](../extend21/README.md), Sections 1 and 2. Here is the whole argument with all changes.

**Alignment.** Let $X$ be the normalized table, $\varrho$ a number with $X^TX\succ\varrho I$ (checked, `GMIN`, for $T$ the number 6.98). Align $Y$ so that $X^TY\succeq0$, and put $u=Y-X$, $|u|=d(Y,X)$. As in [../local/PROOF.md](../local/PROOF.md), with $S=|u|^2$ and $\delta=\delta_X(Y)$ one has
$S\le3\delta^2/\varrho$ and $S(\varrho-S/2)\le\delta^2$. The program checks $3r_c^2/\varrho<\varrho$ and $r_c^2<R_c^2(\varrho-R_c^2/2)$. As $S(\varrho-S/2)$ increases for $S<\varrho$, $\delta\le r_c$ implies $|u|\le R_c$. Moreover $Wu:=\sum_iX_i\times u_i=0$.

**Coordinates.** The stored basis (`anchor_*.xz`, integers in units of $10^{-13}$) gives matrices $\mathsf Y$ (63 × 3, the soft directions) and $M$ (63 × 57, 36 tangential directions and the 21 radial ones). The program projects them to $\ker W$ and checks
$.9999999\thinspace I\prec[\mathsf Y,M]^T[\mathsf Y,M]\prec1.000001\thinspace I$. So $[\mathsf Y,M]$ is a basis of $\ker W$, and $u=\mathsf Yy+Mv_0$ with $|y|^2+|v_0|^2\le R^2$, $R=R_c+10^{-5}$, since $R_c^2<.9999999R^2$ is checked. With the diagonal matrix $\Lambda$ of stored weights let $Z_h=M\Lambda^{-1/2}$. For a stored polynomial map $\sigma$ (degrees 2 to 4) write

```math
u=p(y)+Mv=p(y)+Z_hz,\qquad p(y)=\mathsf Yy+M\sigma(y),\quad v=v_0-\sigma(y),\quad z=\Lambda^{1/2}v .
```

**Comparison.** For any choice of the auxiliary polynomials $\alpha(y)$ (210 components) and $\mathsf r(y)$ (21 components), Section 1 of extend21 gives $E(Y)-E(X)\ge g_0\cdot u+\mathcal P(u)$ with the spherical gradient $g_0$ of $E$ at $X$ and an explicit polynomial $\mathcal P$. The
tables W and V are not stationary, so $g_0$ is kept: it contributes $g_0\cdot p(y)$ to the part without $z$ and $Z_h^Tg_0$ to the part linear in $z$. For $T$ the program uses $|g_0|<10^{-11}$ instead. Expanding in $z$,

```math
E(Y)-U\ \ge\ P_0(y)+G(y)\cdot z+z^T\bigl(H_0'+A_2(y)\bigr)z+(\text{cubic, quartic and quintic terms in }z), \tag{5}
```

where $P_0$ includes $E(X)-U+g_0\cdot p(y)$ and $H_0'=Z_h^TH_0Z_h$. The cubic and quartic terms are written with $V=v\otimes z$ and the matrix $\mathcal L$ of gate/README.md as $2z^TC_wV+z^TA_3(y)\mathcal LV+V^T\mathcal L^TJ_0\mathcal LV$, with $a_0=.22$ and $b_0=.45$ in $J_0$. The file `transverse_*.xz` proposes the
splitting $C_w$ of the pure cubic (units $10^{-8}$). The program corrects it so that the cubic form is reproduced exactly.

**Losses.** For homogeneous parts, a polynomial $\sum_gc_gy^g$ of degree $j$ is bounded by $\Vert(c_g/\sqrt{\binom jg})_g\Vert\thinspace|y|^j$. With this the program bounds: the parts of $A_2$ of degree 7 to 12, the parts of $A_3\mathcal L$ of degree 5 to 8, the correction $\sigma$, and for every pair the quintic term together with the mixed term
$gx^3$ as in gate/README.md, "Pairwise error and tails". The constants are floating-point estimates multiplied by 1.01 or 1.02, and **each of them is then verified in ball arithmetic**. Over 500 intervals of $|y|$ all losses together are at most $\ell|z|^2$ with the number $\ell$ printed as "Maximum scalar loss".

**Elimination.** Add $\gamma(|v_0|^2+|y|^2-R^2)|z|^2\le0$ with $\gamma=12$ ($\gamma=10$ for $T$). The part in $V$ becomes the matrix $B_4=\gamma I+\mathcal L^TJ_0\mathcal L$. It is positive definite because $\gamma J_0^{-1}+\mathcal L\mathcal L^T$ has 210 negative and 231 positive eigenvalues, which the program verifies by a
Schur complement (`complement`). Completing the square in $V$ leaves a symmetric polynomial matrix $Q(y)$ of order 57 and degree at most 8, with 165 coefficients, and

```math
E(Y)-U\ \ge\ P_0(y)+G(y)\cdot z+z^T\bigl(Q(y)-\gamma R^2-\ell\bigr)z . \tag{6}
```

**Grid.** Let $\kappa=\gamma R^2+\alpha+.001+\ell+\epsilon$ with $\alpha=.022$, where $\epsilon=3s^2K/8$ is the interpolation error for the step $s=.02$ and $K$ a verified bound for the second derivatives of $Q$ in each coordinate on the ball of radius $R+\sqrt3s$. At every point $y$ of the grid $s\mathbb Z^3$ that is a corner of
a cell meeting $|y|\le R$, the program proves $Q(y)-\kappa I\succ0$ by an interval $LDL^T$ factorization. Points are skipped if the whole box of side $2s$ around them belongs to the known territory (7). On a cell with no skipped corner, multilinear interpolation gives $Q\succ(\kappa-\epsilon)I$. So for all
$y$ outside the known territory

```math
E(Y)-U\ \ge\ P_0(y)+G(y)\cdot z+(\alpha+.001)|z|^2\ \ge\ P_0(y)-\frac{|G(y)|^2}{4\alpha}+.001|z|^2 .
```

**Known territory.** Let $w=c'O-X$ for a relabelled copy $c'$ of $Z$ (or of $T$ in `annulus_B.py`) and an orthogonal matrix $O$. The 40 relabellings that are tried are listed in [tball/perms.json](tball/perms.json). A numerical $O$ is improved by one Newton step in ball arithmetic, its defect is below $10^{-25}$. As $u=\mathsf Yy+Mv_0$,

```math
d(Y,c')^2\le|u-w|^2\le1.000001R^2-2\,y\cdot\mathsf Y^Tw+2\sqrt{R^2-|y|^2}\,|M^Tw|+|w|^2+10^{-12}. \tag{7}
```

If the right side is below $.24499^2$ (for $Z$) or $.23499^2$ (for $T$) for all $y$ in a box, then every $Y$ with soft coordinate in this box is in a certified ball, whatever $v_0$ is.

**Base polynomial.** It remains to see that

```math
P_0(y)-|G(y)|^2/(4\alpha)>0\quad\text{for }|y|\le R\text{ outside the known territory.} \tag{8}
```

This is a polynomial in three variables of degree 32. `center_test` divides the cube into boxes (their numbers are in the table), discards those outside the ball and those in the known territory, and on every other box bounds the polynomial by its Taylor form at the midpoint: value minus the
sum of the absolute values of all other terms.

> **Double precision.** This last evaluation is the only step in this folder where rounded machine numbers decide an inequality. The coefficients are computed in ball arithmetic and their rounding error (below $10^{-16}$) is added. For the evaluation the program subtracts $10^{-11}$ times
> $1+\sum|c_g|(2R)^{|g|}$, between $1.2\cdot10^{-8}$ and $6.5\cdot10^{-8}$. The sums have at most $33^3$ terms, so this exceeds the possible rounding error by a wide margin. The least lower bound found is $1.6\cdot10^{-7}$ after this subtraction.
>
> [tball/base_boxes.py](tball/base_boxes.py) proves (8) again without machine numbers. The files `tball/base_*.xz` contain the polynomial in the variable $y/R$ with integer coefficients in units of $2^{-80}$ and the tree of boxes. The program compares the coefficients with the ball arithmetic values,
> adds all differences to the error, and checks every box with integers.

This proves $E(Y)>U$ outside the known territory. $\blacksquare$

## 5. The theorem

**Theorem.** Assume (I1) and (I2). Every global minimizer of $E$ on 21-tuples of unit vectors equals $X_\ast$ up to an orthogonal map and a relabelling.

*Proof.* A global minimizer $Y$ exists and satisfies $E(Y)\le E(P)<U$. Relabel it as in (I1). By Proposition 4 a further relabelling puts it into the domain $C$ of a cell. As $E(Y)\le U$, Proposition 3 gives a ball with $\delta_{c\circ q}(Y)<r$, so $\delta_c(Y\circ q^{-1})<r$. If $c=Z$ then (I2) applies. Otherwise
Proposition 5 and $E(Y)\le U$ give a relabelling of $Y$ with distance at most $.24499$ from $Z$, and again (I2) applies: $E(Y)\ge E(X_\ast)$ with equality only for the relabelled and rotated copies of $X_\ast$. As $Y$ is a minimizer, equality holds. $\blacksquare$

## 6. For a formal proof

| Part | Stored data | What has to be computed |
|---|---|---|
| Cells | 17 pairs of files in `certificates/` (342 MB) | For each: 1,330 triples and between 630 and 1,368 clusters (after applying the relabellings). A cluster has eleven integer matrices with 84, 28 or 7 columns, whose squares are multiplied out in six variables up to degree 6, then absolute sums of coefficients. Rational arithmetic only, minutes per certificate in Python |
| Coverage | `cells.json`, `rows.json`, `envelope.json` | Comparisons of rational endpoints, 2 seconds |
| Balls | `tball/anchor_*.xz`, `transverse_*.xz`, tables, boxes for (8) | Polynomial matrices of order 57 in three variables, about 45,000 positive definiteness tests of order 57, operator norm bounds. The programs recompute the matrices $Q(y)$ from the stored arrays |
| (I1), (I2) | see [../PROOF.md](../PROOF.md) and [../LEAN.md](../LEAN.md) | |

The analytic facts used here are: the positivity statements of STATEMENT.md, the vanishing of the $4\times4$ Gram determinant, $|T_d|\le1$, the pair inequality $(1-2u)^{-1/2}\ge1+u+\Phi(u,t)$ of extend21 (from $(w-1)^2(w+2)\ge0$), orthogonal Procrustes alignment, multilinear interpolation with a second derivative bound,
and the existence of a minimizer.
