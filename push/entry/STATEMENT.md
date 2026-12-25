# What the exact certificate checker proves

[check16.py](check16.py) reads a certificate of the format `N16-typed-cert-1` and computes a rational number $B$. This note states what $B$ means, proves it, and
describes the format. It is the note `STATEMENT.md` that the program refers to. All certificates of this repository have one point per class (`class_sizes` is a
list of 21 ones), and only this case is treated. [check4.py](../../fourpoint/check4.py) adds clusters of four points, see [fourpoint/PROOF.md](../../fourpoint/PROOF.md).

Throughout $f(t)=(2-2t)^{-1/2}$, and $T_d$, $P_l$ are the Chebyshev and Legendre polynomials.

## Theorem 1

A certificate names for every pair $i<j$ of $\lbrace0,\dots,20\rbrace$ a rational interval $[l_{ij},h_{ij}]$ with $h_{ij}<1$ and a polynomial $e_{ij}$ with rational coefficients.
Let $y_0,\dots,y_{20}\in\mathbb R^3$ be unit vectors whose products $t_{ij}=y_i\cdot y_j$ satisfy $l_{ij}\le t_{ij}\le h_{ij}$ for all pairs. Then

```math
\sum_{i<j}\bigl(f(t_{ij})+e_{ij}(t_{ij})\bigr)\ \ge\ B .
```

Nothing else has to be assumed about the certificate. Whatever numbers it contains, the $B$ computed from them is a valid bound. The program only refuses files that do
not have the format. All arithmetic is exact (integers and rationals).

## The data

A dyadic matrix `{"e": E, "m": rows}` stands for the integer matrix `rows` divided by $2^E$. The box coordinate of a pair is $x_{ij}\in[-1,1]$ with
$t_{ij}=m_{ij}+r_{ij}x_{ij}$, $m_{ij}=(l_{ij}+h_{ij})/2$, $r_{ij}=(h_{ij}-l_{ij})/2$.

| Field | Contents |
|---|---|
| `pairs`: `a,b` | the pair $i<j$ |
| `lo,hi` | $l_{ij},h_{ij}$ |
| `extra` | coefficients of $e_{ij}$ in powers of $t$ |
| `s0,s1` | rationals with $0<s_0<s_1$, $s_0^2\le2-2h_{ij}$, $s_1^2\ge2-2l_{ij}$ (checked). So $\sqrt{2-2t}\in[s_0,s_1]$ on the interval |
| `shares[h]` | Chebyshev coefficients of a polynomial $p_{ij}^{h}(x_{ij})$ for each third label $h$ |
| `minor.lo`, `minor.hi` | matrices $V_\pm$, rows indexed by the Chebyshev degree in the variable $\xi$ below |
| `roots`: `a,k,feats,Y` | root $r$, order $k$, a list of features, and a matrix $Y$ with one row per feature. $F_{rk}=YY^T\succeq0$ |
| | A feature `[j,d]` is the function $T_d(x_{rj})$ of the label $j\ne r$. The feature `["g"]` (order 0 only) is the constant 1 for every label |
| `zonal`: `n,V` | degree $n\ge1$ and a matrix $V$ with 21 rows. $C^{(n)}=VV^T\succeq0$ |
| `triples`: `t`, `blocks` | a triple $a<b<c$ and blocks `{w,deg,U}`. The rows of $U$ belong to the products $T_\alpha(x_{ab})T_\beta(x_{ac})T_\gamma(x_{bc})$ with $\alpha+\beta+\gamma\le$ `deg`, ordered by total degree and then lexicographically. The block is the square sum $\sigma=\Vert U^T\phi\Vert^2$ |

The weight `w` of a block is one of the following functions, with $x_0,x_1,x_2$ the coordinates $x_{ab},x_{ac},x_{bc}$ and $u,v,w$ the products $t_{ab},t_{ac},t_{bc}$:
`one` $=1$, `lo`$q$ $=1+x_q$, `hi`$q$ $=1-x_q$, `bp`$q$ $=1-x_q^2$, `det` $=1+2uvw-u^2-v^2-w^2$. Each is nonnegative at the configurations of the theorem, the last one because it is
a Gram determinant.

## Proof

**Rooted forms.** Fix a root $r$. Choose an orthonormal frame of the tangent plane at $y_r$ and let $\zeta(j)\in\mathbb C$ be the coordinate of the projection of $y_j$ to it. Then for $j,h\ne r$,
with $u=t_{rj}$, $v=t_{rh}$, $w=t_{jh}$,

```math
|\zeta(j)|^2=1-u^2,\qquad \mathrm{Re}\bigl(\overline{\zeta(j)}\zeta(h)\bigr)=w-uv .
```

So $Q_k:=\mathrm{Re}\bigl((\overline{\zeta(j)}\zeta(h))^k\bigr)$ satisfies $Q_0=1$, $Q_1=w-uv$, $Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}$, a polynomial in $u,v,w$. Let
$\phi_{rk}(j)$ be the vector of the features at the label $j$ (zero for the features of other labels) and $\rho$ the vector that is 1 on the constant features and 0 otherwise. The vector

```math
S_{rk}=\mathbf 1_{k=0}\,\rho+\sum_{j\ne r}\phi_{rk}(j)\,\zeta(j)^k
```

gives $S_{rk}^\ast F_{rk}S_{rk}\ge0$. Expanding and summing over $k$,

```math
\rho^TF_{r0}\rho+\sum_{j\ne r}\Bigl(2\rho^TF_{r0}\phi_{r0}(j)+\sum_k(1-t_{rj}^2)^k\phi_{rk}(j)^TF_{rk}\phi_{rk}(j)\Bigr)
+2\sum_{j<h}\sum_kQ_k\,\phi_{rk}(j)^TF_{rk}\phi_{rk}(h)\ \ge\ 0. \tag{1}
```

Denote the bracket by $D_r(x_{rj})$ and put $R_{ij}=D_i(x_{ij})+D_j(x_{ij})$. Let $\Phi_{abc}$ be the sum of $\sum_kQ_k\phi^TF\phi$ over the three choices of the root in the triple $abc$.

**Legendre forms.** By the addition formula $`\sum_{i,j}C^{(n)}_{ij}P_n(t_{ij})\ge0`$, that is

```math
\mathrm{tr}\,C^{(n)}+2\sum_{i<j}C^{(n)}_{ij}P_n(t_{ij})\ \ge\ 0 . \tag{2}
```

**Triples.** For $a<b<c$ let

```math
\mathcal P_{abc}=p_{ab}^{c}+p_{ac}^{b}+p_{bc}^{a}-2\Phi_{abc}-\sum_{\text{blocks}}w\,\sigma ,
```

a polynomial in the three box coordinates (function `triple_poly`). Write it in the products of Chebyshev polynomials and let $c_{abc}$ be its constant coefficient minus the sum of the absolute values of all others. Since $|T_d|\le1$
on $[-1,1]$ and the subtracted terms are nonnegative,

```math
p_{ab}^{c}+p_{ac}^{b}+p_{bc}^{a}-2\Phi_{abc}\ \ge\ \mathcal P_{abc}\ \ge\ c_{abc}. \tag{3}
```

**Pairs.** Let (function `pair_poly`)

```math
K_{ij}=\sum_{h\ne i,j}p_{ij}^{h}+R_{ij}-e_{ij}+2\sum_nC^{(n)}_{ij}P_n ,
```

a polynomial in $x_{ij}$. Substitute $t=1-s^2/2$ and $s=\tfrac{s_0+s_1}2+\tfrac{s_1-s_0}2\xi$, $\xi\in[-1,1]$. With $\sigma_\pm(\xi)=\Vert V_\pm^T(T_0(\xi),T_1(\xi),\dots)\Vert^2$ the function `minorant_loss` forms the polynomial

```math
\varrho(\xi)=1-s\,K_{ij}-(1+\xi)\sigma_+(\xi)-(1-\xi)\sigma_-(\xi)
```

and the lower bound $\varrho\ge d$, again the constant Chebyshev coefficient minus the absolute sum of the others. So $1-sK_{ij}\ge d$ for $s=\sqrt{2-2t}$, $t\in[l_{ij},h_{ij}]$, and after division by $s\ge s_0$

```math
f(t_{ij})\ \ge\ K_{ij}-\varepsilon_{ij},\qquad \varepsilon_{ij}=\max(0,-d)/s_0 . \tag{4}
```

**Sum.** Add (4) over all pairs. Use (2) for the Legendre terms, (1) for $\sum_{i<j}R_{ij}=\sum_r\sum_{j\ne r}D_r(x_{rj})$, and (3) for every triple. This gives

```math
\sum_{i<j}(f+e_{ij})(t_{ij})\ \ge\ \sum_{a<b<c}c_{abc}-\sum_r\rho^TF_{r0}\rho-\sum_n\mathrm{tr}\,C^{(n)}-\sum_{i<j}\varepsilon_{ij}\ =:\ B .\qquad\blacksquare
```

## Compressed storage

The files `*.xz` read by [codec.py](codec.py) contain one representative of every orbit of pairs, roots and triples under a list `perms` of relabellings. `codec.expand` writes out all
210 pairs, 21 roots and 1,330 triples, and Theorem 1 is applied to this expanded certificate. No symmetry of the configuration is used, and an error in the list of relabellings could
only produce a useless certificate, not a wrong bound.

## For a formal proof

The finite part of Theorem 1 is: 1,330 polynomials in three variables and 210 in one variable are expanded in Chebyshev products, and the absolute values of their coefficients are added. The analytic part is the
positivity of the two kinds of forms (1), (2), of the Gram determinant, and the bound $|T_d|\le1$. The square roots $s$ only enter through the rational interval $[s_0,s_1]$.
