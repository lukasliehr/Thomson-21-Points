# Stored vectors for the short comparisons

After the enumeration and the [common table](../degrees/PROOF.md), 237,444 triangulations with a vertex of degree eight or at least two of degree seven ("high") and 19,430 others ("low") remain.
All but 79 and 409 of them are excluded by one integer comparison each. The programs `sweep.py`, `low.py`, `late.py` of [../middle](../middle/README.md) find the required vectors with a floating-point
optimizer (AVX-512), check them with integers and discard them. Another processor or compiler may propose other vectors and leave other lists.

This folder **stores one integer vector for each of the 256,386 excluded triangulations**. [check.py](check.py) reads them and evaluates the same integer comparison [verify.cpp](../middle/verify.cpp). It needs no optimizer,
and its result does not depend on the machine. The remaining 79 + 409 records are the lists `m5.g6` and `low3.g6`, which [../certificates.sh](../certificates.sh) treats with its own stored vectors.

## The family inequality

The complete inequality is stated here in one place. Its parts are proved in the notes named in the last column of the table below.

**Setting.** $T$ is a 4-connected triangulation of the sphere with 21 vertices, 57 edges, 38 faces and degrees $D_i\in\lbrace4,\dots,8\rbrace$. Suppose a global minimizer $x_1,\dots,x_{21}$ (so $E\le U=167.6416224$) has the completion $T$ in the sense of [../../cover/COMPLETION.md](../../cover/COMPLETION.md).
Write $t_{ij}=x_i\cdot x_j$ and $f(t)=(2-2t)^{-1/2}$. An edge is *weak* if $t<.44$, a nonedge is *marked* if $t\ge.44$. Edges and faces are numbered lexicographically. For an edge $e=ij$ let $o(e)$ be the pair of the two vertices opposite to it, and give the first of its two faces the sign $s=+1$,
the second $s=-1$. In a face with vertices $v_0<v_1<v_2$ the side $e_a$ is opposite to $v_a$, $t_a$ is its product, $\alpha_a$ the spherical angle at $v_a$, indices are taken modulo 3, and

```math
D=1+2t_0t_1t_2-t_0^2-t_1^2-t_2^2,\qquad R_a=t_{a+1}+t_{a+2}-1-t_a,
```

```math
A_a=\frac{t_{a+1}+t_{a+2}}{\sqrt{2+2t_a}},\qquad B_a=\frac{t_{a+2}-t_{a+1}}{\sqrt{2-2t_a}},\qquad C_a=\sqrt{\frac{D}{1-t_a^2}} .
```

**Coefficients.** The vector $x\in\mathbb Z^{1220}$ stands for the real numbers $x/2^{24}$, with these names:

| Slots | Name | Condition | Role and proof |
|---|---|---|---|
| 0–524 | $\Phi_{r,i}$, $r<25$, slot $21r+i$ | | Rows $r$ from 0, 9, 12, 16, 19, 21 up to 9, 12, 16, 19, 21, 25 belong to the degrees $l=1,\dots,6$. $Z_l=\Phi_{(l)}^T\Phi_{(l)}\succeq0$. Legendre addition formula |
| 525–545 | $L_i$ | | The angles at a vertex add up to $2\pi$. [spectral/README.md](../../spectral/README.md), "Angular inequality" |
| 546–602 | $V_e$ | | Cancelling linear shift between the two faces of $e$ |
| 603–944 | $u_e,v_e\in\mathbb R^3$ | | Position of the two vertices opposite to $e$. [hinges/PROOF.md](../../hinges/PROOF.md), "Opposite vertices" |
| 945–965 | $p_i$ | | Price of the contact degree. [push/fast/README.md](../../push/fast/README.md), "Mathematical comparison" |
| 966–986 | | | unused |
| 987–990 | $a,b_1,b_2,z$ | $\ge0$ | Budgets $W+2M\le10$, $W+M\le7$, $M\le5$, and at most eight vertices of contact degree 4 or 7. $W$ counts weak edges, $M$ marked pairs |
| 991 | $\kappa$ | $>0$ | Factor of the energy |
| 992–1105 | $A'_e,B'_e$ | | Cancelling shift on the weak interval |
| 1106–1162 | $\delta_e$ | $\ge0$ | Weak edges: $R/\sqrt D$ on the two faces has sum $\le0$. [push/tail/README.md](../../push/tail/README.md) |
| 1163–1219 | $\omega_e$ | $\ge0$, and $0$ if $o(e)$ is opposite to another edge too | Strong edges: $R$ on the two faces has sum $\le0$. Same note |

**Functions.** For a nonedge $ij$, with $h_{ij}=\sum_{o(e)=ij}|u_e|$ and $k_{ij}=\sum_{o(e)=ij}|v_e|$,

```math
N_{ij}(t)=\kappa f(t)-2\sum_lZ_{l,ij}P_l(t)-h_{ij}\sqrt{2-2t}-k_{ij}\sqrt{2+2t}+\mathbf 1_{t\ge.44}\,(2a+b_1+b_2+p_i+p_j).
```

For an edge $e=ij$ let $\mathcal R_e(t)=\kappa f(t)-2\sum_lZ_{l,ij}P_l(t)+\mathbf 1_{t<.44}\thinspace(a+b_1-p_i-p_j)$. For a face, with $s_a$ the sign of the face at its side $e_a$ and $\tau=(1,-1,1)$,

```math
\begin{aligned}\mathcal B(t_0,t_1,t_2)=\sum_{a=0}^2\Bigl[&\tfrac12\mathcal R_{e_a}(t_a)+s_aV_{e_a}(t_a-.65)+\mathbf 1_{t_a<.44}\,s_a\bigl(A'_{e_a}+B'_{e_a}(t_a-.44)\bigr)+L_{v_a}\alpha_a\\
&+(s_au_{e_a,1}+v_{e_a,1})A_a+\tau_a(s_au_{e_a,2}+v_{e_a,2})B_a+(u_{e_a,3}+s_av_{e_a,3})C_a\\
&+\mathbf 1_{t_a<.44}\,\delta_{e_a}R_a/\sqrt D+\mathbf 1_{t_a\ge.44}\,\omega_{e_a}R_a\Bigr].\end{aligned}
```

**Theorem.** Under the assumptions above

```math
\kappa(E-U)\ \ge\ -\kappa U-\sum_l\mathrm{tr}\,Z_l-2\pi\sum_iL_i-10a-7b_1-5b_2-8z+\sum_i\Bigl(p_i\bigl(D_i-m(p_i)\bigr)-\max(0,|p_i|-z)\Bigr)+\sum_{ij\notin T}\min N_{ij}+\sum_F\min\mathcal B_F ,
```

where $m(p)=6$ for $p\ge0$ and $5$ for $p<0$. The minima are taken over the following sets, which contain the products of the minimizer.

* Nonedges with $c$ common neighbours in $T$: $t\ge2c(.299)^2/(1+(c-1)(.792))-1$. The upper end is $.02$ for $c=0$, and $.398$, $.351$, $.325$ for $c=1$, $2$, $\ge3$ if the pair is not opposite to an edge. If it is, the upper end is $.546$. If then $c\ge3$ and one common neighbour is adjacent to no other, use the interval of $c=1$ with upper end $.398$.
* Faces: $t\in[.299,.792]^3$, not all three weak. If a side is weak, also $\varrho^3+2y_0y_1y_2-\varrho(y_0^2+y_1^2+y_2^2)\ge0$ with $y_a=t_a-.806^2$, $\varrho=1-.806^2$.
* The value $.44$ is allowed with both statuses.

*Proof.* Start from $\kappa E=\kappa\sum f(t_{ij})$ and add the following quantities, each of which is at most 0 or equal to 0: $-\sum_l\bigl(\mathrm{tr}Z_l+2\sum_{i<j}Z_{l,ij}P_l(t_{ij})\bigr)$ by the addition formula; $\sum_FL_{v_a}\alpha_a-2\pi\sum L_i=0$; for every edge the two Cauchy–Schwarz inequalities for the
opposite vertices, left side minus right side; the shifts, which cancel; $a(W+2M-10)+b_1(W+M-7)+b_2(M-5)$; $\sum_ip_id_i-8z-\sum_i\max_{4\le d\le7}(p_id-z\mathbf 1_{d\in\lbrace4,7\rbrace})$, where $d_i$ is the contact degree, equal to $D_i$ minus the weak edges plus the marked pairs at $i$, and the maximum is
$m(p_i)p_i+\max(0,|p_i|-z)$; and the two diagonal inequalities. Collect the terms of every nonedge in $N_{ij}$, and those of every edge in $\mathcal R_e$, half of it for each face. $\blacksquare$

If the right side is positive, no minimizer has the completion $T$, whatever its weak edges and marked pairs are.

**What the integer program computes.** `verify.cpp` computes an integer $S$ with $S\cdot2^{-52}\le$ the right side. The one-variable functions are bounded below at the nodes of a table minus an interpolation loss, the functions $\mathcal B$ at the $n^3$ nodes of a product grid ($n=24,36,60$ or $96$) minus the losses of the three
coordinates and with the correction for the shifted determinant. The tables come from [tables.py](../../push/tail/tables.py), [boundary.py](../../push/tail/boundary.py) and [extra.py](../../push/tail/extra.py) in ball and integer arithmetic. The derivative bounds are proved in hinges/PROOF.md, push/fast/README.md, push/tail/README.md and
[../degrees/PROOF.md](../degrees/PROOF.md), "A sign that improves interpolation". A formal proof can use the stored vectors with any other method for the lower bounds of the minima.

[evaluate.py](evaluate.py) evaluates the right side of the theorem directly from the formula above, in floating point, and compares it with $S\cdot2^{-52}$. It documents the formula and is not part of the proof. On samples the integer value lies below the formula by $.05$ to $.09$ for the table with 24 nodes, which is the interpolation loss.

The later comparisons use the same inequality with further terms: prices at the nodes (slots 1220–1333 and optional arrays, [../difficult/README.md](../difficult/README.md)), and boxes and prescribed contact changes instead of the budgets ([../../continuum/PROOF.md](../../continuum/PROOF.md)).

## Files

Each of the files `high-*.xz` and `low-*.xz` contains one block of up to 4096 families. All numbers are little-endian. [format.py](format.py) reads and writes them.

| Bytes | Contents of a block |
|---|---|
| 8 | number $N$ of families and width $w=2$ or $4$ of a stored number in bytes, two unsigned 32-bit integers |
| $37N$ | graph6 records with the newline |
| $N$ | nodes $n$ per axis of the table |
| $N$ | number $q$ of fractional bits |
| $1220wN$ | the lowest bytes of all numbers, coordinate by coordinate, then the next bytes, and so on |

A stored number is a signed integer $v$ of $w$ bytes, and $x=v\cdot2^{24-q}$. [export.py](export.py) chose $q\le14$ as small as the integer comparison allows. 240 borderline families needed $q=24$ and four bytes. The files `grouped.g6` and `low0.g6` of the replay are the input lists. They contain exactly the stored records together with the 79 and 409 open ones, which `check.py` verifies.

## Replay

From a scratch copy, with the environment of [../../VERIFY.md](../../VERIFY.md):

~~~bash
WORKERS=8 bash advance/stored/replay.sh     # the whole discrete reduction without the optimizer
bash advance/stored/build.sh                # only this step: tables and the integer checker
(cd advance/middle && WORKERS=8 python3 -u ../stored/check.py)
~~~

`SCALAR=1 bash advance/stored/build.sh` compiles the checker without vector instructions.
