# N21 graph exclusions

These are conditional exclusions for stationary configurations of 21 distinct unit vectors with unordered Coulomb energy at most $167.6416224$. The main contact relation is $t_{ij}=x_i\cdot x_j\ge 0.44$, with all distinct products at most $0.792$. Inputs have degrees 3 through 7. The final two passes on triangulations additionally use $t_{ij}\le 0.11$ for nonedges without a common neighbor. This last assertion needs the separate marked-pair proof at the stronger product cap $0.7915$.

## Results

The sample of 21,398 maps has 25 open records after the three tests that require no common-neighbor gap. The added gap pass in the [full replay](../replay.sh) closes all 25. The columns count records excluded at that stage.

| Missing edges | Records | Histogram | Rank three | Left before labelled |
|---:|---:|---:|---:|---:|
| 1 | 33 | 0 | 33 | 0 |
| 2 | 1,365 | 46 | 1,238 | 81 |
| 3 | 5,000 | 1,195 | 3,639 | 166 |
| 4 | 5,000 | 2,832 | 2,123 | 45 |
| 5 | 5,000 | 4,022 | 974 | 4 |
| 6 | 5,000 | 4,622 | 377 | 1 |

The first two tests took about 2.2 CPU seconds after preparing the tables. Ordinary degree-six labelled Legendre inequalities closed 272 of the remaining 297 in 4 CPU seconds. See [sample44.log](sample44.log) and [sample44-label.log](sample44-label.log). The sample uses six split classes out of 20,000, with a cap of 5,000 per deficit. It contains 4-connected planar maps of degrees 4 through 6 with faces of length at most four. The selection is skewed. No population forecast follows from the sample.

A separate plantri 5.8 run with `-c4 -g 21` and [tri.c](tri.c) enumerated all 4-connected triangulations of maximum degree at most seven with at most one vertex of degree seven, subject to trust in the generator. Here all 38 graph triangles must be the small faces of the spherical drawing. Under those hypotheses the following table counts survivors.

| Class | Input | Histogram and rank | Labelled | Labelled with gap | Angular | Finer grid |
|---|---:|---:|---:|---:|---:|---:|
| Maximum degree 6 | 1,174 | 579 | 276 | 133 | 52 | 48 |
| One vertex of degree 7 | 18,337 | 3,451 | 684 | 248 | 53 | 49 |
| Total | 19,511 | 4,030 | 960 | 381 | 105 | 97 |

This stage handles a subfamily. The [extended census](../census/README.md) also handles several degree-seven vertices and the [paired-face comparison](../hinges/PROOF.md) reduces the 97 to 36. Crossings and nontriangular faces remain part of the global search. Open records are inconclusive.

The 120-subinterval check excluded 276 of the 381 difficult records, including 195 of the 248 degree-seven cases. See [the full ledger](all_verify.log) and [the 105 initial survivors](recorded-angular44-left.g6). Rechecking eight selected near misses on a 196-subinterval grid proves [eight additional exclusions](refine_angular.log), leaving [97 open graphs](recorded-refined-left.g6).

## Angular inequality

The new step uses the full set of spherical triangle angles. Choose real row factors $F_\ell$ on the labels, set $Z_\ell=F_\ell^T F_\ell$ and define
$$
 h_{ij}(t)=(2-2t)^{-1/2}-2\sum_{\ell=1}^6 (Z_\ell)_{ij}P_\ell(t).
$$
The Legendre addition formula gives $E\ge-\sum_\ell\operatorname{tr}Z_\ell+\sum h_{ij}(t_{ij})$. Minimize each nonedge term separately. In a face $ijk$ assign half the edge residuals and use
$$
 B_{ijk}=\frac12\sum_{e\subset ijk}h_e(t_e)
 +\sum_{e\subset ijk} s_{ijk,e}\nu_e(t_e-13/20)
 +\sum_{i\in ijk}\lambda_i\alpha_i .
$$
Here $\alpha_i$ is the interior angle at $i$. Give each edge opposite signs on its two incident faces. The $\nu_e$ terms then cancel identically. The angles around every vertex sum to $2\pi$, so
$$
 E\ge-\sum_\ell\operatorname{tr}Z_\ell-2\pi\sum_i\lambda_i
 +\sum_{e\ \mathrm{nonedge}}\min h_e+\sum_{ijk\ \mathrm{face}}\min B_{ijk}.
$$
All multipliers are free. The signed linear terms let the two faces redistribute their dependence on a shared edge. The direct labelled bound is recovered by setting all multipliers to zero. The same derivation works for overlapping edge and nonedge product ranges. On ten selected failures of ordinary labelled search with edge range $[0.35,0.792]$ and nonedge range $[-1,0.46]$, the angular check proves seven exclusions. See [exact-angle.log](exact-angle.log). That trial has no zero-neighbor gap assumption.

### Exact interpolation check

In [angles_exact.py](angles_exact.py) the three face products vary independently in a cube from $a$ to $b$. For $w$ opposite a corner, write $p,q$ for the adjacent products. The angle there is
$$
 A=\arccos((w-pq)/\sqrt{(1-p^2)(1-q^2)}),\quad
 D=1+2wpq-w^2-p^2-q^2.
$$
The determinant is concave in each argument separately, so checking eight corners gives $D\ge0.06$. Each first derivative is either $-1/\sqrt D$ in the opposite variable or $(q-pw)/((1-p^2)\sqrt D)$ in the adjacent variable $p$. Differentiating once more in that variable gives absolute bounds
$$
 \frac{r}{D\sqrt D},\qquad
 \frac{b/d+2br/d^2}{\sqrt D}+\frac{r^2}{dD\sqrt D}
$$
where $r=0.67\ge|q-pw|$ and $d=0.37\le1-p^2$. Both bounds are at most 128. For radial terms, $f''\le27$, and the elementary Legendre second-derivative bounds for orders 1 through 6 are $0,3,15,45,105,210$. These follow by differentiating $P'_j=\sum_{k=j-1,j-3,\ldots\ge0}(2k+1)P_k$ again and using $|P_k|\le1$.

On a subinterval of width $u$, interpolation at the two ends costs at most $u^2\sup|g''|/8$. Applying one coordinate at a time gives the sum of those errors on a cube because interpolation is a convex combination. A trilinear interpolant is at least the minimum of its eight values. The code charges each radial error once and each corner angle error in three coordinates. A face requires only a finite minimum over grid nodes. The nonedge grid has 1,024 subintervals.

The witnesses store factors, angles' multipliers and signed linear coefficients on the grid $2^{-24}$. Arb gives enclosing values of the Legendre polynomials, potential, angles and $\pi$ within two units of $2^{-30}$. All node evaluations use units $2^{-54}$, with sign-dependent losses. A rounded coefficient loses at most $2^{-24}$ by $|P_\ell|\le1$, plus the function enclosure times the rounded coefficient magnitude. [face.cpp](face.cpp) takes exact integer minima. Its three edge terms each have magnitude at most 16 and its three angular terms at most 4, so the scaled sum fits signed 64 bits. Other sums use Python integers or guarded 64-bit products. Only a strictly positive final rational margin excludes a graph.

### Extension to incomplete links

If all counted spherical triangles are faces, use the same test for those triangles alone. An edge on one triangle can put its entire radial term there. Edges on no triangle retain independent minima. Opposite signed shifts apply on edges in two triangles. At a vertex with $k_i$ unfilled sectors whose bounding neighbors are nonadjacent, the sum of filled angles is at most $2\pi-k_i\arccos(a/(1+a))$ for an exact contact graph. Indeed the cosine at the vertex is at most $(a-pq)/\sqrt{(1-p^2)(1-q^2)}\le a/(1+a)$ by monotonicity on $p,q\ge a$. Restrict $\lambda_i\ge0$ at such a vertex and subtract that upper bound times $\lambda_i$. Fully filled links retain free multipliers. This extension has no numerical coverage claim here.

## Reusable pair inequalities

[The fixed rational witnesses](hist44.json) and [the rank witness](rank44.json) adapt the 18-point stationary three-point inequality. The reference argument is in sections 1, 8, 11 and 12 of the N18 repository at revision `df53ccf91e3eb253ad31dd84a2e85274766072ff`. The two JSON files are independently checked in [curves.py](curves.py) with [verify.py](counts/verify.py). Their auxiliary pair-table and search metadata are ignored.

Here are the changes in the formula. Classify each pair by edge indicator $e$, sum $d$ of the endpoint degrees and number $c$ of common neighbors. The index is $72e+8(d-6)+c$. Its multiplicities in triples with $r=0,1,2$ other edges are
$$
(m_0,m_1,m_2)=(19-d+2e+c,\ d-2e-2c,\ c).
$$
The three-point test adds a signed Chebyshev polynomial $h_{e,r}$ for each of the three pairs, evaluated on that pair's rescaled interval. The tests for $j=0,1,2,3$ edges check the resulting polynomial on the whole closed cube with nonnegative Gram determinant. The tensors use rational coefficients rounded down for slack and up for determinant. The force multiplier terms disappear on summation by tangent stationarity. Root harmonic squares and zonal sums are nonnegative by their factorizations. If the checker charges a per-triple loss $\epsilon_j$, each constituent pair pays one third of that loss. Thus
$$
  E-U \ge B+\sum_{i<j}p_{e,d,c}(t_{ij}),\qquad
  B=1330C-21\sum_\ell z_\ell-U,\qquad
  p_{e,d,c}=-\sum_{r=0}^2 m_r(h_{e,r}+\epsilon_{e+r}/3).
$$
The losses are weighted by actual graph counts. No restriction on the number of common neighbors of a contact beyond the degree bound is needed. When $c>0$, Cauchy–Schwarz against the sum of those neighbors gives $t\ge 2ca^2/(1+(c-1)b)-1$ from the lower contact bound $a$ and product cap $b$.

The histogram takes the minimum of each pair polynomial. The spectral step takes $\eta=1/100$ and $q=p/\eta-t^2$. Both use degree-seven rational Bernstein coefficients on an outward-rounded grid of step $2^{-10}$ to prove piecewise linear lower supports. The latter uses $m_{ij}(x)\le\min_t(q_{ij}(t)+2xt)$ from the lower convex hull. For a symmetric matrix $X$ and scalar $s$, the rank-three bound is
$$
 \frac{E-U}{\eta}\ge
 \frac B\eta+\sum_{i<j}m_{ij}(X_{ij})+\operatorname{tr}X-\frac{21}2+21s
 -\frac12\sum_{h=1}^3\max(0,\lambda_h(X+sI))^2.
$$
This follows by completing the Frobenius quadratic of the Gram matrix against $X+sI$ and minimizing on rank at most three. The eigenvalues are in descending order. [spectral.cpp](spectral.cpp) proposes the matrix numerically, then certifies the three upper bounds by integer congruence and row sums. It rounds $X,s,V$ in units $2^{-24}$ and checks $VV^T\succeq h I$, $V(X+sI)V^T\preceq\operatorname{diag}(u)$ with $h\ge1/2$. Min-max gives $\max(0,u_{[k]})/h$ as upper bounds for the three positive parts. The integer product $V(X+sI)$ is bounded entrywise by $22\cdot2^{55}$, the $VV^T$ row sums by $21^2 2^{50}$ and the second congruence row sums by $21^2\cdot22\cdot2^{80}$. The first two use signed 64 bits and the third uses signed 128 bits.

[The labelled checker](label.py) uses the same $h_{ij}$ as in the angle section, with positive matrices from integer factors at scale $2^{-15}$. It bounds each minimum by multiplying through by the positive chord, converting the resulting polynomial to Bernstein form over 32 subintervals, and dividing coefficients by the corresponding positive chord coefficients. The numerical fit only proposes factors. The exact test in [minimum16.cpp](minimum16.cpp) is specialized to 21 labels by [prepare.py](prepare.py).

## Replay

Run the following on a scratch copy of this folder on the computation host. The scripts use Python 3.12 with NumPy and python-flint, C++20 with 128-bit integers, and LAPACK/BLAS. The original host used the environment in `$HOME/N16/env/py`. On other machines set the compiler and Python on the search path and provide standard linker access to LAPACK. The labelled search regenerates factor proposals, so different floating-point implementations can leave different lists. Every regenerated factor is tested with integers. A list mismatch stops the replay.

~~~sh
WORKERS=4 bash replay_all.sh
~~~

[graphs.tar.xz](graphs.tar.xz) retains the input graph6 records. [angular44.tar.xz](angular44.tar.xz) contains all 381 graph-specific attempts with the exact labelled adjacency bytes. [replay_all.sh](replay_all.sh) recomputes both tables and byte-compares the intermediate and final lists. The standalone run relies on the given input lists. Optional census regeneration uses the original study package's plantri 5.8 archive and plugin through [sample.sh](sample.sh) and [tri.sh](tri.sh). Split `tri.g6` by maximum degree six or seven, preserving generator order within each list.

[all_angles.py](all_angles.py) verifies the supplied witnesses by default in the replay. The optional command `python3 -B all_angles.py generate 3` fits new witnesses using SciPy and overwrites `angular44/` in a scratch copy. [joint.py](joint.py) minimizes a smoothed sampled dual in the factor, angle and edge variables. The sampled diagnostics are numerical. Only [all_verify.log](all_verify.log) records the exact angular margins. The earlier 72-record pilot in [exact-gap44.log](exact-gap44.log) sampled 36 records per maximum-degree class before the gap pass. Its 69 successes are separate exploratory coverage and are not added to the main counts.
