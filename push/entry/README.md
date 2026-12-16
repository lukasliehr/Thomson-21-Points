# Entry via labelled three-point inequalities

**Result.** Let \(P\) and \(Z\) be the separately row-normalized integer tables in reference.txt and saddle.txt, respectively. Their ordering agrees with the [local comparison](../stationary/) and the [exchange proof](../../bridge/EXCHANGE.md). For any labelled configuration of 21 unit vectors let \(g(Y)=(t_{ij})_{i<j}\), \(t_{ij}=Y_i\cdot Y_j\), and \(\delta_X=\|g(Y)-g(X)\|_2\). The Coulomb energy is the sum of \((2-2t_{ij})^{-1/2}\) over the 210 unordered pairs.

Suppose \(E(Y)\le167.6416224\) and all products are at most .792. The global structural comparison supplies these assumptions at a minimizer. The main certificate proves

\[
 \max_{i<j}|t_{ij}-Z_i\cdot Z_j|\le .12
 \quad\Longrightarrow\quad
 \delta_Z<.416,\qquad
 \min\{\delta_P,\delta_{\tau P}\}<.445878.
\]

Here \(\tau\) is the exchange involution in verify.py. The last bound is inside the verified .4595 two-copy comparison. Thus a global minimizer admitting **any** such labelling must be the proposed solution up to relabelling and orthogonal transformations. The outer step proving the existence of this labelling or another verified terminal condition is open.

The closed .12 box requires no graph assumption. At contact cutoff .44 there are 52 forced contacts and exactly ten pairs for which the individual intervals allow both designations. In zero-based notation those pairs are

~~~
(0,2) (1,5) (6,7) (6,20) (7,16) (8,17) (10,17) (11,17) (16,20) (17,19).
~~~

This covers all permitted combinations of these ten changes at once inside the box. It does not assert that every combination is realizable, or that a whole graph has been closed by checking its intersection with the box.

## Numerical statements checked

For the uniform box the exact inequality is

\[
 E(Y)-.001\sum_{i<j}(t_{ij}-s_{ij})^2
 \ge 167.641449621358639739 .
\]

Every \(s_{ij}\) is within \(10^{-9}\) of \(Z_i\cdot Z_j\). Write \(U=167.6416224\). For any displayed lower bound \(L\) at coefficient \(\lambda\), the implication used in the checker is

\[
 \delta_X\le \sqrt{(U-L)/\lambda}+\sqrt{210}\,10^{-9}.
\]

The same reasoning applies to a second, degree-six certificate satisfying

\[
 E(Y)-.0007\sum_{i<j}(t_{ij}-s_{ij})^2
 \ge 167.641555255404062730,\qquad \delta_P<.311 ,
\]

with centers within \(10^{-9}\) of the products of \(P\). This certificate uses the .085 box around \(g(P)\), intersected with [.44,.792] on candidate contacts and [−1,.44] on the other pairs. The graph is computed directly from \(P\) at .44. This addresses the earlier [degree-six pilot](../../bridge/pilot/) at the actual contact cutoff. It uses a larger penalty than that pilot.

To transfer the bound centered at \(Z\), put \(m=(g(P)+g(\tau P))/2\). Direct interval evaluation gives

\[
 \|m-g(Z)\|<.0068,\quad
 \|g(P)-g(Z)\|,\ \|g(\tau P)-g(Z)\|<.14175.
\]

Expanding the average of the two squared distances bounds the lesser by
\(\delta_Z^2+2(.0068)\delta_Z+.14175^2\). The same transfer is valid for any configuration without a symmetry assumption.

## Why the polynomial comparison is valid

For each labelled pair, use its own closed interval and map the product affinely to a coordinate \(x\in[-1,1]\). For each root \(i\), choose an orthonormal tangent frame and let \(\zeta_i(j)\) be the complex coordinate of the orthogonal projection of \(Y_j\) onto the tangent plane at \(Y_i\). A labelled feature vector \(\phi_{ik}(j)\) has entries \(T_d(x_{ij})\) supported on the specified label \(j\), using Chebyshev polynomials \(T_d\). An order-zero global entry, when present, is one for every label. At order zero also add the constant vector \(\rho\) which is one on global entries and zero otherwise. Form

\[
 S_{ik}=\mathbf1_{k=0}\rho+\sum_{j\ne i}\phi_{ik}(j)\zeta_i(j)^k .
\]

For each supplied positive semidefinite matrix \(F_{ik}\), its square \(S_{ik}^*F_{ik}S_{ik}\) is nonnegative. At three distinct labels put \(u=t_{ij}, v=t_{ih}, w=t_{jh}\). The cross factor \(\mathrm{Re}[(\overline{\zeta_i(j)}\zeta_i(h))^k]\) is polynomial, with

\[
 Q_0=1,\quad Q_1=w-uv,\quad Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
\]

Thus the rooted forms split into constants, diagonal terms on pairs and cross terms on triples. Write \(R_{ij}\) for the diagonal terms including the two interactions with \(\rho\), summed over the two orientations of the pair. For each harmonic degree \(l\), a further PSD matrix \(B_l\) on labels gives the nonnegative sum \(\sum_{ij} B_{l,ij}P_l(t_{ij})\) by the Legendre addition formula. All PSD matrices are given as rational Gram factorizations.

Assign a polynomial share \(p_{ij}^{h}\) to each third label. For a triple compare

\[
 \sum_{\rm pairs}p_{ij}^{h}
 -2\sum_{\rm roots}\sum_k Q_k\,\phi_{ik}(j)^T F_{ik}\phi_{ik}(h).
\]

Subtract sums of squares with weights \(1\), \(1\pm x\), \(1-x^2\) for any of the three normalized variables, or \(1+2uvw-u^2-v^2-w^2\). They are nonnegative on feasible triples. The constant Chebyshev coefficient minus the absolute sum of the others in the remainder is a lower bound \(c_{ijh}\). The new weight \(1-x^2\) uses the highest available even degree. It can replace both linear weights in the search because
\(2(1\pm x)=(1\pm x)^2+(1-x^2)\).
The central search uses degree eight and harmonics through eleven. Its eight permutations compress the numerical search and stored data. Verification expands every labelled triple and makes no symmetry assumption on the unknown points.

For a pair form
\[
 K_{ij}=\sum_h p_{ij}^h+R_{ij}+
  2\sum_l B_{l,ij}P_l(t)+\lambda(t-s_{ij})^2.
\]
Use the chord \(r=\sqrt{2-2t}\) on a rational enclosing interval with lower endpoint \(r_0>0\). Subtract two sums of squares weighted by \(1\pm \xi\) in its normalized coordinate from \(1-rK_{ij}\). If the same Chebyshev lower bound on the residual is \(d_{ij}\), then \(f(t)\ge K_{ij}-\epsilon_{ij}\), with \(\epsilon_{ij}=\max(0,-d_{ij})/r_0\). Summing and restoring the nonnegative forms proves

\[
 E-\lambda\|g-s\|^2
 \ge\sum_{i<j<h} c_{ijh}
 -\sum_i \rho^T F_{i0}\rho
 -\sum_l\mathrm{tr}(B_l)-\sum_{i<j}\epsilon_{ij}.
\]

## Replay

Run the following inside this directory on a host with Python 3, python-flint and preferably gmpy2. The exact polynomial code also supports standard-library rational arithmetic. The first command checks all retained certificates. The second selects only the uniform .12 theorem.

~~~sh
python3 -B verify.py
python3 -B verify.py centered
~~~

The checker verifies interval inclusion and the exact quadratic penalties independently of how the dual was found. The last implication to uniqueness uses the separate [two-copy local result](../stationary/). The optional [search scripts](search/) are outside the proof. The rational checker check16.py comes from [N15](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/camp/exact/check16.py) with the three box-product weights added. Codec and proposal scripts adapt the N18 bridge methods.

## Nonuniform domains

Two additional degree-six certificates use the same reference \(Z\), without prescribing any graph. The 210 half-widths in [shape5.json](shape5.json) and [shape6.json](shape6.json) are integers in units of .001, in lexicographic order on pairs starting at \((0,1)\). Each box is intersected with the product cap .792 as above. The proof uses \(\lambda=.0019\).

| Domain | Lower bound | Bound on \(\delta_Z\) | Distance to nearer candidate below | Mandatory / undecided contacts |
|---|---:|---:|---:|---:|
| shape5 | 167.641273378656725930 | .429 | .458224 | 36 / 22 |
| shape6 | 167.641371644982193543 | .366 | .398782 | 24 / 34 |

The interval caps are simultaneous. In particular, shape6 allows 90 products to vary by up to .600 from their reference values, 12 by .205, 26 by .155, 48 by .104, 12 by .081, eight by .062 and fourteen by .053. This criterion rewards tightening the particular products on which the comparison depends most strongly. A single bound on the largest product deviation loses that information. The two domains overlap each other and the uniform box. Their contact counts describe the intervals only.

The widths were found by measuring activity of each box multiplier in approximate primal and dual solutions, then reoptimizing the labelled bound on the changed intervals. Those activity estimates do not enter the proof. In a covering calculation an interval box enters one of these domains when all of its labelled intervals fit the same row of half-widths about \(Z\). Transport all 210 intervals when changing labels.
