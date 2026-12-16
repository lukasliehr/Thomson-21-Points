# From 145 low-degree families to 25

The [integer certificate](cert.xz) excludes 120 completed triangulations for *every* admissible set of weak edges and omitted marks. It uses the specific [completion](../../cover/COMPLETION.md), the [sharper pair bounds](../../push/structure/PROOF.md), and the [two diagonal inequalities](../../push/tail/README.md). It requires no assumption that the actual contact graph equals its completion.

| Input | One vector | Two vectors with contact implications | With conditional weak tests | Open |
|---|---:|---:|---:|---:|
| [57 of maximum degree six](../../push/force/reduced.g6) | 25 | 1 | 9 | [22](six.g6) |
| [88 with one seven](../../push/one/bits/open.g6) | 76 | 3 | 6 | [3](one.g6) |
| Both | 101 | 4 | 15 | 25 |

The [remaining indices](labels.log) use the two original files in order, starting at zero. Within the one-seven file they are 10, 75 and 81. Of the 25 remaining records, 24 agree byte for byte with rows from the [prior 36](../../hinges/after.g6), including all nine still open as exact graphs. The missing exact match is one-seven index 10. A new [two-center cover](map14-30.json) takes all 25 within **two flips of either 14 or 30**. The first center covers 14 families, the second 11. Two assignments need no flips, 15 need one and eight need two along the supplied paths. Rows are in survivor order, six.g6 followed by one.g6. Each gives the center index, the flips as pairs of old and new endpoints, and the final relabelling from center to survivor. The [label check](labels.py) verifies the two common-neighbor sets at each step and compares the entire edge set after relabelling.

The same check restricts the [existing price-free center maps](../../push/core/free.json) to these survivors, assigning 6, 18 and 1 families to records 9, 14 and 29 respectively. Thus 24 of the 25 are within two flips of 9 or 14, and the other is one flip from 29. This is a graph relation only. Proving entry to a local energy theorem is still necessary on any family left to that theorem.

## Separate concavity of the common angle term

The base comparison is the [family inequality](../../push/fast/README.md) with six Legendre orders. Write \(a,b,c\) for the products of one triangle, \(D=1+2abc-a^2-b^2-c^2\) and \(S=\phi_a+\phi_b+\phi_c\) for the sum of its spherical angles, in opposite-side order. On the full product cube \([.299,.792]^3\) the determinant is positive by separate concavity and its eight corner tests. Differentiating the cosine rules gives
\[
 S_a=\frac{b+c-1-a}{(1+a)\sqrt D},\qquad
 S_{aa}=-\frac{b+c}{(1+a)^2\sqrt D}
 +\frac{(b+c-1-a)(a-bc)}{(1+a)D^{3/2}} .
\]
Put \(\delta=(1-b)(1-c)\) and \(y=bc-a\). The numerator of the second term is \(y(\delta-y)\). It is nonpositive except when \(0<y<\delta\). In that case it is at most \(\delta^2/4\), and
\[
 D=(1-b^2)(1-c^2)-y^2\ge 2(b+c)\delta.
\]
Here \((1+a)\delta<1<8(b+c)^2\), so again \(S_{aa}<0\). Permuting the variables proves separate concavity.

Let \(m=\max(0,\min(\lambda_a,\lambda_b,\lambda_c))\) for the three signed angular multipliers. The term \(mS\) lies above its trilinear interpolant by applying concavity one coordinate at a time. The old absolute interpolation loss is still charged for the residual coefficients \(\lambda_i-m\). Their absolute sum is exactly \(\sum_i|\lambda_i|-3m\). Nodal rounding is still charged on the original coefficients. This accounts for the single change to coefficient 12 in [the checker patch](patch.py). The shifted-determinant constraint on the interpolation weights continues to hold.

## Prices at individual nodes

Choose any signed number at each of the 96 radial nodes of each of the 57 edges. Add the nodal price on one incident face and subtract it on the other. On each weak or strong interval use the linear interpolant of these prices. In the trilinear face interpolant the weights of each of the other two coordinates sum to one. Hence the two interpolated contributions on a shared edge cancel identically. Both faces use the same copy of the contact threshold for any compatible state. This remains true under the interpolation rule at a shifted-determinant boundary, since the argument concerns the weights of a *true* point before minimizing over the larger weight simplex.

To store smooth prices compactly, the checker starts from the integer \(z\) in the old radial shift table. It forms \(z_2=\lfloor z^2/2^{28}\rfloor\) and \(z_3=\lfloor z_2z/2^{28}\rfloor\). The price in units of \(2^{-52}\) is
\[
 q_{2,e} z_2+q_{3,e} z_3+ 2^{24} h_{e,i}.
\]
Each \(q\) is bounded in absolute value by \(2^{24}\), and each optional \(h\) by \(2^{28}\). This defines only nodal values. It needs no second derivative estimate for a cubic interpolant. Every signed addition has magnitude at most three in energy units. The former bound of 231 for the absolute corner value increases to 240, with twice that still below the signed 64-bit limit in units of \(2^{-52}\). The accumulated bound uses signed 128-bit arithmetic as before.

The optimizer proposes quadratic and cubic coefficients as it refines the harmonic factors. A second proposal balances the minimum cost of using a particular radial node on the two incident faces. It can discard most nodes and round boundary mixtures heuristically. Only the resulting integers enter the checker, which visits the full directed table and the boundary segments anew. Of 545 accepted vectors, 55 use optional node arrays.

## Implications and replay

At each step the checker uses the original [seven-mask argument](../../push/force/README.md) and its [integer price balancing](../../push/force/price.py). It shares the deductions of all vectors on a record. For a requested weak test it copies the current fixed decisions and imposes that the specified edge be weak. A contradiction forces the edge to be strong in the parent state. All other deductions made in the temporary state are discarded. If both alternatives have failed the family is excluded. The last call must reach a contradiction unless an earlier one has already closed the family. The 15 longer proofs list 384 weak tests in total. Previously decided edges and remaining tests after closure can be skipped.

In the decompressed certificate each input has a 37-byte graph6 row, a byte for vector count, a byte for weak-test count, and the listed zero-based edge indices, one byte each. A vector has a flag byte, 1,334 signed little-endian 32-bit coefficients and, for flag one, an additional 57 by 96 signed little-endian 32-bit array in edge-major order. The first 1,220 coefficients have the [previous meaning](../../push/tail/README.md), followed by the two rows of 57 prices. A zero vector count records a survivor. The [checker](check.py) verifies the input bytes, survivor subsequences, end of stream and every claimed contradiction. The [Worldstream log](replay.log) uses the scalar build. The timing line covers the integer comparisons and implications after table construction. It does not time the exploratory fits.

From the package root, with the original proof prerequisites including Python, NumPy, python-flint and GCC, run

~~~sh
WORKERS=8 bash advance/difficult/replay.sh
python3 -B advance/difficult/labels.py
~~~

For a separate stream, pass its graph6 file and output directory as the two arguments to the replay script. The directory must contain the corresponding cert.xz and open.g6. This mode checks the input list supplied by its caller. The caller is responsible for connecting that list to the enumeration.

The [optional proposal runner](stream.py) is for further streams on Worldstream. It uses an AVX-512 build, an initial harmonic fit, a denser fit, optional nodal balancing and a possible conditional refit. It does not reproduce the longer branch searches for these 145 cases. Use a fresh library directory. The output directory supports resumption by position and exact graph bytes. Choose a new output directory to change search parameters. Omitting LONG or MSG skips the longer fit schedule or the nodal proposal respectively.

~~~sh
bash advance/difficult/prepare.sh /path/to/fresh/library
DIFLIB=/path/to/fresh/library WORKERS=8 LONG=1 MSG=1 python3 -B advance/difficult/stream.py input.g6 output
WORKERS=8 bash advance/difficult/replay.sh input.g6 output
~~~
