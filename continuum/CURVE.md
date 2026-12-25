# Local entry using 39 products

Use the row numbering of [the local reference](../local/reference.txt) and the permutations in [final_maps.json](final_maps.json). In case \(j\), common vertex \(i\) is at position \(p_j(i)\) of the original record. The following test applies to a competitor with one of the three remaining oriented triangulations. It has **no condition on the other 171 products**.

| Center, with each row normalized | Maximum error on the 39 inputs | Certified aligned distance below | Implication |
|---|---:|---:|---|
| [Candidate \(P\)](../local/reference.txt) | .0039 | .172408 | Two-copy local comparison |
| [Exchange \(Z\)](../bridge/saddle.txt) | .0045 | .205622 | Enlarged exchange comparison |
| [Second table \(B\)](../push/stationary/second.txt) | .0034 | .144715 | Strict energy exclusion |

The first two implications identify any minimizing competitor with the isolated stationary solution up to relabelling and orthogonal maps. The third rules it out. Use [the two-copy and second comparisons](../push/stationary/README.md) for \(P,B\) and [the new annulus](../extend21/README.md) for \(Z\). These comparisons require bounds .17399, .14999 and .20999 respectively. The tiny differences between the trial and the isolated stationary solution are already handled by those theorems.

## One set of independent inputs

[remaining.py](remaining.py) verifies the two possible flips on the 55 shared edges, the 34 common triangles, and a consistent orientation for every directed edge in each closed sphere triangulation. The primary order in [remaining.json](remaining.json) uses the [19 specified triangles](net.json). Take the first edge, then add one vertex of each successive triangle along an edge already used. There are exactly \(1+2\cdot19=39\) distinct input edges. In particular **each base product has already been given**. The second, four-layer order in `breadth` can use previously reconstructed products as bases. The widths in the table are proved for the primary order only.

Write \(X\) for the chosen center. [curve.py](curve.py) checks that the signed triple products of \(X\) agree with the common orientations after one possible global reflection. Join the 39 center products to the competitor's by a straight segment \(t(s)=t(0)+s\delta\), \(0\le s\le1\). Every input has \(|\delta_e|\le r\). At each step the three given products determine the next vector by the [positive-root construction](../advance/final/README.md) with the appropriate orientation. Positivity of every determinant and denominator throughout the input box is verified in the calculation. This constructs a smooth path. Its endpoint agrees with the competitor up to an orthogonal transformation by uniqueness in the reconstruction. Intermediate configurations need not satisfy the noninput constraints.

## Differentiation by moving frames

At directed edge \(ij\) use the orthonormal frame
\[
  x_i,\qquad
  \frac{x_j-t_{ij}x_i}{\sqrt{1-t_{ij}^2}},\qquad
  n_{ij}=\frac{x_i\times x_j}{\sqrt{1-t_{ij}^2}}.
\]
Write \(\Omega_{ij}\delta\) for its spatial angular velocity. For a frame vector \(v\), the derivative is \((\Omega_{ij}\delta)\times v\). The frames at \(ij\) and \(ji\) differ by a rotation through \(\arccos(t_{ij})\) around \(n_{ij}\), followed by a fixed half-turn of the two transverse axes in the new frame. Thus, with row vector \(e_{ij}\) selecting a coordinate of \(\delta\),
\[
 \Omega_{ji}=\Omega_{ij}
 -\frac{n_{ij} e_{ij}}{\sqrt{1-t_{ij}^2}} .
\]

At triangle \(ijk\) put \(a=t_{ij}, p=t_{ik}, q=t_{jk}\) and \(D=1+2apq-a^2-p^2-q^2\). The directed angle from \(ij\) to \(ik\) is the unsigned spherical angle times \(\sigma=\operatorname{sign}((x_i\times x_j)\cdot x_k)\). Differentiating its cosine gives
\[
 \Omega_{ik}=\Omega_{ij}+
 \frac{\sigma x_i}{\sqrt D}
 \left(\frac{p-aq}{1-a^2}e_{ij}+
       \frac{a-pq}{1-p^2}e_{ik}-e_{jk}\right).
\]
Exchange \(i,j\) and change \(\sigma\) to its negative for the other new edge. These rules compute \(3\times39\) velocity matrices for every edge of the tree. Writing \([v]_\times u=v\times u\), the derivative matrices for \(x_i,n_{ij}\) are \(-[x_i]_\times\Omega_{ij}\) and \(-[n_{ij}]_\times\Omega_{ij}\).

We may prescribe the spatial angular velocity of the first frame to be any fixed \(C\delta\), rotating that frame as a whole along the segment. This leaves every product unchanged. To reduce common rotation in the speed bound, first compute the stacked \(63\times39\) position derivative \(J\) at the center with the initial frame fixed. Stack the blocks \(-[x_i]_\times\) into \(L\). The program takes a dyadic midpoint of
\(-(L^TL)^{-1}L^TJ\)
as \(C\), then evaluates the derivatives again. No accuracy or optimality of the midpoint is needed.

## Directed path-length bound

On \(0\le s\le k/16\) use product radius \(kr/16\) around the center. Bound the determinant by its center value with the variation obtained from \(\partial_aD=2(pq-a)\) and its permutations. Start all components of the moving positions and unit normals in \([-1,1]\). For each derivative row \(v\) enclosed on this interval, integrate the componentwise bound \(r\sum_e |v_e|\) over time at most \(k/16\). This gives a new interval about the center component, still valid on the entire segment up to that time. The checker repeats six times. The induction uses only the preceding complete enclosure, with no assumption that a fixed point was reached.

Let \(J(s)\) be the stacked derivative after choosing \(C\), \(H(s)=J(s)^T J(s)\). A proposed diagonal \(D_0\) for each center is stored in [diags.json](diags.json) in thousandths. Arb elimination with strictly positive lower pivots checks \(D_0-H(0)\succ0\). For any point of the segment,
\[
 \|J(s)\delta\|^2
 \le r^2\min\left\{
 \sum_{i,j}|H(s)_{ij}|,\ 
 \operatorname{tr}D_0+\sum_{i,j}|(H(s)-H(0))_{ij}|
 \right\}.
\]
This follows from \(|\delta_i|\le r\) and the checked matrix inequality. Each sum uses upward endpoints. For the \(k\)-th of 16 equal time intervals, take the square root of the bound valid up to \(k/16\). Summing those speeds with weight \(1/16\) gives the displayed distance estimates, since the path length bounds the distance after optimal alignment. [diags.py](search/diags.py) was used only to propose the diagonal entries.

## Using the box checker

[screen.py](screen.py) accepts a JSON array of 39 **closed** integer intervals in millionths, in the order of `remaining.json`. The case mask uses bits \(1\ll j\) for \(j=3,7,8\). The checker intersects each case separately. It enlarges the closed upper integer input by one unit when passing to a half-open enclosure. All subsequent arithmetic for the vector reconstruction uses Python integers with outward rounding at scale \(10^{14}\). The face determinant is separately concave, so its lower bound uses all eight corners. Its upper bound follows from termwise bounds and the Hadamard bound 1. Each reconstructed vector is a unit vector at a true point. The 210 recomputed intervals must intersect the current ones.

A forced weak link uses its two incident faces. Each necessary omitted contact must admit at least one still-compatible retained partner. The short matching recursion checks all choices for **the forced links only**. Dropping optional links during this check enlarges the admissible set. Finally one of the input-width tests above or an earlier full-Gram test can handle a case. A mask bit may be cleared by local entry as well as by impossibility. The return value includes the reason for each case. The uncut envelope deliberately retains all three bits. Checking a local subbox does not establish coverage of its complement.
