# Identifying the two stationary configurations

[check.py](check.py) uses the [local theorem](../local/PROOF.md) and
the [exchange theorem](../bridge/EXCHANGE.md) as prerequisites. The inputs
are the aligned coordinate enclosures there. The optional generator
`--propose` uses NumPy to propose a change of basis. Verification reads the
rounded integer columns and proves both bounds by interval arithmetic.

## Candidate

The local minimum is within \(10^{-99}\) of the row-normalized integer table
\(P\) after orthogonal alignment. Use even the larger coordinate enclosure
of radius \(10^{-43}\). The checker verifies the product gap on opposite
sides of .44, the degree sequence and the 38 strict supporting planes by
affine determinants. A convex polyhedron with 21 vertices has at most
38 faces, so the list is exhaustive.

The routine `maps` lists all graph isomorphisms by trying every possible
image consistent with neighbor degrees, used images and all previously
assigned adjacencies. The candidate graph has four automorphisms. Each
changes all reference products by less than \(10^{-38}\) and thus preserves
the exact minimizing Gram matrix by labelled local uniqueness applied to
the permuted tuple. Conversely, every symmetry preserves the contact graph.
The rows span three-space, so the action is faithful and the exact Gram
equalities give orthogonal maps. All four fix vertex 17 and square to the
identity. A spanning triple distinguishes the two reflections from the two
proper maps by the signs of the determinants. This gives \(C_{2v}\) and
69 unordered pair orbits. The same search matches exactly one of the
36 remaining graph records with this graph, number 14 starting at zero.
This identifies its combinatorics only.

## Index of the other stationary point

Use the notation of [the bridge](../bridge/README.md). For tangent
velocities \(v_i\) on the product of spheres, differentiation along
geodesics gives
\[
 \sum_{i<j}\left(3f(t_{ij})^5 (L_{ij}v)^2+
 f(t_{ij})^3[2v_i\cdot v_j-t_{ij}(|v_i|^2+|v_j|^2)]\right).
\]
Let the matrix of this expression be \(Q\), let \(J\) project each row
to its tangent plane, and let \(Wv=\sum_i x_i\times v_i\). The tested
matrix is
\[
 H=JQJ+(I-J)+W^TW.
\]
At a stationary tuple, simultaneous rotations are null directions of the
tangential Hessian by invariance. The normal space gets the identity and
the rotation space gets the positive eigenvalues of
\(WW^T=21I-X^TX\), greater than 1 in these enclosures. The rest of the
spectrum is that on the quotient by rotations. The lower bound on
\(WW^T\) is checked directly
as in the program.

For each proposed matrix \(V\) the checker proves
\(V^T(H-aI)V\succ0\) by interval elimination. This also proves
invertibility. At the upper endpoint \(b\) the first column gives a
negative test and the complementary 62-column compression is positive.
At the exchange point the latter is also tested at zero. Thus the
candidate has least quotient eigenvalue in \((.0172,.0174)\), while the
other exact stationary tuple has **index one**, its negative eigenvalue
in \((-.009,-.008)\). The negative test persists in a coordinate box of
radius \(10^{-6}\) about \(Z\). The full labelled growth bound near the
candidate does not imply uniqueness of stationary points there.
