# A stationary point and a constrained minimum

Run both check.py and exchange.py here with Python and python-flint. The notation and comparison are those of [the bridge](README.md). The fixed-set argument builds on [the midpoint construction](../local/MIDPOINT.md).

**Theorem.** Among all labelled unit tuples with \(Mg(Y)=0\) and \(\delta_Z\le.422\), there is a unique minimum up to orthogonal transformations. It is an unconstrained stationary tuple \(Y_s\), invariant under a dihedral group of order eight. Its aligned Frobenius distance to \(Z\) is below \(10^{-10}\), and

\[
 .000006275925817213150 < E(Y_s)-E(P)
                         < .000006275925817213151 .
\]

This statement concerns a constrained minimum. It makes no claim that all stationary points in the indicated region coincide. A [separate check](../classification/README.md) verifies that this point has index one.

## A trial with exact symmetry

Take an orthonormal frame with first axis along \(Z_1-Z_5\), second along the perpendicular projection of \(Z_0-Z_2\), and third given by their oriented cross product. In that frame use the three generators from exchange.py. Each permutes rows and acts on the first two spatial coordinates by a signed permutation. The spatial actions are the separate sign changes and the coordinate swap. The checker verifies closure, order eight and distinctness of the spatial actions. This gives the full group of signed permutations in two coordinates, isomorphic to the dihedral group of the square. For each of the three measurements a generator reverses its sign, so every fixed tuple satisfies \(Mg=0\).

Average \(Z\) over the group in this frame, normalize each resulting row and return to the original frame. These operations produce a fixed tuple \(B\). The ball calculation verifies the normalizations, \(\delta_Z(B)<10^{-10}\), and \(|E(B)-E(Z)|<10^{-22}\).

## A stationary minimizer on the fixed set

Minimize energy on the closed fixed set subject to \(\delta_Z\le .422\). The trial gives finite energy, so by compactness a minimizer \(Y_s\) exists without collisions. For **any** tuple \(Y\) with \(Mg(Y)=0\) and \(\delta_Z\le.422\), use the bridge comparison about \(Z\) with \(r\) denoting aligned displacement. The gradient norm and absolute measurements at \(Z\) are each below \(10^{-12}\). Hence

\[
 E(Y)-E(Z)\ge .056r^2-10^{-12}r-.55\cdot10^{-24}>-6\cdot10^{-24}.
\]

The coefficient follows from \(.22-6.4(.16)^2>.056\). For \(r\ge10^{-10}\), the right side exceeds \(10^{-22}\). Thus every possible competitor with energy at most \(E(B)\), including \(Y_s\), satisfies \(r<10^{-10}\). The checker verifies the printed energy bounds by enclosing \(E(Z)-E(P)\) with these margins.

The minimizer lies strictly inside the Gram bound since \(\delta_Z\le 2\sqrt{210}\,r\). The group preserves energy and the row-sphere product metric. Its fixed tuple \(Y_s\) has a group-fixed spherical gradient. If this gradient were nonzero, a small step against it followed by row normalization would remain fixed and decrease energy. Thus the full gradient vanishes.

## Uniqueness without the symmetry restriction

Align \(Y_s\) to \(Z\), and apply the bridge expansion with \(X=Y_s\). In the \(10^{-10}\) coordinatewise enclosure around \(Z\), the checker verifies

\[
 JGJ+20U^TU+10W^TW\succ .1I,\qquad
 \|G\|_F<1000,\qquad u^2>.56,\qquad p<2.
\]

For any competing \(Y\) of energy at most \(E(Y_s)\), align to \(Y_s\). The distance \(s=\|Y-Y_s\|_F\) is below \(2\cdot10^{-10}\) by the triangle inequality. Both measurements vanish, so the penalty is exactly zero. The gradient term vanishes as well.

For this tiny distance the crude bounds \(|L_{ij}d|\le2s\) and \(|q_{ij}|\le s^2/2\) suffice. The absolute cubic is bounded by

\[
 \big[210(3\cdot2^5+2.5\cdot2^7\cdot8)+2(.55)210+1000\big]s^3<10^6s^3
\]

for \(s>0\). Here \(\|N\|=.55\) and the radial term is bounded by \(\|G\|_F s^3\). The quartic loss is below \(10^4s^4\) by the same comparison with \(\ell=-1000\). Consequently any \(s>0\) would give

\[
 E(Y)-E(Y_s)\ge s^2(.1-10^6s-10^4s^2)>0.
\]

This proves uniqueness on the whole indicated level set.
