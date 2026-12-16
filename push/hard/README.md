# The exact-contact branch, 36 down to 9

This comparison is conditioned on a crossing-free .44 contact graph
with 57 edges. The earlier [census](../../census/README.md) reduces that
branch to [36 graph6 records](../../hinges/after.g6). The new
[integer factors](cert.xz) prove 27 further strict exclusions, including
all the remaining degree-seven cases. [left.g6](left.g6) has nine records
in their original order. Their zero-based input indices are

~~~
8  9  10  11  13  14  18  29  30
~~~

Index 14 is the candidate. A graph surviving this comparison does not imply
a new local minimum. Nor does an exclusion transfer to a graph with one
contact changed. The [full geometry replay](../logs/geometry.log) and
[integer margins](proof.log) give the accounting.

## Inequality

Apply the [paired-face bound](../../hinges/PROOF.md). On this branch
there are no weak or marked edges. Upper endpoints for nonedges with
zero or one common neighbors can now be taken to be .02 and .39,
respectively, by the [new structural tests](../structure/PROOF.md) at
\(H=0\). For other nonedges use .44. The lower endpoints are
\(2c(.44)^2/(1+(c-1).792)-1\) where \(c\) is the common-neighbor count,
including −1 if \(c=0\). All edges use the full [.44,.792] interval.

Use Legendre orders 1 through 10, with ranks
\((9,6,6,5,4,4,3,3,2,2)\). A useful change is to put **a cubic polynomial
on each shared edge** with opposite signs in its two incident faces.
Its constant is immaterial. In powers of \(t_e-.65\), the coefficients
of degrees 1, 2 and 3 are the stored entries at offsets `SH`, `DG`
and `DG+57`. They cancel in the full sum. They permit a different
redistribution of curvature across each edge while retaining
three-variable tests. Another improvement in the search is to write a
three-vector multiplier as \(z\|z\|\), so that the norm used as a radial
coefficient is exactly \(\|z\|^2\). This removes the derivative singularity
at zero. The verification accepts the resulting vector directly.

## Directed arithmetic and adaptive verification

Use [replay.sh](replay.sh) with Python, NumPy, python-flint and GCC or
equivalent C++20 with 128-bit signed integers. No numerical search or
eigensolver is used. Every witness has an input index and the entire
37-byte adjacency record followed by 1,458 signed little-endian 32-bit
integers with 26 fractional bits. The replay rejects duplicate indices,
checks every adjacency byte, and compares the surviving subsequence.
The smallest proved margin exceeds .000101 in energy units above
167.6416224.

The angular and frame values in [tables.py](tables.py) are constructed
afresh by [Arb](../../hinges/table3.py). The polynomial variables for
one-dimensional contributions are the potential, 10 Legendre values,
two negative chords and three powers of the shifted product. Positive
and negative coefficient signs get separate upper bounds on the second
derivative after multiplication by the interpolation factor. For the cubic
these use the maximum and minimum of \(6(t-.65)\) on both incident
intervals. Each term charged only in one sign needs only that sign's
bound. Use 2,048 cells for a nonedge and 192 per axis for a face. A
nonedge with a nonzero chord multiplier is opposite an edge, so has
at least two common neighbors and lies strictly above −1. All weights
and constants are rounded or charged in the same direction as in the
[original proof](../../hinges/PROOF.md).

[errors.py](errors.py) bounds angular and frame pure second derivatives
on each block of eight fine cells per axis. The determinant is separately
concave, so its lower bound is the smallest corner value. The formulas
are the derivative estimates in the preceding proof, with local extrema
of the block and downward rational square roots. The upper error for
one fine interval is the derivative bound times the squared step over
eight. The error for a block of stride \(s\) is at most \(s^2\) times
the largest fine error in its projection. The checker stores the radial
maxima for strides 1, 2, 4 and 8. The sum of the three interpolation
errors is charged to the smallest of the eight corner values. This
gives a lower bound on every point of the block.

[strict.cpp](strict.cpp) starts with one fine subbox found by descending
from a coarse box. If another box already has a lower bound at least as
large as the best completed lower bound, it cannot lower the final
minimum. All other boxes split into eight children down to stride one.
This is exhaustive regardless of the initial choice. Unlike a full
192-grid traversal, it usually visits only the small part near competing
minima. The value printed as a margin is in units of \(2^{-54}\).

All component bounds are enforced before integer use. Put
\(U_0=2^{26},P_0=2^{28},S=U_0P_0\). The maximum row count is nine and
a Gram entry uses at most \(9U_0^2\). Coefficient absolute sums are
at most \(24U_0\) before signed redistributions and \(60U_0\) after
them. Table entries have magnitude at most \(4P_0\). The largest
radial accumulator is at most \(240S\) before small rounding corrections.
For a face the three radial terms cost at most \(48S\) in absolute
value and the twelve feature products at most \(96S\).
The radial errors are at most \(S/8\) per axis per unit cell and
the feature error table is below \(2^{18}\) per component before
multiplication by its coefficient. These totals, including the factor
64 on the coarsest error, remain below \(512S=2^{63}\). The accumulated
sum over all faces and pairs uses signed 128-bit integers. The nonnegative
square root rounding uses integer bisection. No comparison depends on
floating output.

## Discovery

The separate scripts in `search` are exploratory. Fits were obtained in
successive schedules with warm starts from the original degree-six factors,
higher ranks, the new interval endpoints, cubic redistribution and the
smooth norm parametrization. The discovery runs included rejected numerical
proposals. Only [the saved factors](cert.xz) enter the proof. A failed
proposal cannot remove a graph.
