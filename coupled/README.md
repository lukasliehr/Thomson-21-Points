# Coupling the angles of the 38 faces

The starting point is the [three-family reduction](../CONTINUOUS.md). Use its labellings, the selected geodesic triangulation \(T\), the actual contacts \(G\) at product at least .44, and the plane graph \(R\) obtained by erasing the two diagonals of each crossing. Let \(U=167.6416224\). All pair indices and representative numbers start at zero.

## What is checked

[finish.py](finish.py) verifies the [marked and extremal archive](../prune/README.md), checks its exact surviving indices and the [crossing estimates](../prune/RIM.md), and then verifies [four weak edges](w4.xz), [other unmarked assignments](exact.xz), [further subdivisions](last.xz) and [the final exclusions](extra.xz). The sets of excluded \((j,i)\) must be disjoint. The complement is [live.json](live.json). The [signed archive](signed.xz) must cover exactly this complement. The proofs use the old [assignment restrictions](../continuum/CONTACTS.md) and [split convention](../continuum/PROOF.md#4-covering-and-symmetry).

Each compressed file contains a JSON array with entries `[j,i,S,record,digest,node]`. Family \(j\), index \(i\), the complete set of toggled pair slots \(S\) and the graph6 record are matched against [the 390 input representatives](../continuum/open_patterns.json). The digest binds the 210 initial endpoint pairs as little-endian 32-bit integers. [verify.py](verify.py) reconstructs the exact-assignment box before reading a tree. All bounds at a split are in millionths.

* `["B",t,v,left,right]` branches at pair slot \(t\), value \(v\). The left side takes \(10^6 t_{ij}<v\). The right side imposes the complementary weak lower bound simultaneously on **all** images under verified permutations preserving the current box. If an image violates this bound, relabel to the left child. The half-open intervals preserve the entire contact assignment.
* `["E"]` requires a contradiction in the interval propagation. `["L",cap,x]` and `["H",cap,x]` use the earlier integer kernels. For the signed result with returned integer \(z\) the bound on \(E-U\) is \(z/(2^{28}x_{991})\) with \(x_{991}>0\).
* `["Q",depth,tol,x]` uses the adaptive comparison below. Its returned binary64 number is a lower bound in energy units and is read as an exact rational. Neither the subdivision depth nor the tolerance contributes a positive error allowance.

Every nonempty exclusion leaf has to give a strictly positive lower bound. On a signed tree take the minimum over its leaves, add \(U\) and round **strictly** down to a decimal with ten places, as in [the earlier proof](../continuum/PROOF.md#5-retaining-a-quantitative-global-lower-bound). [energy.json](energy.json) stores `[i,endpoint,path,leaf_count]` under each family, where the path to the weakest leaf uses 0 for left and 1 for right. Only the finite list of surviving assignments matters for the global bound, because a global minimizer exists and is covered. A negative signed result cannot exclude its box.

## A quadratic identity on the triangulated sphere

Use the 57 edge deviations \(d_e=t_e-c_e\), with one common center per edge. Each face has three corner angles \(\alpha_{fi}\), with products indexed by the **opposite** corner. Starting from arbitrary constants \(a^0_{fi}\), put
\[
 a_{fi}=a^0_{fi}+\frac{2\pi-\sum_{g\ni i}a^0_{gi}}{\deg_T(i)},\qquad
 z_{fi}=\alpha_{fi}-a_{fi}.
\]
Vertex winding gives \(\sum_{f\ni i}z_{fi}=0\) exactly. No center is assumed to be realized.

At face \(f\) subtract the quadratic \(h_f^T K_f h_f\), with
\(h_f=(d_f,z_f)\) and a symmetric \(6\times6\) matrix \(K_f\).
A single such quadratic may be negative. The sum is nonnegative by the following independent test. Assemble its full symmetric matrix \(H\) on the 57 shared edges and 114 separate corner angles. Eliminate the last corner at each vertex by the zero-sum equation, giving a matrix \(A\) with 150 columns. Require
\[
                 A^T H A\succ0 .
\]
[scalar.py](scalar.py) uses integers with a common denominator \(2^{34}\) omitted. Each stored absolute numerator is at most \(2^{42}\). At most two copies enter any coefficient, and a column of \(A\) contains at most two signed units. Thus all partial and final sums in the two signed 64-bit matrix products fit. An approximate inverse Cholesky factor supplies a proposed integer matrix \(P\). The congruence \(P(A^THA)P^T\) uses arbitrary precision integers. Positive diagonal and strict diagonal dominance prove positive definiteness and simultaneously imply that the square \(P\) is nonsingular. Floating-point factorization need not be accurate for this implication.

The test adapts the angular correction in `~/N23-route/beyond/current/crown/README.md` on Worldstream. Here arbitrary dyadic local matrices are checked directly. The proof uses the angle equations for the 21-point completion. It imports no result about a different number of charges.

## The functions tested on an exact assignment

[adapt.cpp](adapt.cpp) uses the [two-face inequalities](../hinges/PROOF.md) and [diagonal comparisons](../continuum/PROOF.md#3-the-lower-bound-evaluated-at-a-node). The first 1,391 entries retain the earlier roles with denominator \(2^{34}\) and the coefficient of energy fixed at one. Discrete budgets and constant weak-edge transfers are omitted. For a lifted leaf the next 38 blocks of 27 entries contain three raw angle centers, three edge centers, and the upper triangle of \(K_f\) in row order. The order of sorted triples is verified and edge centers must agree.

Write \(Z_k=F_k^T F_k\) for the six harmonic blocks with respectively 9, 3, 4, 3, 2 and 4 rows in the arrays. The radial function at a pair is
\[
 r_{ij}(t)=(2-2t)^{-1/2}-2\sum_{k=1}^6 Z_{k,ij}P_k(t).
\]
Start with the constant \(-U-\sum_k\operatorname{tr} Z_k-2\pi\sum_i\ell_i\). Harmonic positivity justifies subtracting the squares. Charge the radial function once on a nonedge and half on each face of an edge. Add \(\ell_i\alpha_{fi}\) at each corner. The signed transfer on the two copies of an edge uses opposite signs and a cubic without constant in \(t-.65\). On weak edges add the extra weak slope to the linear coefficient. This cancels since the status of each edge is fixed throughout the box.

For each edge order its incident faces lexicographically. Charge the linear frame coordinates on its two faces and the two negative chord terms on the opposite pair, with the orientations of [the hinge proof](../hinges/PROOF.md). Count every occurrence when the same opposite pair occurs more than once. For face products \(a,b,f\) in cyclic order define
\[
 D=1+2abf-a^2-b^2-f^2,\quad d=\sqrt D,\quad R_a=b+f-1-a.
\]
At a weak side use \((\lambda_a+\mu_a(.44-a)/.141)R_a/d\).
At a strong side use \(\nu_aR_a(.59-a)_+^2/.15^2\), requiring a unique opposite incidence if \(\nu_a\ne0\). All three multipliers are nonnegative and are shared across the edge. The two incident contributions sum to a nonpositive quantity. Finally subtract the angle quadratics. Summing all these terms on a true configuration gives at most \(E-U\). Taking separate lower bounds on the 38 faces and 153 nonedges only weakens the comparison.

## Directed adaptive interpolation

On a scalar interval of width \(s\), a twice differentiable function lies above its linear interpolant minus \(s^2\max(0,\sup g'')/8\). The same estimate holds across a piecewise smooth join with continuous first derivative by integrating the second derivative bound. Tensor interpolation adds these losses, since each interpolation operator takes convex combinations. We enclose the pure second derivatives of the **sum** of the terms on one face. This retains cancellations between terms.

For differentiation in \(a\), put \(e=bf-a\) and \(S=(1-a^2)^{-1}\). The angles opposite \(a,b\) obey
\[
 \alpha_a'=-1/d,\qquad \alpha_a''=e/d^3,\qquad
 \alpha_b'=(f-ab)S/d,\qquad
 \alpha_b''=(2af-b(1+a^2))S^2/d-\alpha_b'e/d^2 .
\]
Exchange \(b,f\) for the remaining angle. The quadratic contributes
\(-2(h')^T K h'-2(Kh)\cdot h''\), with the latter term combined into the angle coefficients. For the normal coordinates \(d/\sqrt{1-t^2}\), use \(d'=e/d\), \(d''=-(1-b^2)(1-f^2)/d^3\) and
\[
 (\sqrt S)'=aS^{3/2},\qquad (\sqrt S)''=(1+2a^2)S^{5/2}.
\]
For \(A=(b+f)/\sqrt{2+2a}\) and \(B=(f-b)/\sqrt{2-2a}\) only the denominator variable contributes a pure second derivative, respectively \(3A/(2+2a)^2\) and \(3B/(2-2a)^2\). For the weak numerator sum \(z\) use
\[
 (z/d)''=z''/d+(z-2z'e)/d^3+3ze^2/d^5 .
\]
Below .59 the strong term's second derivative without its multiplier is \((2R_a+4(.59-a))/.15^2\). Above .59 it vanishes. At the join take a common upper bound.

The ordinary determinant on the cell is at least the minimum at the corners by separate concavity. Its maximum is at most the maximum corner determinant plus \(\sum s_i^2/4\), and at most one by the Gram interpretation. For the shifted determinant use \(r=1-.806^2\) and \(x_i=t_i-.806^2\). By [the plane height theorem](../continuum/PROOF.md#1-the-plane-of-every-triangle-stays-away-from-the-origin),
\[
       r^3+2x_1x_2x_3-r\sum x_i^2\ge0.
\]
The exact trilinear interpolation error of this expression is \(r\sum(t_i-l_i)(u_i-t_i)\). Hence the true corner weights have nonnegative weighted sum of the **upper** corner determinants increased by \(r\sum s_i^2/4\). Minimize the corner value lower bounds over that relaxed probability simplex. Its vertices are the allowed corners and the cut points of all segments joining opposite signs. The code tests all potentially improving segments. An uncertain positive denominator permits taking the lower of the two corner values. If even the largest corrected filter is negative, the cell is infeasible.

A face priority queue covers the cell by eight children at every subdivision. The minimum over all terminal and unexpanded lower bounds is valid at every stopping time. A bound already above an accepted terminal lower bound cannot lower this minimum. The univariate recursion for nonedges uses two children and the same principle. A sentinel of \(10^6\) for an infeasible cell cannot affect a feasible minimum, since corner values are checked below \(10^3\) in magnitude. If the entire face domain is infeasible the comparison is vacuous.

### Arithmetic and controls

[interval.hpp](interval.hpp) assumes IEEE binary64 with correctly rounded elementary arithmetic and square root, round to nearest, no contraction or fast math. Each rounded result \(v\) is enlarged outward by \((1+|v|)2^{-50}\). With unit roundoff \(2^{-53}\) this exceeds the rounding error of the original operation and the rounding of the padding and final endpoint. The absolute part also covers underflow. The dyadic input and all raw sums of at most two signed dyadic coefficients are exactly representable. The bounded inputs, positive determinant and denominators on the stated product cubes keep the operations far from overflow. Univariate plus chords are used only for opposite products above \(-.821\).

To evaluate an angle use \(\pi/2-\arctan((a-bf)/d)\). Three half-angle reductions take the arctangent argument to a checked magnitude below .2. The alternating polynomial through degree 23 then has propagated error at most \(8(.2)^{25}/25<10^{-16}\), charged explicitly. The endpoints for \(\pi\) are the binary64 neighbors on either side of its nearest value.

[controls.py](controls.py) separately differentiates the defining functions with Arb series at 180 sample faces, including points near the two joins. It checks the value and curvature enclosures and tests rejection of damaged matrices, trees and parameters. These are implementation controls. The proof of the inequalities on whole boxes comes from directed interpolation.

The optimizers, estimates of constrained minimizers and choices of subdivision axes do not enter any acceptance test. [Search notes](SEARCH.md) describe their role.
