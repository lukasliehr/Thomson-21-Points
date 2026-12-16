# A single affine stopping test in the labelled products

This is an alternative to carrying a quadratic Gram penalty through a
branch. It gives a **sufficient** test. It need not dominate a Gram ball.
It does not assume stationarity of the unknown configuration.

Let \(X\) be any one of the proposed unit-row centers and \(Y\) the
unknown unit-row array. Put \(R=X^TX\), \(P=XR^{-1}X^T\), and
\[
 D_X(Y)=\|(I-P)Y\|_F^2
       =18-2\sum_{i<j}P_{ij}t_{ij}(Y).
\]
The constant is 21 minus the trace 3 of the projection. Thus this
quantity is affine in the 210 unknown products. Each integer row of
[cuts.json](cuts.json) encodes
\[
 18+2^{-42}\sum_{i<j}w_{ij}t_{ij}\le 10^{-6}\,\mathrm{limit}.
\]
The pair order is lexicographic on \(i<j\), starting at zero.
[linear.py](linear.py) verifies the weights, center conditioning, and
conclusion by ball arithmetic. It allows \(3\cdot10^{-10}\) in the true
score for coefficient rounding, since every tested weight is within two
integer units of \(-2^{43}P_{ij}\).

For example the candidate and exchange comparisons respectively follow
from the tests with limits 9566 and 8479. The third test with limit
7284 gives entry to the second exclusion ball. For a numbered center,
also retain the signed comparisons specified in the
[stationary note](../stationary/README.md). These last entries yield
exclusion for the corresponding exact graph. Permutations must be
applied to the score and all comparisons together. For records 9 and 14
use [the checked maps](../stationary/targets.py) to order the rows.

## Proof of the conversion

Write \(Y=XM+V\), where \(M=R^{-1}X^TY\) and \(X^TV=0\). Put
\(e=\|V\|_F\), \(S=MM^T-I\), \(t=\|S\|_F\).
Let \(B\) send a symmetric three by three matrix \(S\), in Frobenius
orthonormal coordinates, to \(q_i=x_i^TSx_i\). Use certified constants
\(R\prec L I\), \(B^TB\succ a I\). Then
\[
 \|(I-P)\operatorname{diag}(q)X\|_F^2
 =\|q\|^2-\|R^{-1/2}X^T\operatorname{diag}(q)X\|_F^2
 \le(1-a/L)\|q\|^2.
\]
Here the symmetric coordinates of the last unscaled matrix are
\(B^Tq\), and \(q\) is in the image of \(B\), where
\(\|B^Tq\|^2\ge a\|q\|^2\).

The unit constraints give
\(q_i=-2(x_i^TM) V_i^T-\|V_i\|^2\) in row notation.
Multiply by \(q_i\), sum, and use \(X^TV=0\) to insert \(I-P\).
Cauchy–Schwarz and \(\|M\|_{op}\le\sqrt{1+t}\) imply
\[
 \sqrt a\,t\le \|q\|\le
 2\sqrt{1-a/L}\,e\sqrt{1+t}+e^2 .
\]
The zero case is immediate. The larger root in \(\sqrt{1+t}\) gives
an upper bound on \(t\). The program checks it is less than one.
For an orthogonal polar factor \(O\) of \(M\), the singular values give
\[
 d(Y,X)^2\le\|Y-XO\|_F^2
 \le e^2+L\left(\frac{t}{1+\sqrt{1-t}}\right)^2.
\]
This is the scalar comparison used for each stored limit. The strict
alignment targets for the numbered records are \(r-10^{-5}\), safely
inside \(d^2<.999999r^2\) in the displacement proof of
[checkballs.py](../stationary/checkballs.py). For the exchange table
the verified bound is .1629. The reflection and averaging inequalities
of [the bridge](../../bridge/README.md) give
\(.1629^2+.05357^2+2(.00251)(.1629)<.17399^2\), as needed.

## Use with an energy bound

If a branch has no active prices except the required signed comparisons,
a lower bound on \(E-\lambda(18+2^{-42}w\cdot g-10^{-6}\mathrm{limit})\)
strictly exceeding the trial energy, for \(\lambda\ge0\), excludes the
exterior of this affine cut. Equivalently, test the exterior by adding
the corresponding multiplier to the radial costs. This adds only a
constant and terms linear in each product. Checking the implication is
different from obtaining such a dual on every open branch.
