# Three charges determined by force balance

**Theorem.** On every surviving row a global minimizer for 21 charges is uniquely determined up to an orthogonal transformation by [33 specified contact products](force33.json) in suitable labels. The 18 retained points are reconstructed explicitly. The other three are uniquely determined among admissible completions by stationarity at three retained points. Existence for an arbitrary set of inputs is not implied. The remaining force equations require only 33 scalar tests.

This result already applies to the [earlier list of 63 rows](../joint/README.md). The numerical part of the uniqueness argument uses four energy comparisons and two polynomials in one variable. The second polynomial is only used to improve the error bound for approximate recovery.

[Four comparisons](sums.py) · [14,432-byte witness](sum.xz) · [Analytic checks and recovery](inverse.py) · [Widths](taylor.py) · [Replay](verified.log)

## 1. Choosing the three points

Use the main labels of the [contact chart](../joint/chart.json) followed by one of the eight checked permutations of \(C\). In the new order put
\[
 (a_0,a_1,a_2)=(0,9,20),\qquad (b_0,b_1,b_2)=(4,2,17),\qquad
 t_{ij}=Y_i\cdot Y_j,\qquad z_i=t_{a_i b_i}.
\]
The three products \(z_i\) are contacts, so \(.44\le z_i<.7915\). For each row we can choose the permutation **before** knowing the products, so that
\[
 \left(t_{a_i b_j}\right)_{ij}
 \quad\text{has the off-diagonal strict upper bounds}\quad
 \begin{pmatrix}
 *&.44&.02\\
 .02&*&.02\\
 .02&.02&*
 \end{pmatrix},
 \qquad
 \boxed{z_0+z_1+\tfrac34z_2>1.65.}                         \tag{1}
\]
The off-diagonal bounds follow by interval inclusion. For the weighted sum the [checker](sums.py) maps the three slots and **every interval** to the earlier graph record. A checked automorphism of that record may also be used. Group rows with the same record and the same three slots, allowing the two weight-one slots to interchange. Use the coordinatewise hull of the transported intervals followed by the [existing geometric implications](../continuum/PROOF.md#2-propagation-within-each-product-box).

| Case | Weight-one slots | Weight-three-quarters slot | Rows |
|---|---|---:|---:|
| 3 | 0, 165 | 195 | 27 |
| 7 | 138, 207 | 4 | 12 |
| 8 | 62, 206 | 112 | 6 |
| 8 | 155, 209 | 20 | 18 |

Under the negation of the strict sum bound, a nonnegative multiple of \(1000z_0+1000z_1+750z_2-1650\) can be added to the [earlier lower comparison](../continuum/PROOF.md#3-the-lower-bound-evaluated-at-a-node). The [affine modification](priced.py) changes the coefficient of \(P_1(t)=t\) at each named slot and the constant. These additions are exact integers in the existing coefficient units. The same coefficient size guards and interpolation losses apply. Each of the four returned lower bounds is positive. See [the calculation](verified.log). The inequalities are valid for every row in the corresponding group. Nothing in this choice assumes symmetry of \(Y\).

The permutation used for (1) can differ from the permutation taking the worst spoke to the representative of an exterior case. [front.py](front.py) exports the map `force_to_event` from these recovery labels to the current event labels. All restrictions need to move with the points.

## 2. A two-sided secant estimate for the Coulomb force

For a fixed unit vector \(x\) let
\[
 g(t)=(2-2t)^{-3/2},\qquad
 K(t)=\tfrac12(3+t)g(t),\qquad
 W_x(y)=g(x\cdot y)(y-(x\cdot y)x).
\]
For unit vectors \(y,z\ne x\), put \(t=x\cdot y,\ s=x\cdot z\). Then
\[
 \boxed{
 \sqrt{g(t)g(s)}\,\|y-z\|
 \ \le\ \|W_x(y)-W_x(z)\|
 \ \le\ \tfrac12\big(K(t)+K(s)\big)\|y-z\| .}            \tag{2}
\]
This estimate uses the chordal distance directly, including when the two points lie on opposite sides in azimuth.

Write the polar angles as \(2\alpha,2\beta\) and put \(u=\sin\alpha,\ v=\sin\beta,\ c=\cos\alpha,\ d=\cos\beta\). Let \(\xi,\eta\) be the azimuthal unit vectors. In the squared chord distance the azimuthal term is \(\sin(2\alpha)\sin(2\beta)\|\xi-\eta\|^2\). The corresponding term in the squared force distance is exactly \(g(t)g(s)\) times this. Its ratio is therefore covered by (2), since \(K\ge g\) and an arithmetic mean dominates the geometric mean.

For the remaining meridional part divide the difference of the force lengths \(c/(4u^2)\) and \(d/(4v^2)\) in absolute value by the chord \(2|\sin(\beta-\alpha)|\). The quotient is
\[
 L=\frac{(1+cd)(u+v)}{8u^2v^2(1+cd+uv)}.
\]
Use \(1+cd\ge uv\) and \(u+v\ge2\sqrt{uv}\) for the lower bound \(1/(8(uv)^{3/2})\). For the upper bound put \(p=uv\). Since \(cd+p\le1\),
\[
 \frac{16u^3v^3 L}{u+v}
 =\frac{2p(1+cd)}{1+cd+p}
 \le p(2-p)
 \le p(2-p)+2(u-v)^2
 =\frac{(2-u^2)v^3+(2-v^2)u^3}{u+v}.
\]
The last expression gives precisely the arithmetic mean of the two \(K\)'s after undoing the scaling. This proves (2). Equal polar angles have zero meridional difference. At an antipode the azimuthal term vanishes, so any azimuthal direction works.

## 3. Why the weighted sum suffices

Consider two possible completions of the same 18 retained vectors. Let \(d_i\) denote the distance between the two versions of \(Y_{b_i}\), and \(s_i\) the mean of their two diagonal products \(z_i\). Put \(r_i=(2-2s_i)^{3/2}\). The lower constant in (2) is at least \(1/r_i\) by the arithmetic-geometric mean inequality on the two squared chord lengths.

For each anchor \(Y_{a_i}\), subtract the two equations \(\sum_{k\ne a_i}W_{Y_{a_i}}(Y_k)=0\). The 17 fixed terms cancel. By (1), (2) and monotonicity of \(K\), the nonnegative vector \(d\) satisfies \(d\le Md\) componentwise, where
\[
 M=\operatorname{diag}(r_0,r_1,r_2)
 \begin{pmatrix}0&y&x\\x&0&x\\x&x&0\end{pmatrix},\qquad
 x=.551>K(.02),\quad y=1.452>K(.44).
\]
The determinant of \(I-M\) is \(1-F\), where
\[
 F=xy\,r_0 r_1+x^2r_2(r_0+r_1)+x^2(x+y)r_0r_1r_2.
\]
We show \(F<.988\) on the whole domain. For fixed \(s_0+s_1\) set \(a=\sqrt{2-2s_0}\ge b=\sqrt{2-2s_1}\) after interchanging them if necessary. As \(s_0\) decreases at unit rate and \(s_1\) increases at the same rate, the derivatives of \(r_0+r_1\) and \(r_0r_1\) are \(3(a-b)\) and \(-3ab(a^2-b^2)\). The negative contribution dominates for \(a>b\) because
\[
 x^2 r_2 \le x^2(1.186) < xy\cdot 2(.417)(.645)
 \le xy\,ab(a+b).
\]
Hence the largest value occurs at equal products. By monotonicity and (1), bound it by taking \(s_0=s_1=(1.65-.75t)/2\), \(t=s_2\). Set \(u=.35+.75t,\ v=2-2t\). Now \(r_0r_1=u^3\), \(r_0+r_1\le u(u+1)\), and \(r_2\le v(v+1)/2\). Thus
\[
 F\le xy\,u^3+\frac{x^2}{2}\big[u(u+1)+(x+y)u^3\big]\,v(v+1).
\]
On \([.44,.7915]\) the six degree-five Bernstein coefficients of this polynomial, rounded upward to millionths, are
\[
 (890328,\ 923946,\ 948103,\ 963531,\ 973724,\ 987697).
\]
The [exact rational test](inverse.py) uses the identity for the coefficient of index \(i\) of \(\sum p_k z^k\) on the unit interval, namely \(\sum_{k\le i}p_k\binom ik/\binom5k\). If the weighted mean sum exceeds 1.77, using \(u=.23+.75t\) gives \(F<.683\).

Every diagonal cofactor of \(I-M\) is positive, since the corresponding two-cycle product is at most \(F\). The other entries of its adjugate are \(M_{ij}+M_{ik}M_{kj}\) for distinct indices. Hence the inverse is entrywise nonnegative and \(d\le Md\) forces \(d=0\). In fact the spectral radius is below .996, as scaling \(M\) by \(1/.996\) increases \(F\) by a factor at most \(1/.996^3\).

This is a uniqueness argument for admissible completions. No assumption is made that arbitrary iteration stays in the weighted half-space or that a stationary solution exists at every input.

## 4. Reconstruction and the remaining equations

[The fixed chart](force33.json) starts at \((19,14,9)\) and uses 16 consistently oriented triangles in \(C\). The [positive-root construction](../core/FORCES.md#1-retain-19-points) recovers the 18 retained unit vectors from 33 products. Every base is known before use. The face Gram determinants exceed .104. All eight relevant relabellings respect the triangle orientations up to one reflection.

The argument in Section 3 applies equally well if one completion is replaced by any trial triple of unit vectors satisfying the diagonal bounds, the sum and the cross bounds. Let \(e_i\) bound the norm of the force residual at the corresponding anchor. Then
\[
       d\le (I-M)^{-1}\operatorname{diag}(r_i)e.
\]
The diagonal products of the exact solution can be bounded below by .44 in computing upper bounds on \(r_i\). Use these componentwise upper bounds for the numerator of the inverse, replacing its diagonal cofactors by 1. A lower bound on the denominator is the maximum of the directly evaluated lower bound and .012. For trial sum above 1.89, the weighted mean exceeds 1.77 and the second denominator bound .317 is available. The [code](inverse.py) chooses trial vectors by midpoint iterations and normalization. Only the subsequent interval residual matters. When a trial cannot be validated the unit coordinate enclosures remain available. On wide boxes the force routine intersects coordinate enclosures with the unit limits and evaluates the increasing weight \(g\) at both endpoints of the product enclosure. The known cap .7915 keeps the denominator positive.

For an admissible completion satisfying the three anchor equations, let \(H_i\) be the cross product of \(Y_i\) with its total tangential force. Impose \(H_i\cdot Y_j=H_i\cdot(Y_i\times Y_j)=0\) for the 16 contact pairs in `torque`, two independent tests at each vertex other than the three anchors and vertices 14 and 19. Pairwise cancellation gives \(\sum_i H_i=0\), so only \(H_{14}=-H_{19}\) can remain. Perpendicularity at both points leaves the last equation \(H_{14}\cdot(Y_{14}\times Y_{19})=0\). This gives **33 scalar residuals**. If an interval residual omits zero the box is excluded. No claim about the rank of the residual Jacobian is needed.

## 5. A width test on all 33 inputs

If the input products are simultaneously within **.00070** of the exchange table in these labels, any covered stationary completion has aligned distance below .234. Thus [the .24499 aligned criterion](../gate/README.md) suffices for entry. This width concerns a different set of products from the earlier 35-input test.

[taylor.py](taylor.py) uses the [edge-frame transport argument](../core/FORCES.md#4-checking-the-other-two-spokes) with a vector output. Start from the root edge frame. For every other vertex the output is a product of rotations applied to a unit vector. The derivative for a variable angle with oriented spatial axis \(n\) is \(n\times Y_i^0\) at the reference. The same length and angle derivatives as before give a linear expression in the 33 normalized changes. With \(L\) the sum of absolute angle change bounds and \(B\) the sum of first-derivative variation errors, the vector remainder is at most \(B+L^2/2\) by the product rule.

Use the three omitted reference vectors as the trial. Carry each Cartesian coordinate as \(a+b\cdot\epsilon+R\) with \(|\epsilon_i|\le1,\ |R|\le c\). For a product of two such expressions the extra error beyond its constant and linear terms is at most \(|a|c'+|a'|c+(\|b\|_1+c)(\|b'\|_1+c')\). For \(g(t)\) apply Taylor's formula with \(g''(t)=15(2-2t)^{-7/2}\). This retains cancellation in each anchor's force sum. The trial inequalities hold over the whole input box.

After each residual estimate the current distance bounds \(d_j\) give lower bounds \(z_j^{\rm trial}-d_j\) for the unknown diagonal products and upper bounds \(t_{a_i b_j}^{\rm trial}+d_j\) on the off-diagonals. Intersect with the original limits and apply the arithmetic mean in (2) to sharpen the matrix entries. Fourteen such passes give the stated bound after adding squared errors of the retained and omitted points. Each pass is an implication. There is no need to assume convergence. [The controls](controls.py) separately check signed perturbations and the force rejection logic.
