# Eliminating two points by stationarity

**Result.** In either exterior case a global minimizer is determined up to an orthogonal transformation by the same **35 contact products**. Both distinguished products are among the 35. After reconstruction the remaining stationarity test consists of 35 scalar equations. The two exterior cases still have to be excluded.

The argument through Section 3 uses only the [63-row theorem](../joint/README.md) with its [oriented triangles](../joint/chart.json) and [invariant envelope](../joint/events.json). It adds no energy comparisons. Here \(t_{ij}=x_i\cdot x_j\) and \(C\) is the common 52-edge graph. The labels can be moved by any of the eight checked permutations of \(C\).

[35 inputs and equation indices](force35.json) · [Contraction checker](forces.py) · [Product bounds](turns.py) · [Checks](forces.log)

## 1. Retain 19 points

Remove points **5 and 17**. Starting with the oriented triangle \((15,10,4)\), use the [17 listed triangles](force35.json) in order. With \(a,b\) already reconstructed, append point \(k\) using only \(p=t_{ak},q=t_{bk}\) and the earlier input \(t=t_{ab}\). Write
\[
 D=1+2tpq-t^2-p^2-q^2,\qquad
 x_k=\frac{(p-tq)x_a+(q-tp)x_b+\sqrt D(x_a\times x_b)}{1-t^2}.
\]
The root edge is placed at \((1,0,0),(t,\sqrt{1-t^2},0)\). The positive square root is forced by the orientations after a possible common reflection. The checker verifies all 17 orientations under all eight permutations, all base incidences and all 35 distinct contacts. Every input lies in \([.44,.7915]\). Throughout the cube \(1-t^2>.373\) and \(D>.104\) by separate concavity and the eight corner tests. No choice of a diagonal in a quadrilateral enters.

The input includes 14 of the 16 spokes in the two [short tests](SHORT.md), including 8–14 and 3–12. Only 9–13 and 13–19 must be recovered. Neither involves a removed point.

## 2. A contraction for both missing points

For a fixed unit vector \(x\), let \(P_x=I-xx^T\) and write
\[
 W_x(y)=\frac{P_xy}{(2-2x\cdot y)^{3/2}}.
\]
At a stationary tuple the sum of these vectors over the other 20 points is zero at every \(x\). Use stationarity at **0** to solve for point **5** and at **6** to solve for **17**. The four key bounds already follow from the old common envelope.
\[
 t_{0,5},t_{6,17}\ge .44,\qquad t_{0,17},t_{6,5}<.02 .
\]
For either equation let \(F\) be the sum of the 18 known contributions and the contribution from the other missing point. We must solve \(W_x(y)=-F\) for the desired unit point \(y\). With \(u=x\cdot y\) we have
\[
 m(u)^2=\|F\|^2=\frac{1+u}{8(1-u)^2},\qquad
 u=1-\frac4{1+\sqrt{1+64\|F\|^2}},\qquad
 y=u x-(2-2u)^{3/2}F .
\]
The norm is strictly increasing with \(u\). This removes the ambiguity that would arise from distances alone.

To define a map everywhere on two closed unit balls, make the following two continuous extensions.

* In the inverse formula replace \(u\) by \(\max(u,\ell)\) in both places, with \(\ell=.44\). Inside the disk \(\|F\|\le m(\ell)\) this fills in the cap by a flat disk. All image points have norm at most one.
* In the other missing point's contribution to \(F\), replace \(x\cdot y\) in the denominator by \(\min(x\cdot y,c)\), with \(c=.02\). Leave the projection in the numerator unchanged. For retained pairs the denominator can likewise use the known upper cap .7915.

Both extensions preserve every admissible stationary tuple. Here are uniform Lipschitz bounds for the maps. On the outside of the inverse disk the azimuthal derivative has norm \((2-2u)^{3/2}\). The radial derivative has norm
\[
 \frac{1}{\sqrt{1-u^2}\,m'(u)}=\frac{2(2-2u)^{3/2}}{3+u}.
\]
The two directions have orthogonal images. Inside the disk the map is affine with derivative norm \((2-2\ell)^{3/2}\). Integrating along a segment across the circle gives that same global upper bound.

For the other contribution let \(s=x\cdot y\le c\), and decompose an increment as \(v+\lambda x\) with \(v\perp x\). Its derivative is
\[
 (2-2s)^{-3/2}\left(v+\frac{3\lambda}{2(1-s)}P_xy\right).
\]
Since \(\|y\|\le1\), its norm on unit increments is at most
\[
 D_c=(2-2c)^{-3/2}\sqrt{1+\frac{9}{4(1-c)^2}}.
\]
Above the cut the denominator is constant and the same bound holds. Use the segment argument again.

Let \(\mathcal T\) perform the two updates simultaneously. Use the maximum of the two Euclidean error norms. Each component depends on just the other missing point, so
\[
 \operatorname{Lip}(\mathcal T)\le D_c(2-2\ell)^{3/2}<.80 .
\]
With the stronger outer-edge bounds **.521** on 0–5 and **.537** on 6–17 one may use \(\ell=.521\) for both, giving **a factor below .63**. The checker squares these comparisons and verifies them over the rationals. The stronger floors are an additional hypothesis for that variant.

The closed product of balls is complete. There is a unique fixed point for each retained configuration, and the two omitted points in any admissible tuple must equal it. For **any** guess \(G\) in the balls,
\[
 \|Y-G\|_{\max}\le \frac{\|\mathcal T(G)-G\|_{\max}}{1-\kappa},
 \qquad \kappa=.80\ \text{or}\ .63.
\]
This follows by the triangle inequality and contraction. Hence a finite interval calculation encloses the missing points without any subdivision of their four angular coordinates. An arbitrary fixed point of the extended map can lie inside the ball. A solution must respect the original unit lengths, all product restrictions and the other hypotheses.

## 3. Exactly 35 residuals suffice

For a reconstructed tuple satisfying the unit and product restrictions, both omitted-point inversions are genuine. On the flat part of the inverse disk a unit output is possible only on its boundary. Thus stationarity at 0 and 6 holds. Write
\[
 H_i=x_i\times\sum_{j\ne i}W_{x_i}(x_j).
\]
The sum of the \(H_i\) is zero by cancellation pair by pair. Each \(H_i\) is tangent, and it vanishes precisely at force balance. At every vertex except \(0,6,15,10\), use the contact \(j\) in the `torque` list and impose
\[
  H_i\cdot x_j=H_i\cdot(x_i\times x_j)=0.
\]
The two tangent directions are independent, so these 34 equations leave only \(H_{15}=-H_{10}\). This vector is perpendicular to both \(x_{15}\) and \(x_{10}\). The last scalar equation \(H_{15}\cdot(x_{15}\times x_{10})=0\) finishes the test. The root edge has product below .7915.

These equations give a square system for the search. No nonsingularity of its Jacobian or uniqueness of its roots is asserted. For interval exclusion it suffices to show one residual is separated from zero. The [implementation](forces.py) uses Arb throughout. Midpoint iterations in `enclose` choose guesses only. The proof of the enclosure comes from the residual on the entire input box.

~~~python
from flint import arb, ctx
from core import forces
ctx.prec = 192
plan = forces.chart()
# bounds is a 210-row list of integer endpoint pairs in the exterior labels.
b = dict(zip(forces.pairs, bounds, strict=True))
def interval(lo, hi):
    return arb(lo).union(arb(hi)) / 10**6
values = [interval(*b[e]) for e in plan["coordinates"]]
X = forces.enclose(plan, values)
residual = forces.equations(plan, X)
excluded = any(v > 0 or v < 0 for v in residual)
~~~

Wide boxes can give weak enclosures. If `excluded` is false the test is inconclusive. The [controls](forces.log) include the normalized trial, exchange and second tables. They test the formula on approximate configurations. They do not prove exact stationarity of the tables.

## 4. Checking the other two spokes

There are also sufficient tests involving just the 35 measured inputs, independent of the force recovery. Let \(s_e\) be their products in the normalized [exchange table](../bridge/saddle.txt). If every input satisfies \(|t_e-s_e|\le w\), then [turns.py](turns.py) proves the following bounds.

| \(w\) | \(t_{9,13}\) above | \(t_{13,19}\) above | All eight A products above | All eight B products above |
|---:|---:|---:|---:|---:|
| .00046 | .66873 | .62918 | .658 | .629 |
| .00107 | .66111 | .61923 | .648 | .619 |

The first line suffices with the [short certificate](SHORT.md). The second uses the stronger entry theorem when inferring uniqueness. No earlier width bound for a different list of edges was used.

For the proof use the orthonormal frame on directed edge \((a,b)\) whose first axis is \(x_a\), whose second is the normalized projection of \(x_b\) onto its tangent plane and whose third is their cross product. Paths of frames have two kinds of steps.

* Reversing the edge turns the first axis through \(\arccos t_{ab}\) about the third axis, followed by a fixed half-turn about the new first axis.
* Replacing \((a,b)\) by \((a,c)\) in one of the oriented triangles turns the frame about the first axis through the signed angle with cosine \((q-tp)/\sqrt{(1-t^2)(1-p^2)}\), where \(t=t_{ab},p=t_{ac},q=t_{bc}\). The orientation gives the sign.

A path starting at \(i\) and ending at \(j\) therefore expresses \(t_{ij}\) as a matrix entry of a product of rotations. Denote the magnitudes of its variable angles by \(\phi_k\), absorbing the signs in the axes. Their gradients are \(-1/\sqrt{1-t^2}\) in the first case and
\[
 \frac1{\sqrt D}\left(\frac{p-tq}{1-t^2},\frac{t-pq}{1-p^2},-1\right)
\]
in the second. At the reference table the derivative of the matrix entry in \(\phi_k\) is \(g_k=(Z_j\times Z_i)\cdot n_k\), where \(n_k\) is the oriented axis in global coordinates. This follows by differentiating the downstream vector as \(n_k\times Z_j\).

Write \(d_{ke}\) for the central derivatives of \(\phi_k\), and \(I_{ke}\) for interval enclosures over the input box. Define \(L=\sum_{k,e}\sup|I_{ke}|w_e\), with \(w_e\) the input half-widths. Vary all angles along the straight segment between the two angle lists. The matrix product has second derivative in operator norm at most \((\sum_k|\Delta\phi_k|)^2\le L^2\), by the product rule and the unit bounds on each rotation and its first two derivatives. The mean-value estimate for each angle then gives
\[
 \left|t_{ij}-s_{ij}-\sum_e\Big(\sum_k g_k d_{ke}\Big)(t_e-s_e)\right|
 \le L^2/2+\sum_{k,e}|g_k|\sup|I_{ke}-d_{ke}|w_e .
\]
Collect coefficients **before** maximizing over a box, to retain cancellations. The other 14 spokes are read directly. The checker also compares all 70 single-input perturbations against direct triangle reconstruction. The interval argument above covers all simultaneous perturbations.

Run `python3 -B core/forces.py` and `python3 -B core/turns.py` with the earlier Worldstream Python environment and assertions enabled.
