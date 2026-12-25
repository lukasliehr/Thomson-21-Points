# A second necessary change in the same six triangles

Let \(s_{ij}\) be products of the normalized [exchange table](../bridge/saddle.txt), and \(t_{ij}\) the actual products. In either [exterior test](SHORT.md), take the row below. The cycle starts at the outer endpoint of the distinguished spoke \(e\).

| \(e\) | Center | Cyclic order | Upper limit \(M\) | \(\rho\) |
|---|---:|---|---:|---:|
| 8–14 | 14 | 8, 18, 1, 9, 19, 20 | .629 | .075 |
| 3–12 | 12 | 3, 5, 4, 10, 7, 11 | .658 | .057 |

For \(.44\le t_e\le M\) put \(h=\rho(s_e-t_e)\). Then **at least one** of these changes is necessary.

* A different spoke \(f\) incident to the same center satisfies \(t_f>s_f+h\).
* A side \(f\) of the listed cycle satisfies \(t_f<s_f-h\).

This holds on the tighter branches too. For example, at \(t_{8,14}=.50\) another edge in those six triangles must move in the indicated direction by more than .01018. One can retain this as a single inequality on positive parts. If \(S\) consists of the five other spokes and \(R\) of the six sides, then for any positive integer \(k\)
\[
 \sum_{f\in S}(t_f-s_f)_+^k+\sum_{f\in R}(s_f-t_f)_+^k
     > \rho^k(s_e-t_e)^k.
\]
The disjunction gives a stronger test when branching.

## Proof

The [earlier oriented faces](../joint/chart.json) give six sectors at this center which sum to \(2\pi\), including after any allowed change of labels. Assume neither change occurs. Put \(t=t_e\). The radial products are bounded above by \(t\) for the first spoke and \(s_f+h\) for each other spoke. The sides have lower bounds \(s_f-h\).

For radial products in \([0,U]\), \([0,V]\) and opposite product at least \(q>0\), an upper bound on the sector is
\[
  \arccos\frac{q-xy}{\sqrt{(1-x^2)(1-y^2)}},
  \qquad x=\min(U,V/q),\quad y=\min(V,U/q).
\]
Indeed minimize the cosine on the rectangle, setting the opposite product to its lower bound. The derivative in the first variable has the sign of \(qx-y\), and similarly for the second. There is no positive interior critical point since \(q<1\). On the axes the minimum is at the origin and increasing both variables slightly decreases that value. On the other two sides the derivative tests give exactly the formula, since at most one upper bound can be inactive. The checker verifies \(1+2xyq-x^2-y^2-q^2>0\) at the minimizing pair.

Let \(B(t)\) be the sum of these six upper bounds. The derivative of each sector bound is
\[
 \frac{(y-xq)U'/(1-x^2)+(x-yq)V'/(1-y^2)-q'}
      {\sqrt{1+2xyq-x^2-y^2-q^2}} .
\]
An inactive constraint has zero numerator coefficient. Thus this same expression is valid on either side of every transition, with agreeing limits. The three slopes are \(1\) for the distinguished radial product, \(-\rho\) for the other radial products and \(+\rho\) for the opposite product.

[The checker](winding.py) proves \(B'(t)>0\) on 13 intervals in the first row and nine in the second. At the upper limit the two values of \(2\pi-B(M)\) exceed .000226 and .000585, respectively. This contradicts winding throughout each interval. The [replay](winding.log) uses only scalar Arb operations with outward enclosures. There are no additional energy comparisons.
