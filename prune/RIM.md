# Products in a crossed quadrilateral

The assumptions and the twelfth-power estimate come from the [pair restrictions](../push/structure/PROOF.md). This comparison uses only the crossing, the individual product cap and the global power budget. It is independent of the labelled energy comparisons.

| Marked quadrilaterals | Any rim side | Shared rim side | Retained diagonal | Omitted diagonal |
|---|---|---|---|---|
| At least one | \(>.4649\) | | \(<.659054\) | \(<.545743\) |
| Two | \(>.4695\) | \(>.5636\) | \(<.655751\) | \(<.544190\) |

For the second row, assume two marked quadrilaterals with distinct diagonals and just one shared rim edge. This is the arrangement established by the [finite check](profile_after.py). The shared rim side is counted once in the global budget.

## Removing a rim side from the power estimate

Write \(a=.44\), \(b=.7915\), and \(w(s)=((s-a)_+/(b-a))^{12}\). We have \(\sum_{i<j} w(t_{ij})\le2.081\). Denote the two crossing diagonal products by \(u\ge v\ge a\). At their intersection, take convex combinations of the two pairs with weights \((1\pm x)/2\) and \((1\pm y)/2\) in the same unit direction. Their dot product is
\[
 H=\sqrt{(p+(1-p)x^2)(q+(1-q)y^2)},
 \qquad p=(1+u)/2,\quad q=(1+v)/2.
\]
It also equals the weighted sum of the four rim products. Choose endpoint orders so that the rim side to be tested has weight \(\alpha=(1+x)(1+y)/4\). Write \(\beta,\gamma\) for the mixed-sign weights and \(\delta\) for the remaining one.

Set \(m=(x+y)/2\), \(z=(x-y)^2/4\), \(P=.72\), \(C=.28\) and \(J=P+Cm^2\). Since \(p,q\ge P\),
\[
 H^2\ge J^2 + 2 C(P-Cm^2)z+C^2 z^2.
\]
In particular \(H\ge J\), so \(H<b\) implies \(|m|<.51\). On this interval \(C(P-Cm^2)>.22J\), which proves \(H\ge J+.22z\).

Suppose the side of weight \(\alpha\) is at most \(s\). The other three sides are contacts. Let \(V\) be the sum of their three weights \(w(t)\) in the power budget. Put
\[
 K=J+.22z-a-\alpha(s-a).
\]
By Hölder's inequality, when \(K>0\),
\[
 K^{12}\le (b-a)^{12}V
 \left(\beta^{12/11}+\gamma^{12/11}+\delta^{12/11}\right)^{11}.
\]
Concavity of the eleventh root with weights proportional to \(\beta,\gamma\) gives
\[
 \beta^{12/11}+\gamma^{12/11}
 \le ((\beta+\gamma)^{10}(\beta^2+\gamma^2))^{1/11}.
\]
The zero-weight case follows directly. With \(e=1-m^2+z\) the quantities needed for these bounds are
\[
 4\alpha=(1+m)^2-z,\quad 4\delta=(1-m)^2-z,\quad
 4(\beta+\gamma)=2e,\quad 16(\beta^2+\gamma^2)=2(e^2+4z).
\]

[The integer check](rim.py) covers the rectangle \([-.51,.51]\times[0,1]\) in \((m,z)\), starting in units of \(1/N\) with \(N=10^7\). For each box use the least \(m^2\) and the lower \(z\) to bound \(H\) below. Use the upper \(m\) and lower \(z\) for the upper bound on \(\alpha\), the lower \(m,z\) for \(\delta\), and the least \(m^2\) and maximum \(z\) for \(e\). A negative upper bound on a weight or a lower bound on \(H\) above \(b\) excludes that box. The remaining comparisons take integer ceilings of both eleventh roots after raising the scaled weights (denominator \(4N^2\)) to total degree 12. Each ceiling is checked by exact powers. A box that does not yet give the strict inequality is bisected, keeping both endpoints. All operations use Python integers.

| Assumed \(s\) | Proved \(V\) | Terminal boxes |
|---:|---:|---:|
| .4649 | \(>2.081\) | 6,508 |
| .4695 | \(>2.0235\) | 10,837 |
| .5636 | \(>1.0405\) | 3,544 |
| .7915 | \(>.0575\) | 1,307 |

The first row proves the general side bound. For two marks, omit the shared side at the other quadrilateral. Its remaining three edges consume more than .0575, leaving less than 2.0235 for the first quadrilateral. The second row then applies. If the shared side were at most .5636, both sets of three other edges would consume more than 1.0405 by the third row, also a contradiction.

## Diagonal bounds

The [earlier Hölder comparison](../push/structure/PROOF.md) proves that the four rim products consume at least \(4w(\sqrt{(1+u)(1+v)}/2)\). Include the two diagonal costs as well. The resulting lower bound
\[
 4w(\sqrt{(1+u)(1+v)}/2)+w(u)+w(v)
\]
is increasing in each coordinate for \(u,v\ge a\). For the retained cap substitute \(u\) equal to the proposed upper threshold and \(v=a\). For the omitted cap substitute both products equal to its threshold. Integer square roots round down before taking powers. Each substitution exceeds the available budget of 2.081, or 2.0235 with another mark.

## A joint restriction on two crossings

Let \(H_0=\sqrt{pq}\) for one quadrilateral. When there are two marks, both \(p,q\) lie in \([.72,.828]\) by the individual caps above. Hence
\[
 H^2-H_0^2\ge .72(.172)(x^2+y^2),\qquad
 H+H_0<2b,\qquad H-H_0>.156(m^2+z)
\]
for \(m^2+z>0\). The last assertion holds weakly when \(m=z=0\). Count just half the cost of the common side in each quadrilateral. Denote the cost of these four sides, with the half weight, by \(V_*\). Then
\[
 V_*>3.318\,w(H_0).
\]
Indeed, apply Hölder as before, now using all four sides. The coefficient sum to the eleventh power is
\[
 D_* = \left(2^{1/11}\alpha^{12/11}
     +\beta^{12/11}+\gamma^{12/11}+\delta^{12/11}\right)^{11}.
\]
Use the previously bounded mixed terms and round the eleventh root of \(2\alpha^{12}\) upward in the same units. The last call to `required` verifies on 9,606 boxes that
\[
 \left(1+\frac{.156(m^2+z)}{b-a}\right)^{12}>3.318D_*.
\]
The left side is at most \(((H-a)/(H_0-a))^{12}\), which proves the bound.

For the two values \(H_0,H_0'\), convexity now gives
\[
 2(3.318)w((H_0+H_0')/2) < 2.081.
\]
Their mean is therefore less than .759125. In at least one of the two quadrilaterals, the retained product is below .60076 and the omitted one is below .51825 simultaneously. This follows by using \(v\ge a\) and \(u\ge v\) in the formula for the smaller of the two values.

Run `python3 -B prune/rim.py` from the repository root. The [log](rim.log) records all nine comparisons.
