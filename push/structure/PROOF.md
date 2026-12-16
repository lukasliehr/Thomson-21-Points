# Pair restrictions on entire triangulation families

These bounds apply simultaneously to every triangulation \(T\) in the [completion argument](../../cover/COMPLETION.md). They use the [structural estimates](../../structure/PROOF.md) and [geometric estimates](../../geometry/PROOF.md). They do not require a fixed assignment of weak and marked links. Write \(G\) for the graph of products at least \(a=.44\), \(b=.7915\) for the product cap, \(h=.806\) and \(l=2h^2-1=.299272\). On a marked quadrilateral the larger-product diagonal stays in \(T\). Write \(H\in\{0,1\}\) for the number of pentagons.

**Theorem.** For a nonedge \(UV\) in \(T\) let \(t=U\cdot V\). Use the graph induced in \(T\) by the common neighbors of \(U,V\). Let \(c\) be its number of vertices, \(r\) its number of edges, and \(i\) its number of isolated vertices. Apply all applicable rows. For the entire family without knowing \(H\), take the weaker bound.

| Condition | \(H=0\) | \(H=1\) |
|---|---:|---:|
| \(c=0\) | \(t<.02\) | \(t<.02\) |
| \(i\ge1\), in particular \(c=1\) | \(t<.388\) | \(t<.398\) |
| \(i\ge2\) | \(t<.334\) | \(t<.351\) |
| \(i\ge3\) | \(t<.306\) | \(t<.325\) |
| \(c\ge3\) | \(t<.485\) | \(t<.460\) |
| \(c=4\) | \(t<.400\) | \(t<.380\) |
| \(r\ge1\) | \(t>-.696\) | \(t>-.707\) |
| \(2(c-1)-r\ge2\) | \(t>-.730\) | \(t>-.730\) |
| \(2(c-1)-r\ge3\) | \(t>-.454\) | \(t>-.454\) |
| \(2(c-1)-r\ge4\) | \(t>.230\) | \(t>.290\) |
| Any omitted marked diagonal | \(t<.5458\) | \(t<.5345\) |
| Retained partner of a marked diagonal | product \(<.6594\) | product \(<.6353\) |

Moreover, two common neighbors on the same closed side of the great circle through the endpoints must be adjacent. Thus \(c\le4\) and three isolated common neighbors are impossible. The three-isolate bound in the table is an independent redundant check. In particular a pair eligible for promotion has either two or three common triangulation neighbors and none of them is isolated. For a pair with no common **contact** in \(G\), the closed band \([.02,.60]\) is excluded.

Run [check.sh](check.sh) with Python 3, NumPy, python-flint and a C++20 compiler supporting signed 128-bit integers. The replay is independent of the numerical optimizer. It checks the extra inequalities here. The earlier structural and completion arguments remain inputs to the theorem.

The optional [domains.py](domains.py) applies the table using only adjacency bitsets. It returns closed bounds in millionths and permits an unknown pentagon count. For \(c>0\) it also uses Cauchy–Schwarz against the sum of the common neighbors. Their squared sum norm is at most \(c+2rb+(c(c-1)-2r)b'\), where \(b'\) bounds all triangulation nonedges. Their sum has product at least \(2cl\) with \(U+V\). An inverted interval denotes an impossible pair. The helper is independent of the proof replay.

## 1. The twelfth-power estimate

Define
\[
 w(s)=\left(\frac{(s-a)_+}{b-a}\right)^{12},
 \qquad W=\sum_{j<k}w(t_{jk}).
\]
We prove \(W\le2.081\), improved to \(W\le1.696\) in the presence of a pentagon. The two [rational checks](powercheck.py) use the one-class calculation of [the first structural reduction](../../structure/PROOF.md). Denote its graph quantities by \(m,T_3\) for contacts and triangles, so \(H=T_3-2m+76\).

On a triple with \(j\) contacts subtract
\[
 \frac{\rho}{19}\sum_{e\text{ in triple}} w(t_e)
 +\mu\left(\mathbf1_{j=3}-\frac{2j}{19}+\frac{76-H_0}{1330}\right).
\]
Here \(\rho>0\) and \(\mu\ge0\) are dyadic, and \(H_0=0\) or 1. The modified residuals are polynomials in the same interval coordinates as before. Summing subtracts \(\rho W+\mu(H-H_0)\). When \(H\ge H_0\) the second term is nonnegative. Substitution of the energy ceiling 167.64162241 and the charged Bernstein losses gives the displayed upper bounds. The two rational upper endpoints are checked before any rounding for display.

## 2. Crossing diagonals

Let two arcs of products \(u,v\) in \([a,b]\) cross. The four products between diagonal pairs are \(s_j\). Take convex combinations of the two pairs in the common direction with weights \((1\pm A)/2,(1\pm B)/2\). Write \(X=A^2,Y=B^2\), \(p=(1+u)/2,q=(1+v)/2\), and let \(\alpha_j\) be the four products of the weights. Then
\[
 P=\sqrt{(p+(1-p)X)(q+(1-q)Y)}
   =\sum_j\alpha_j s_j ,
 \qquad \sum_j\alpha_j^2=(1+X)(1+Y)/4 .
\]
By Hölder and concavity of the eleventh root with weights \(\alpha_j\),
\[
 (P-a)^{12}\le
 \left(\sum_j\alpha_j^{12/11}\right)^{11}
 \sum_j(s_j-a)_+^{12}
 \le \left(\sum_j\alpha_j^2\right)\sum_j(s_j-a)_+^{12}.
\]
The ratio \((P-a)^{12}/((1+X)(1+Y))\) increases in each variable. For example its logarithmic derivative in \(X\) is
\[
 \frac{6(1-p)P}{(p+(1-p)X)(P-a)}-\frac1{1+X}>0,
\]
since \(P/(P-a)\ge1/(1-a)\) and \(3(1-b)>1-a\). Consequently
\[
 W\ge 4 w\left(\sqrt{(1+u)(1+v)}/2\right).
\]
[marks.py](marks.py) gives \(\sqrt{(1+u)(1+v)}/2<.7729\) or \(<.76725\) when \(H=1\). Use the smaller of the two diagonals for the omitted pair and \(\min(u,v)\ge a\) for the bound on the larger one.

## 3. Extending the zero-contact gap

We use the marked-pair method of [the 18-point proof, §§3–5](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md). Here the parameters are \(N=21,M=19,C=1330,K=14\), with 16 Legendre orders. No odd normal term is required. The five endpoints are \(.02,.035,.05,.08,.11\). The [replay](anchor/replay.py) checks matching parameters and exact positive definiteness, covers the unmarked triangles of each witness and checks the four interpolated bands on all marked triangles with at least one of the two other products \(\le.44\).

For clarity, let \(B_k(u)\) contain \(T_0,\ldots,T_{14-k}\) at \((2u+1-b)/(1+b)\). At a root \(i\), let \(z_j\) be the complex tangent projection of \(x_j\), and let \(S_{ik}=\sum_{j\ne i}z_j^k B_k(t_{ij})\). The leading block \(F_k\) gives \(S_{ik}^*F_k S_{ik}\ge0\). Subtract these nonnegative terms and Legendre squares from the energy, together with scalar products of the force equations with radial-weighted sums of tangent vectors. Distribute diagonal pair terms equally over 19 triples. For \((u,v,t)\) in cyclic order the resulting unmarked residual subtracts the constant \(B_0^*+\tau\), where \(B_0^*\) is the witness field `bound` and \(1330 B_0^*>167.64162241\). The computation is explicit in [polynomial.py](anchor/polynomial.py). The angular recurrence is
\[
 Q_0=1,\quad Q_1=t-uv,\quad
 Q_{k+1}=2Q_1Q_k-(1-u^2)(1-v^2)Q_{k-1}.
\]

At each endpoint of the marked pair take the first tangent coordinate toward the other endpoint. The extra columns of every positive block let us replace the corresponding leading square by its linear lower estimate in \(\operatorname{Re} S,\operatorname{Im} S\). Indeed for an extra column \(c\) with bottom coefficient \(d\), positivity gives \(s^TFs\ge2c^Ts-d\). For a witness centered at \(t_0\), multiply the extra coordinates by \((D\sqrt{1-t^2})^k\) by congruence, with \(D\) a rational approximation to \((1-t_0^2)^{-1/2}\). This makes the replacements polynomial after clearing denominators. Distribute the constants and contributions of the mutual pair over the 19 marked triples. Add the opening-force identity for the pair and \(1330\tau/19\) per marked triple. Thus the sum of residuals is at most \(E-1330 B_0^*\). Linear interpolation uses the same nonnegative weights in \(t\) for every triangle. Nonnegative residuals on the entire band contradict the energy ceiling.

The integer checker for ordinary triples uses chords \((529+271x)/400\), \(x\in[-1,1]\), covering \([\sqrt{.417},2]\). After multiplication by \(2^{52}\) times the cubed product of the chords the degree in any one coordinate is at most 59. Each coefficient is floored, with the term count deducted from the constant. Midpoint shifts use downward integer division, charging one unit per summand and the absolute value of all dropped terms. The initial coefficient norm is below \(2^{100}\). Exact binomial subdivision is nonexpanding in coefficient 1-norm, and fewer than \(60^4\) summands per child are rounded. The norm remains below \(2^{101}\) through depth 71. For a large coefficient \(c\), write \(c=2^i q+r\) with \(0\le r<2^i\) before multiplying by \(\binom ij\) and dividing by \(2^i\). This computes the exact floor with products fitting signed 128-bit integers. The direct multiplication path uses \(|c|<2^{65}\). The angular determinant and ordering tests use outward bounds. Symmetry permits testing only ordered chords. In the marked checker the last coordinate uses degree-four Bernstein layers and an absolute power-series tail. The data are checked on both signs of the normal, even though its coefficient here vanishes. The endpoint and sign tests include all boundaries.

Together with the established \([.11,.60]\) exclusion this proves the extended gap for \(G\).

## 4. Transferring the gap to all triangulations

Suppose \(UV\) is a nonedge of \(T\) with no common triangulation neighbor and \(t\ge.02\). It cannot be the omitted diagonal of a marked face, since its two other corners would be common neighbors. Thus \(t<a\), and §3 gives a common contact \(X\). Assume \(UX\) is omitted in \(T\). The other corners of the marked quadrilateral, \(Y,Z\), lie on opposite sides of the plane of \(U,X\). Choose \(Y\) on the same closed side as \(V\).

Here is the calculation used in [common.py](common.py) and [geom_power.py](geom_power.py). Relative to anchors of product \(s\), points having products \((p,q),(r,k)\) with the anchors have mutual product
\[
 R_\pm=\frac{pr+qk-s(pk+qr)\pm\sqrt{D(s,p,q)D(s,r,k)}}{1-s^2},
 \quad D(s,p,q)=1+2spq-s^2-p^2-q^2 .
\]
The plus sign is for the same side. For fixed \(s\) the plus expression is separately concave in the two pairs and the minus expression separately convex. The radical in one pair is a scaled upper hemisphere function in linear coordinates. It suffices to bound the minimum of the former or maximum of the latter at corners of both pairs. Feasibility at all corners throughout a closed interval for \(s\) is checked by separate concavity of \(D\). The tests bound the projection numerator and the two determinants by integer endpoints before squaring with the required sign. Subdivision covers both closed children.

* In the first test use anchors \(U,X\). Require \(Y\cdot Z\ge U\cdot X\) and that all four sides are contacts. Impose \(U\cdot V\in[.02,.44]\), \(X\cdot V\in[.44,b]\). On every box the minus-root requirement fails, the plus root \(Y\cdot V\) exceeds \(.44\), or the power sum on these seven distinct pairs alone exceeds 2.081. The seven pairs are the six in the quadrilateral and \(XV\). The two diagonals are both charged at the lower endpoint for \(UX\). Hence \(YV\) is a contact.
* Now \(UY\) is an edge of \(T\). Thus \(YV\) must also be an omitted diagonal. Its two common contacts are exactly the other corners of its marked quadrilateral. One is \(X\), since \(XY,XV\) are contacts. These distinct quadrilaterals share the side \(XY\), and \(U,V\) lie on opposite sides. Use anchors \(X,Y\) and the minus root for \(U\cdot V\). Each quadrilateral still requires its retained diagonal to have product at least the omitted one. The function `crosscost` supplies lower bounds on the sum of the two unseen side weights by partitioning their possible products and discarding boxes where this diagonal order fails. The quadrilaterals cannot share a third vertex. Thus all the charged sides and diagonals are distinct pairs. Every box fails a diagonal-order condition, has \(U\cdot V<.02\), or exceeds the global power budget.

This proves \(t<.02\) without any exceptions for promotions. An independent, shorter check in `common.py` proves the transfer at .11 without using any tail estimate.

## 5. Angular bounds along a vertex link

Suppose a sector of the link of a triangulation vertex has radial products \(p,q\) and opposite product \(s\). The sector angle lies in \((0,\pi)\) and has cosine
\[
 (s-pq)/\sqrt{(1-p^2)(1-q^2)}.
\]
The angles around the vertex sum to \(2\pi\). By construction all these products are in \([l,b]\). If either radial product is weak, meaning less than \(a\), then the face is in a hole. From the support construction its Gram matrix minus \(h^2\mathbf1\mathbf1^T\) is positive semidefinite. Hence for \(d=1-h^2\),
\[
 s\le h^2+d\cos\left(\arccos((p-h^2)/d)-\arccos((q-h^2)/d)\right).
\]
The maximum over disjoint bins is attained at their adjacent ends. In a common bin use \(s\le b\). When \(H=0\), two radial edges of the same sector cannot both be weak, because the weak dual links are disjoint.

[angle_bound.py](angle_bound.py) uses a matrix of lower bounds, with the rows and columns indexed by bins of the radial product. A step from \(p\) to \(q\) costs at least its matrix entry for the expression
\[
 \alpha(p,q,s)+\lambda w(s)+\lambda w(p)
\]
with \(\alpha\) the sector angle and \(\lambda>0\). In each bin of \(s\), use the lower endpoint in the penalty and its upper bound in the cosine. For fixed \(q,s\), the derivative of the cosine with respect to \(p\) has the sign of \(sp-q\). Hence the maximum is at a corner, also taking the second radial coordinate into account. A min-plus product of \(k\) copies of the matrix uses all possible paths of \(k\) sectors. Add the final radial penalty to include both endpoints exactly once.

At an isolated common neighbor \(X\), both paths between \(U,V\) in the link of \(X\) have at least three sectors. A one-sector path would give an edge, and the intermediate vertex of a two-sector path would be another common neighbor adjacent to \(X\). Choose the path of smaller angular length. It has at most five sectors since every degree is at most eight. If its endpoint products are \(p,q\) and its total angle is \(A\le\pi\), then
\[
 t=pq+\sqrt{(1-p^2)(1-q^2)}\cos A .
\]

For \(j\le i\) chosen isolated common neighbors, one of these paths has cost in weights at most the global budget \(C_H\), even **counting its two endpoint weights \(j\) times**. In fact no chosen path contains the endpoint edges of any of the other chosen paths, by isolation. The other weights occur at most \(j\) times in total. The average with the stated endpoint multiplicities is thus at most \(W\le C_H\). Subtract \(\lambda C_H\) from the min-plus lower bound incorporating those multiplicities. This gives a lower bound for \(A\) for at least one path. Since cosine is decreasing, maximizing the resulting upper bounds over the bins and lengths proves the three isolated-neighbor rows.

There is a further restriction for a known rotation system. If \(U,V\) occupy opposite places in the eight-vertex link of a common neighbor, both paths have four sectors. Taking \(j=1\) and only the four-sector row gives \(t<.266\) when \(H=0\) and \(t<.260\) when \(H=1\).

## 6. Spans of common neighbors

All remaining arguments concern \(c\ge2\). Since \(t\ge2l^2-1>-.821\) and \(t<.546\), the central projection centered at \(U+V\) maps both anchors and all common neighbors to finite points. The two-edge paths between the anchors are noncrossing and project to line segments. Paths on one side of the base are nested, so their order at the two anchors agrees when measured away from the base. A collinear common neighbor must lie on the base, since an extension beyond an endpoint would have length at least \(\arccos(.546)+\arccos(b)>\pi/2\) from the other endpoint. At most one common neighbor lies on the base.

For a common neighbor of products \(p,q\) denote by \(F_t(p,q)\) the sum of the unsigned angles at the two anchors in that triangle. It equals
\[
 \arccos\frac{q-tp}{\sqrt{(1-p^2)(1-t^2)}}
 +\arccos\frac{p-tq}{\sqrt{(1-q^2)(1-t^2)}}.
\]
Inside the feasible set its derivatives in \(p,t\) are respectively
\[
 \frac{t-pq-1+p^2}{(1-p^2)\sqrt{D(t,p,q)}}<0,
 \qquad \frac{p+q}{(1+t)\sqrt{D(t,p,q)}}>0.
\]
The first sign follows from \(.546+b(b-l)<1\). The same decreasing property holds in \(q\). Clamping the two cosines to \([-1,1]\) extends these monotonicities throughout the box. Indeed the upper feasibility root \(pq+\sqrt{(1-p^2)(1-q^2)}\) is everywhere above .546 by minimizing at opposite corners. Below the lower root both clamped angles are zero.

[span.py](span.py) repeats the matrix construction, charging only half the weight for the side opposite the root of each sector. At each anchor choose a chain of sectors between common neighbors. No endpoint or intermediate radial edge of either chain can be an opposite edge in the other, since \(UV\) is a nonedge. Their radial edges are distinct, and each opposite edge occurs at most twice. The sum of both penalties is therefore at most \(\lambda C_H\). Let \(D_n(p,r)\) denote the minimum computed penalty-plus-angle cost over chains from the bin of \(p\) to that of \(r\) with \(n\) through seven sectors, including both endpoint penalties. These are lower bounds on costs.

Suppose two common neighbors are on the same closed side but not adjacent in \(T\). Give their products at the anchors the names \((p,q)\) for the inner path and \((r,s)\) for the outer path. The intervening chains have at least two sectors and at most seven. Their combined angular length is precisely \(F_t(r,s)-F_t(p,q)\). On an interval of \(t\), let \(F^-\) use the lower endpoint of \(t\) and the upper radial bin ends. Let \(F^+\) use the opposite ends. The checker verifies
\[
 D_2(p,r)+F^-(p,q)+D_2(q,s)-F^+(r,s)>\lambda C_0
\]
for every bin quadruple by min-plus products. It allows consecutive weak edges and uses the larger budget \(C_0\) for both cases. This contradicts the preceding cost upper bound. Three common neighbors on one closed side are therefore impossible. Otherwise the first and third would be adjacent, leaving no room in the two facial triangles on their edge for the intervening path. More explicitly, they must be consecutive at each anchor since every 3-cycle in \(T\) bounds its short face, and the angles on a single side lie in an interval of length less than \(\pi\). Hence \(c\le4\).

For \(c\ge3\) choose a pair on a common closed side. The same test with one sector permitted, using \(D_1\), excludes the upper intervals in the table. For \(c=4\) there are two pairs, one on each side and none on the base. Both pairs are adjacent by the previous paragraph. Thus the relevant chains are single facial sectors at each anchor. The eight radial edges for the two pairs are distinct, and the two opposite edges are also distinct. Each opposite edge is counted twice at half weight. One of the pairs must therefore use at most half the global budget. Using \(D_1\) again, with 1.041 or .848 as an upper bound on this half, proves the sharper row for \(c=4\).

If there are common neighbors on both sides, choose the two outermost, with products \((p,q),(r,s)\). The angular spans through the base directions, containing all the common neighbors, sum to \(F_t(p,q)+F_t(r,s)\). Their number of sectors at **each** anchor is at least \(n=2(c-1)-r_{\rm graph}\), where \(r_{\rm graph}\) is the edge count in the common-neighbor graph. Each consecutive gap takes at least two sectors unless the two neighbors are adjacent. For each tested \(n_0=2,3,4\) and lower-threshold claim \(t>t_0\), the checker proves
\[
 D_{n_0}(p,r)-F^+_{t_0}(p,q)+D_{n_0}(q,s)-F^+_{t_0}(r,s)>\lambda C_H .
\]
This rules out \(n\ge n_0\) and \(t\le t_0\). When all neighbors are on one closed side the previous argument gives \(c\le2\) and adjacency, hence \(n\le1\). The span bounds are thus unconditional.

Finally, an adjacent common pair \(X,Y\) gives two incident triangles \(UXY,VXY\). When either face has at most one weak radial edge from its anchor, the two radial products sum to at least \(l+a\). Only one face can have two weak edges, and this requires \(H=1\). Its supporting normal gives a lower bound on the radial sum of
\[
 2h^2-\sqrt{2(1-h^2)(1+b-2h^2)}>.710
\]
by using the same Gram subtraction as in §5 and Cauchy–Schwarz. Now apply \((U+V)\cdot(X+Y)\le2\sqrt{(1+t)(1+b)}\).

### Rounding in the angular checks

Products are measured in millionths and angles in units of \(1/20000\) radian. The alternating cosine expansion through degree 30 gives lower bounds on \([0,\pi]\), with omitted term below \(10^{-6}\). The last tabulated angle is 3.1415. After flooring, adding two millionths gives upper bounds. The table is checked to be nonincreasing. Bins of the opposite edge include both endpoints. All square-root and ratio bounds use integer arithmetic, with the denominator rounded according to the sign of the numerator. The high-precision integer square roots and Taylor coefficients use Python integers. In signed 64-bit arrays the largest scaled trigonometric numerators are below \(2\cdot10^{18}\), the penalty products below \(7\cdot10^{12}\), and every min-plus path sum below \(10^8\). No inverse trigonometric floating-point function enters the bounds.

## Scope

These tests give necessary conditions for all low-energy stationary configurations in the completion argument. They establish no equality case. The `threepoint` and `power` proposal sources are numerical. Only the rounded witnesses and the programs invoked by `check.sh` enter the verification.

[explore.sh](explore.sh) shows how to propose new twelfth-power and marked-pair witnesses in a scratch copy with SciPy and the original data directory available. Solver behavior and the chosen iteration can affect the rounded proposal. Any new proposal must pass the independent checks before it is used. See [the replay log](logs/replay.log) for the supplied data.
