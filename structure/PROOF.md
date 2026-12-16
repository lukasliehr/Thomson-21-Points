# A contact-map reduction for 21 charges

Write \(t_{ij}=x_i\cdot x_j\), \(f(t)=(2-2t)^{-1/2}\), and \(E=\sum_{i<j}f(t_{ij})\). This argument applies to every stationary configuration of 21 distinct unit vectors in three dimensions with

\[
E\le U=167.64162241.
\]

In particular it applies to any global minimum. Compactness and blow-up at collisions give existence. The normalized integer rows of [p21.json](separation/p21.json) have energy below \(167.6416223992704521\) by integer square roots. The gradient condition at a minimum is
\[
\sum_{j\ne i} f(t_{ij})^3(x_j-t_{ij}x_i)=0 .
\]

Draw the graph \(G\) by shorter great-circle arcs, with an edge precisely for \(t_{ij}\ge a=0.44\). Let \(m,T,q\) count its edges, triangles and 4-cliques, and let

\[
H=T-2m+76,\qquad V=\sum_i\binom{d_i}{2}-10m+315.
\]

The checks below and the geometric argument prove the following.

* Every distinct product is below \(b=0.7915\). If a pair has no common neighbor, its product is below \(0.11\) or above \(0.60\).
* All degrees lie between four and seven. We have \(m\ge50\), \(V=n_4+n_7\le8\), and \(H\in\{0,1\}\).
* Each crossing completes a 4-clique. Every 4-clique is a convex empty quadrilateral with both diagonals. Two such cliques cannot share a triangle. No other edge crosses their sides or diagonals.
* Erase both diagonals in each such quadrilateral and mark that face. The result \(R\) is a simple 3-connected sphere map with degrees from three to seven. All its triangles are facial. It has at least 50 edges and at most five marked faces, or at most four marked faces in the presence of a pentagon. Its faces of size at least four consist of \(57-m+2q-2H\) quadrilaterals, including the \(q\) marked ones, and \(H\) pentagons.

These are global necessary conditions. They do not establish global optimality of the trial configuration.

## Replay

Run `./check.sh` from this folder with Python 3, python-flint and a C++20 compiler supporting signed 128-bit integers. The optional argument `--aux` also verifies the bounds at 0.43 and 0.455 and the additional marked-triangle bound at 0.44. Python assertions must be enabled. Only the integer Bernstein subdivision kernel is compiled. All input decimal bounds denote exact rationals. The logged decimal displays are descriptive. All acceptance tests use rational comparisons.

The [main replay log](log/main.log) used GCC 15.3, Python 3.12.16 and python-flint 0.8.0. In the triple tests the determinant \(D=1+2uvw-u^2-v^2-w^2\) must be nonnegative. The [Bernstein kernel](counts/ref/bern.cpp) receives the residual's coefficients rounded down and the determinant's rounded up. It accepts a box if their difference, after multiplying the determinant by some nonnegative rational and adding the charged loss to the residual, has nonnegative coefficients. This suffices on \(D\ge0\). Subdivision uses directed midpoint rounding. At the depth limit the loss is increased until this test succeeds, with the negative minimum coefficient always a sufficient fallback. Earlier boxes remain valid at the larger loss. The magnitude limit \(2^{61}\) on input integers persists under midpoint averaging. Sums therefore fit signed 64-bit integers and the cross-products fit signed 128-bit integers.

The proof uses the polynomial identities in §§1–3 and §§6–8 of the [18-point proof](https://github.com/lukasliehr/Thomson-18-Points/blob/df53ccf91e3eb253ad31dd84a2e85274766072ff/AnalyticArguments/PROOF.md) and the ordered-anchor construction of the [15-point proof](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/angles). The finite checkers are adapted from those repositories and the 17–32 point study. The small matrix test in §3 below uses the rank-three condition directly.

## 1. Separation and a gap for zero common neighbors

[The separation replay](separation/replay.py) first checks a Legendre minorant of \(f\) with nonnegative positive-degree coefficients. It has a fixed additional positive allowance on \([0.88,1)\). The Legendre addition formula gives the initial cap 0.88. Fix two endpoints \(X,Y\) of product \(t\), put \(u=X\cdot z,v=Y\cdot z\) for a third point, and let \(M=19\). Then
\[
 (1+t)f(t)+\sum_z\{(v-tu)f'(u)+(u-tv)f'(v)\}=0
\]
by the two opening force equations. Complete harmonic squares on the remaining \(M\) points as in §2 of the 18-point proof, using \(\binom M2=171\) and \(M/2=19/2\). The resulting per-point lower bounds, cleared by cubed chord lengths, exclude the bands down to the successive ceilings
\[
0.84,0.82,0.81,0.805,0.8,0.795,0.792,0.7915 .
\]
For a pair with no common contact use symmetry to take \(u\le0.44\) for each third point. The same test on the successive subintervals of [gap21_440.json](separation/gap21_440.json) excludes the whole closed band \([0.11,0.60]\). The endpoint witnesses are combined with linear weights in \(t\). These weights are common to all terms for the marked pair.

## 2. A forbidden triple

The [ordered-anchor check](angles/check.py) excludes a triple satisfying
\[
t=X\cdot Y\ge0.786,\quad u=X\cdot z\ge0.779,\quad v=Y\cdot z\ge0.44.
\]
Here the two opening forces have separate coefficients \(c,e\) and the harmonic completion includes odd orders. As in the 15-point ordered-anchor argument, put \(p=(1+t)/2,q'=(1-t)/2\). In the orthonormal frame along \(X+Y,X-Y\) and the normal, let \(\alpha,\beta,\gamma\) be the coordinates of \(z\). The real modes are \(P_\ell^{(j)}(\alpha)\operatorname{Re}(\beta+i\gamma)^j\). A stored weight \(w_{\ell j}\) multiplies the mode by \(p^{(\ell-(j\bmod 2))/2}(q')^{j/2}\). Its completion cost is

\[
\frac{w_{\ell j}^2(\ell+j)!\,p^{\ell-(j\bmod 2)}(q')^j}
{2h_\ell(1+\mathbf{1}_{j>0})(\ell-j)!}.
\]

Denote the sum of weighted modes by \(L(z)\) and total cost by \(C\). Then \(E-U\ge A(t)+\sum_z F_t(z)\), where
\[
\begin{aligned}
A(t)&=(1+(c+e)(1+t)/2)f(t)+171h_0-\tfrac{19}2\sum_{\ell>0}h_\ell-U-C,\\
F_t(z)&=f(u)+f(v)+L(z)+c(v-tu)f'(u)+e(u-tv)f'(v).
\end{aligned}
\]
For a free point check \(A+\eta+18 F_t>0\). For the specified point check \(F_t-\eta>0\) on its smaller rectangle. Average the former over the 18 free points and add the latter to get the contradiction. The two endpoint witnesses use their own \(\eta\), and the checker interpolates the **whole inequalities** on \([0.786,0.7915]\). The cubic Taylor lower bound on \(f(t)\) is taken at the common left endpoint. This is valid because the multiplying factor is nonnegative. Bernstein subdivisions in the two chords test every Bernstein layer in \(t\).

## 3. Crossing completion and exclusion of five-cliques

Any point on a short contact arc or inside a closed short contact triangle would be the normalization of a convex combination \(y\) of its vertices. Its scalar product with \(y\) would be \(\|y\|\), at most \(b\) for an extra label. But \(\|y\|^2\ge(1+2a)/3>b^2\). This also excludes overlapping edges.

If arcs 02 and 13 cross and side 01 is missing, put \(u=t_{03},v=t_{12},w=t_{23}\). The signed Gram matrix of \((x_0,-x_1,x_2,-x_3)\) kills a nonzero nonnegative vector, since the two positive spans meet. Entrywise it dominates
\[
A(u,v,w)=\begin{pmatrix}
1&-a&a&-u\\-a&1&-v&a\\a&-v&1&-w\\-u&a&-w&1
\end{pmatrix}.
\]
Set \(t_0=0.786,s_0=0.779\). [geometry.py](geometry.py) proves positive definiteness at \((t_0,t_0,t_0),(b,b,s_0),(s_0,s_0,b)\) by integer elimination. Thus the largest side exceeds \(t_0\), and \(w\) and one of \(u,v\) exceed \(s_0\). In all cases the largest side is incident to another above \(s_0\). Their third product is a contact diagonal, contradicting §2.

Suppose a 5-clique exists. The pairs above \(t_0\) form a matching by §2. An edge adjacent to one of them has product below \(s_0\). Up to relabeling there are three choices for the matching size. Each fixes an interval for each of the ten distinct products. For the corresponding Gram matrix \(B\), consider on the exterior square of \(\mathbb R^5\) the symmetric linear operator
\[
L_B(u\wedge v)=Bu\wedge v+u\wedge Bv.
\]
The checker proves positive definiteness at the \(3\cdot 2^{10}\) interval corners. By affinity and convexity this holds on every complete box. But rank at most three would give two independent kernel vectors whose wedge lies in the kernel of \(L_B\), a contradiction.

## 4. Deleting crossing diagonals

A contact edge's common neighbors on the same side are adjacent. In the central projection centered at an endpoint, two triangles on that base either contain the other's extra vertex or their sides cross. All four vertices are in the open hemisphere of the center. Emptiness rules out containment and crossing completion gives the adjacency.

A 4-clique in this projection is a convex quadrilateral by triangle emptiness. If two 4-cliques share a triangle, each extra point is beyond exactly one of its sides. On a side chosen by neither, the two extra points are on the same side and therefore adjacent, giving a forbidden 5-clique. A crossing diagonal has exactly its two other corners as common neighbors. A third would be adjacent to one of them and give two 4-cliques sharing a triangle. Consequently a diagonal crosses just the opposite diagonal, and no side can itself cross. The quadrilateral is empty by splitting into triangles.

The resulting map \(R\) has one marked face per crossing. The erased incidences occupy distinct sectors between remaining edges. Thus \(d_R\ge d_G/2\). Equality at \(d_R=2,d_G=4\) would require two marked quadrilaterals sharing the same triangle on the root and its two neighbors. Hence \(d_R\ge3\). Every surviving triangle is facial on its empty short side. Exactly four triangles and two edges disappear per 4-clique, so \(H\) is unchanged.

## 5. Degree and count inequalities

At root \(i\), represent the tangent projection of \(x_j\) by a complex coordinate \(\zeta_i(j)\). The square of a weighted sum of \(\zeta_i(j)^k\) times radial features is nonnegative. The real cross-term kernel has \(Q_0=1,Q_1=w-uv\) and
\[
 Q_{k+1}=2Q_1Q_k-(1-u^2)(1-v^2)Q_{k-1},
\]
where \(u,v\) are the products at the root and \(w\) the opposite product. The diagonal is \((1-u^2)^k\). We also use the Legendre addition formula on class matrices and force identities obtained by dotting the tangent gradient at the root with a weighted sum of its neighbors. The dyadic factors, incidence shares and radial error tests implement §§7–8 of the 18-point proof with 21 vertices. Every pair belongs to 19 unordered triples.

To exclude degree at most three at 0.44, pad those neighbors to three labels. All 17 remaining products with the pole are at most 0.44. For degree at least eight at 0.43 choose eight neighbors. This also excludes degree eight or larger at 0.44. For \(d=3,8\) the triple multiplicities in [the checker](valence/check_degree.py) are \(\binom d2,d(20-d),\binom{20-d}{2},1140\). Ordinary pair shares use 18 ordinary triples. The verified lower bounds are above 167.64240398 and 167.65704428, respectively.

For the one-class check use separate radial features on the two product intervals. With \(W=\sum_i\binom{d_i}2\), the numbers of triples with zero, one, two or three edges are
\[
(1330-19m+W-T,\ 19m-2W+3T,\ W-3T,\ T).
\]
Thus charging the exact per-class losses retains an affine inequality in \(m,H,V\). [replay.py](counts/replay.py) tests the contradictory integer ranges at their corners with rational comparisons. No planarity hypothesis enters these witnesses.

## 6. Connectivity and the remaining faces

Apply Euler separately to each component, using minimum degree three, which excludes short boundary walks and triangles facial on both sides. For \(c\) components,
\[
 H=8(c-1)+\sum_{|F|\ge4}(|F|-4).
\]
Thus \(H\le1\) forces connectivity, at most one pentagon, and no larger face. Counting edge incidences now gives the claimed face counts. A repeated vertex on a face walk would yield two subwalks each of length at least three, impossible. In particular there is no cut vertex.

Here is the angular argument needed for 3-connectivity. Write \(\beta=\arccos(a/(1+a))\). In a link, every angle between incident edges exceeds \(\beta/2\). Indeed its cosine is at most \((b-uv)/\sqrt{(1-u^2)(1-v^2)}\) with \(u,v\in[a,b]\). For either variable the maximum is at an endpoint by the derivative sign, and the four corner squares are below \((1+2a)/(2+2a)\). For a nonedge of \(G\) between the neighbors, replace \(b\) by \(a\) in the numerator to get an angle strictly above \(\beta\).

For a nonedge \(UV\) of \(G\) with product \(s<a\), a common neighbor \(x\) has products \(u,v\ge a\). Let \(A_x,B_x\) be the angles at \(U,V\) in that triangle. Both are acute or zero. Their sum is at most \(2\beta\), since its derivative in \(u\) has numerator \(s-uv-1+u^2\le -(1-u)(1+u-a)<0\) and denominator \((1-u^2)\sqrt{1+2suv-s^2-u^2-v^2}\). The same holds for \(v\). The feasible ellipse contains \((a,a)\) because \(2a\le\|U+V\|\), and there both cosines are at least \(a/(1+a)\). Continuity covers degeneracies.

Take the common neighbors of \(U,V\) in \(R\). In the central projection about \(U+V\), the two-edge paths on the same side of the base are nested by noncrossing. Hence the same outermost vertex attains the largest angles on that side at both anchors. The angular spans of these common neighbors at the anchors sum to at most \(4\beta\). A point on the base adds no angle. Among these neighbors an erased edge of \(G\) is impossible, since its two common vertices would be \(U,V\), forcing \(UV\) to be the other diagonal. Thus three such neighbors cannot be independent in \(R\), for each anchor would see two gaps exceeding \(\beta\). Four of them cannot induce a disconnected graph, since at each anchor one gap would exceed \(\beta\) and two others exceed \(\beta/2\).

Suppose deleting \(U,V\) disconnects \(R\). Each component touches both anchors. Its edges at each anchor are consecutive in cyclic order. Indeed two edges and a path in that component make a Jordan curve, and all other components must attach on the side containing the other anchor. Treat a direct edge as its own block. Each transition face between two component blocks consists of two paths between the anchors, of length at least two. Every such path has length two except possibly one of length three. If \(UV\) is an edge of \(R\), at a transition away from that edge a two-edge path would form a facial triangle with it. The triangle and transition face use both sectors at the middle vertex, contradicting minimum degree three.

Otherwise there are at least three distinct common neighbors in \(R\). In fact each component with two boundary paths of length two has distinct middle vertices, since a repeated one would be a cut vertex or have degree two. Thus \(UV\) cannot be an erased diagonal, which has only two common neighbors in \(G\). The angular argument excludes four common neighbors across different component blocks. In the remaining case two vertices \(y,z\) bound one component and a single common neighbor bounds the other. The angular argument forces \(yz\) to be an edge. Then \(Uyz,Vyz\) are facial triangles and together with the transition face at \(y\) use every sector there. The transition face cannot be marked, since its opposite vertices \(U,V\) would then be adjacent in \(G\). Thus \(y\) has degree three even in \(G\), a contradiction.

## 7. Charging crossing quadrilaterals to triples

A stronger bound uses the four triangles in each crossing quadrilateral as a separate triple class. No triangle belongs to two quadrilaterals. The following two additional checks give
\[
\boxed{m-2q\ge 50,\qquad H+q\le5.}
\]
In particular \(R\) has 50 to 57 edges. It has at most seven quadrilaterals when \(H=0\), and at most five quadrilaterals together with the pentagon when \(H=1\).

Here is the geometry for a single crossing. Use \(p=(1+a)/2=0.72\), \(c=0.1336\), \(t=0.307\), \(h=t^2\), \(\lambda=0.823\), and put
\[
g(s)=s-p+(s-p)^2/(4c).
\]
For diagonal products \(u,v\) and the four side products \(s_i\), the crossing inequality from §6 of the 18-point proof gives
\[
G=\sum_{i=1}^4g(s_i)-\lambda(u+v-2a)\ge0 .
\]
For completeness, write \(y,z\) for convex combinations on the two diagonals with common direction and weights \((1\pm A)/2,(1\pm B)/2\). Their lengths are at least \(\sqrt p\) and at most \(b/\sqrt p\) since \(y\cdot z=\|y\|\|z\|\le b\). For \(r=(1+u)/2\), the heavier endpoint has projection \((r+(1-r)|A|)/\sqrt{r+(1-r)A^2}\) on their common direction. This is increasing in \(r,|A|\) and at most \(b/\sqrt p\). The exact inequality \(p(p+(1-p)t)^2>b^2(p+(1-p)h)\) therefore gives \(|A|,|B|<t\).

Put \(X=A^2,Y=B^2,L=X+Y+XY\). At \(u=v=a\), the product of the lengths is at least \(p+cL\) by squaring, using \(XY\le h(X+Y)/2\) and \(L^2\le 2h(1+h/2)^2(X+Y)\). The coefficient signs are checked in [crossed.py](counts/crossed.py). As the diagonals increase, each partial derivative of four times the length product is at least \((1-h)p/b\ge\lambda\). Thus \(4y\cdot z\ge 4p+4cL+\lambda(u+v-2a)\). On the other hand the four coefficients of the \(s_i\) in \(4y\cdot z\) differ from one by quantities with sum zero and squared sum \(4L\). Cauchy–Schwarz and completion of the square give
\[
4y\cdot z\le\sum_i s_i+4cL+\sum_i(s_i-p)^2/(4c).
\]
Combining proves the claim.

On a marked triangle with diagonal product \(x\) and side products \(y,z\), the additional term in the tested residual is
\[
-D-\mu\{g(y)+g(z)-\lambda(x-a)\}.
\]
Each side and each diagonal occurs in exactly two of the four marked triangles. Thus the bracketed terms sum to \(2G\) on one quadrilateral. The coefficient \(\mu\) is nonnegative. Every triangle product triple is checked on the full product box intersected with the Gram determinant constraint. In particular there is no assumption about which product is smallest.

If the five losses are \(L_0,L_1,L_2,L_3,L_4\), replace the earlier triangle loss \(T L_3\) by \((T-4q)L_3+4q L_4\). The resulting affine bound has the extra coefficient \(4(L_4-L_3-D)\) multiplying \(q\) on its left. The two witnesses [m2q](counts/m2q.json) and [Hq](counts/Hq.json) prove, respectively,
\[
 0.5m-q>24.5742,\qquad
 0.000781m-H+0.000196V-0.999414q\ge -5.54824,
\]
where the displayed decimals are weakened outwards. The exact coefficients are used in replay. In the range \(50\le m\le73,\ 0\le V\le8,\ H\in\{0,1\}\), these yield the two boxed integer bounds.

### Additional limits

The optional [third marked witness](counts/m3q.json) gives
\[
0.333751m-0.000312H+0.000105V-q\ge15.38430
\]
after outward weakening. If \(m-3q\le46\), substitution of \(m\le46+3q\), \(q\le5\), \(V\le8\), and \(H\ge0\) contradicts this inequality. Thus the remainder has at least \(\max(50,47+q)\) edges. At \(q=5\), we must have \(H=0\), and the five marked quadrilaterals are the only faces other than triangles.

Each degree-three vertex of \(R\) must lie on a marked quadrilateral, since its degree in \(G\) is at least four. It also lies on an unmarked face with at least four sides. Otherwise each consecutive pair of its three neighbors would be adjacent in \(G\), either by a facial triangle or by the deleted diagonal of a marked face. This would produce a 4-clique sharing a triangle with the marked 4-clique. The cliques are distinct because the marked face's opposite vertex is not a neighbor of the root in \(R\). In particular \(q=5\) implies that every degree in \(R\) is at least four.

The optional one-class checks at threshold 0.43 give \(H\le1\) and \(m\ge50\) there. At 0.455 they give \(H\le1\) and \(m\ge49\). Here \(m,H\) refer to the graph at the indicated threshold. The degree lower bound at 0.44 carries over to 0.43, and the degree upper bound at 0.43 carries over to both higher thresholds.

## Numerical discovery

The `degrees`, `threepoint` and `crossings` folders contain optional numerical search code. Only `check.sh` and its checked inputs are required for verification. The principal search tools are a dense semidefinite optimizer with constraint generation and a linear refit that keeps the positive kernels fixed. A sample numerical run, using NumPy, SciPy and Clarabel, can be made in a scratch copy. The `explore.sh` script writes proposals under fresh names. Floating proposals can differ across platforms. The trusted kernel uses no optimizer output other than the rechecked rational data.
