# Separating a stationary pair

**Theorem.** Suppose 15 distinct unit vectors in real three-space give a
stationary point of the Coulomb energy on the product of spheres. If
\(E\le U=80670244115/10^9\), then every pair has inner product **strictly
below \(701/1000\)**. In particular this holds at every global minimum,
since the reference energy is below \(U\) and a minimum has no collisions.
The stationarity hypothesis matters when using this in a graph proof.

Run both checks from the repository root with Python 3.10+ and the standard
library.

~~~sh
python3 -B camp/exact/base/sepcheck15.py camp/exact/base/sep15.json
python3 -B reduction/analytic/check_sep.py
~~~

The first gives the initial \(4/5\) bound for the full energy sublevel.
The second reads [separation.json](separation.json) as exact rationals. It
verifies the degree-11 minorant on 22 pieces and strict positivity on all
22 Bernstein layers, using 277 rectangles in total. The proof uses the
first variation only.

## 1. Condition on the pair

Write \(f(t)=(2-2t)^{-1/2}\). Consider two of the vectors \(X,Y\), and set
\(t=X\cdot Y\). Suppose
\[
  T=701/1000\le t\le 4/5.
\]
Let \(Z\) consist of the other 13 vectors. For \(z\in Z\) set
\[
 a=X\cdot z,\quad b=Y\cdot z,\qquad
 R(z)=(b-ta)f'(a)+(a-tb)f'(b).
\]
Varying \(X\) along the tangent \(Y-tX\), and \(Y\) along \(X-tY\), gives
\[
  \sum_{z\in Z} R(z)=-2(1-t^2)f'(t)=-(1+t)f(t).
\]
Thus we can add \(c\big((1+t)f(t)+\sum R(z)\big)\) to the energy exactly.
The certificate uses \(c\ge0\).

Use \(p=(1+t)/2,\ q=(1-t)/2\) and take an orthonormal frame beginning with
\((X+Y)/(2\sqrt p)\), \((X-Y)/(2\sqrt q)\). Write \((u,v,w)\) for the
coordinates of \(z\), so
\[
 A=(a+b)/2=\sqrt p\,u,\quad B=(a-b)/2=\sqrt q\,v,
 \qquad D=pq-qA^2-pB^2=pq\,w^2 .
\]

## 2. A square completion for the remaining 13 points

For Legendre polynomials with \(P_\ell(1)=1\), let
\(h=\sum_{\ell=0}^{11} h_\ell P_\ell\) use the coefficients in the file.
The checker proves \(h_\ell\ge0\) for \(\ell>0\) and \(h\le f\) by testing
\(1-rh(1-r^2/2)\ge0\) on \([0,2]\).

For angular orders \(0\le m\le\ell\), put
\[
 \gamma_{\ell m}^2=(1+[m>0])\frac{(\ell-m)!}{(\ell+m)!}.
\]
The real and imaginary parts of
\(\gamma_{\ell m}P_\ell^{(m)}(u)(v+iw)^m\), with the zero imaginary
coordinate omitted at \(m=0\), give a real vector \(\Phi_\ell(z)\).
The superscript denotes an ordinary derivative. The spherical harmonic
addition theorem gives
\(\Phi_\ell(z)\cdot\Phi_\ell(z')=P_\ell(z\cdot z')\). In particular
\(\|\Phi_\ell(z)\|=1\). With \(S_\ell=\sum_{z\in Z}\Phi_\ell(z)\), the
energy of pairs within \(Z\) is at least
\[
 78h_0-\frac{13}{2}\sum_{\ell>0}h_\ell+
       \frac12\sum_{\ell>0} h_\ell\|S_\ell\|^2 .
\]

The entries in the field **ws** are weights \(d_{\ell m}\) on even
orders \(m\), with \(\ell>0\) and \(h_\ell>0\). Define
\[
\begin{aligned}
 L(z)&=\sum_{\ell,m}d_{\ell m}\,
 p^{\ell/2}q^{m/2}P_\ell^{(m)}(u)\operatorname{Re}\big((v+iw)^m\big),\\
 C(t)&=\sum_{\ell,m}
 \frac{d_{\ell m}^2p^\ell q^m}{2h_\ell\gamma_{\ell m}^2}.
\end{aligned}
\]
Use the coefficient vector whose real coordinates are
\(d_{\ell m}p^{\ell/2}q^{m/2}/\gamma_{\ell m}\), with all unlisted
coordinates zero. Completing the square against \(S_\ell\) gives
\(\frac12\sum h_\ell\|S_\ell\|^2\ge\sum_{z\in Z}L(z)-C(t)\).
Combining this with stationarity yields the bound
\[
 E-U\ge
 \underbrace{(1+c(1+t)) f(t)+78h_0-\frac{13}2\sum_{\ell>0}h_\ell-U-C(t)}_{M(t)}
  +\sum_{z\in Z}\big[f(a)+f(b)+L(z)+cR(z)\big].
 \tag{1}
\]

## 3. Checking a polynomial on a box

The factors of \(p,q\) in \(L\) clear all square roots. If
\(P_\ell(u)=\sum_i p_{\ell i}u^i\), a summand of \(L\) is \(d_{\ell m}\)
times the product of
\[
 \sum_{i\ge m} p_{\ell i}\frac{i!}{(i-m)!} A^{i-m}p^{(\ell-i)/2},
 \qquad
 \sum_{k=0}^{m/2}(-1)^k\binom m{2k} B^{m-2k}p^{m/2-k}D^k.
\]
Only indices of the same parity as \(\ell\) occur in the first factor.
These are the derivative and angular polynomials of
[check_sep.py](check_sep.py).

Replace \(f(t)\) in \(M\) by
\[
 \frac{\lfloor 10^{14}f(T)\rfloor}{10^{14}}
 \sum_{k=0}^3 \frac{\binom{2k}k}{4^k}\left(\frac{t-T}{1-T}\right)^k .
\]
This rounds the initial factor down using integer square root and takes
four terms of a positive series. The resulting \(\underline M\le M\).
Now substitute \(r=|X-z|,\ s=|Y-z|\), so \(a=1-r^2/2\), \(b=1-s^2/2\).
The checker proves strict positivity of
\[
 r^3s^3\big(\underline M(t)+13L(z)\big)
 +13\big(r^2s^3+s^2r^3+c[(b-ta)s^3+(a-tb)r^3]\big)
 \tag{2}
\]
on \([0.632455,2]^2\times[T,4/5]\). This covers every actual triple by
the first separation check. In particular \(f(a)=1/r,\ f'(a)=1/r^3\),
and likewise for \(s,b\). Divide (2) by \(13r^3s^3\) and sum over the 13
points in (1). This forces \(E>U\), proving the claim.

The three changes of basis use the identity that the Bernstein coefficient
of \(x^k\) at index \(i\) in degree \(n\) on \([0,1]\) is
\(\binom{i}k/\binom nk\). For each interval, substitute its affine
parametrization and multiply all coefficients by the same positive integer
to clear denominators. Each Bernstein coefficient in the variable \(t\)
is now a bivariate polynomial in \(r,s\). The checker proves each one
positive by alternating the chord variables in de Casteljau subdivisions
at the midpoint. Each child is rescaled by a common power of two. At every
accepted rectangle all coefficients are positive. Positivity on the
original box follows twice from the partition of unity property of the
Bernstein basis.

## 4. Reusing the bound

For ordered anchors the two first variations can be multiplied separately
by \(c,e\). Then \(cR\) in (1) becomes
\[
 c(b-ta)f'(a)+e(a-tb)f'(b)
\]
and the multiplier of \(f(t)\) becomes \(1+(c+e)(1+t)/2\).
To allow odd angular orders as in [the ordered-pair checks](../angles/check.py),
replace \(p^{\ell/2}\) in \(L\) by \(p^{(\ell-(m\bmod 2))/2}\), and use
the square of that factor in \(C\). In the second angular polynomial use
\(\lfloor m/2\rfloor\) in place of \(m/2\) throughout. The same completion
and polynomial calculation apply.

[generate.py](generate.py) searches at \(t=T\) by a sampled second-order
cone program. It uses a common lower bound for the 13 summands of (1)
and one rotated quadratic cone per positive harmonic degree to pay the
square completion cost. It adds samples near active constraints. Only the
exact box test establishes the uniform conclusion. The following optional
search uses NumPy, SciPy and Clarabel. With the local environment it
reproduced the JSON byte for byte.

~~~sh
python3 -B reduction/analytic/generate.py /tmp/n15an-proposed.json
cmp /tmp/n15an-proposed.json reduction/analytic/separation.json
~~~

## 5. Consequences for induced graphs

As in the graph reduction, join two vectors when their inner product is at
least \(\theta=1/5\). The following elementary observation applies to every
configuration of distinct points.

**No induced \(K_{2,3}\).** Suppose \(P,Q\) are nonadjacent and \(z,z'\)
are common neighbors on the same closed side of the great circle through
\(P,Q\). Antipodal \(P,Q\) have no common neighbor. Otherwise take
\(s=P\cdot Q<\theta,\ a=P\cdot z,\ b=P\cdot z'\). Order the neighbors so
that \(z\) has at least as large an unsigned azimuth from \(Q\) about \(P\)
as \(z'\) does. This azimuth is at most \(\pi\), and bounds the azimuth
between them above. Using \(Q\cdot z\ge\theta\) gives
\[
 z\cdot z'\ge ab+\sqrt{1-b^2}\frac{\theta-sa}{\sqrt{1-s^2}}\ge\theta.
\]
Indeed \(g(x)=(\theta-xa)/\sqrt{1-x^2}\) is decreasing on \((-1,1)\)
since \(g'(x)=(\theta x-a)/(1-x^2)^{3/2}\le0\), and \(s\le b\).
Of three common neighbors two are on the same closed side. Hence the
three cannot be independent.

**Conditional graph tests.** [geometry.py](geometry.py) assumes that no
vertex lies inside a contact triangle and that two crossing contact arcs
have all four endpoints mutually adjacent. The separation proved above
also rules out a third vertex on a contact arc. Indeed
\(2\arccos(701/1000)>\arccos(1/5)\). The tests use the separate \(K_5\)
exclusion, recorded at degree four for key `5.00000.1eeeeef`.

* For an edge \(PQ\), two common neighbors on the same side are adjacent.
  Otherwise the triangles on base \(PQ\) would either contain one another's
  third vertex or have crossing sides. To see the alternatives, project the
  open hemisphere about \(P\) centrally onto its tangent plane. All four
  vertices lie in it and short arcs become line segments. This excludes
  an edge with three independent common neighbors, labelled `edge+I3`.
* A \(K_4\) projects to a convex quadrilateral. If two \(K_4\)'s share a
  triangle, each extra point is beyond exactly one of its three sides.
  At a side chosen by neither, both extras lie on the same side, so are
  adjacent by the preceding argument. This would form a \(K_5\), excluding
  `K5-e`.
* Each crossing diagonal of a \(K_4\) has exactly two common neighbors.
  They lie on opposite sides, so any additional common neighbor would be
  adjacent to at least one of them, producing another \(K_4\) on a shared
  triangle. Thus a \(K_4\) needs an opposite pair of edges of common-neighbor
  count two, even in an induced subgraph. The failure label is `diagonals`.
* An edge can cross at most one other edge, since its two common neighbors
  determine that edge. Removing all eligible diagonals yields a planar
  subgraph. For a stronger test, try every eligible diagonal choice in each
  \(K_4\), delete both chosen diagonals and join their endpoints to a new
  crossing vertex. The actual choice must yield a planar graph. Moreover
  each triangle belonging to no \(K_4\) has uncrossed sides and empty
  interior, so one can add a new vertex inside, adjacent to its three
  corners. These failures are labelled `nonplanar`, `planarization` and
  `faces`.

[invalid.tsv](invalid.tsv) records the first applicable test for 1,305 of
the 7,837 historic exclusions, including the original \(K_5\) premise.
This is search data. In particular the \(K_5\) entry cannot replace its own
energy proof. The planarity tests use NetworkX. The exact stationarity
checker has no dependency on this search. To regenerate the table, run

~~~sh
python3 -B reduction/analytic/geometry.py - /tmp/n15an-list.tsv
cmp /tmp/n15an-list.tsv reduction/analytic/invalid.tsv
~~~

Replace the dash with an uncompressed graph derivation to include its
premises and pending patterns.
