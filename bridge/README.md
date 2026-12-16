# A verified entry criterion for the 21-point local proof

See also [the exchange theorem](EXCHANGE.md) for a separate stationary point and a unique minimum on the zero-measurement level set.

Run `python3 check.py` here with Python 3.10+ and python-flint. Replay took about four seconds on worldstream with python-flint 0.8.0. The checker reads two integer point tables and two compressed arrays. It requires no numerical optimizer. The files `reference.txt` and `saddle.txt` define unit tuples \(P,Z\) by normalizing each row. \(Z\) is a convenient reference near the diagonal exchange. No assertion about its exact stationarity or Morse index is needed.

## Statement

For a labelled unit tuple \(Y\), write \(g(Y)=(t_{ij})_{i<j}\), \(t_{ij}=Y_i\cdot Y_j\), and \(\delta_X=\|g(Y)-g(X)\|_2\). The unnormalized Coulomb energy counts each unordered pair once. Define three scalar measurements \(M g(Y)=(a,b,c)\) using zero-based labels.

\[
\begin{aligned}
 a&=t_{0,2}-t_{1,5},\\
 b&=t_{7,8}+t_{7,19}-t_{10,20}-t_{11,20},\\
 c&=t_{6,11}+t_{6,19}-t_{8,16}-t_{10,16}.
\end{aligned}
\]

**Conditional theorem.** Suppose \(E(Y)\le E(P)\). Either row of the next table is sufficient. Choose the reference as follows. In the center \(|a|\le h\), use \(Z\). Outside, use \(P\) if \(a<0\), or its relabelling by the involution below if \(a>0\). In all cases require \(\delta_X\le0.422\) for the chosen reference.

| Absolute first measurement at most | \(b^2+c^2\) at most | \(h\) | Resulting displacement below |
|---:|---:|---:|---:|
| .135 | .0056 | .040 | .1019 |
| .140 | .0022 | .034 | .0795 |

Displacement means the Frobenius norm \(\|Y-P'\|_F\) after orthogonal alignment, for some \(P'\) equal to \(P\) or the stated relabelling. The two rows therefore enter the local comparisons at displacement .102 and .08, respectively. No equality between pair products, graph designation, or structural hypothesis on \(Y\) is used. The result is conditional. The outer step still has to force a labelling satisfying the criterion or another verified local criterion.

The involution in image-list notation is

~~~
1 0 5 3 9 2 20 16 8 4 19 11 13 12 15 14 7 17 18 10 6
~~~

It acts on \((a,b,c)\) by \((-a,-c,-b)\). Thus the criterion spans both choices of the diagonal \(02\) versus \(15\), including their equality.

## Proof of the comparison

Set \(F(v)=v_0^2/2+v_1^2/4+v_2^2/4\) and \(N=.55M^T\mathrm{diag}(1/2,1/4,1/4)M\). For either anchor \(X=P,Z\), put \(d_i=Y_i-X_i\), \(D_i=|d_i|^2\), \(D=\sum_i D_i\). Align to maximize \(\mathrm{tr}(X^TY)\), so \(S=X^TY\) is symmetric positive semidefinite by orthogonal Procrustes and \(Wd=\sum_i X_i\times d_i=0\). Stack \(d\) as a vector whenever needed.

The checker verifies \(R=X^TX\succ6.99I\). With \(T=S-R\) and \(H=d^Td\) in row-matrix notation, direct expansion gives

\[
2\delta_X^2=\mathrm{tr}\big((H+4T/3)^2+2T^2/9+4HS/3+2HR/3\big).
\]

Thus \(D\le3\delta_X^2/6.99\). A second expansion gives \(\delta_X^2=\mathrm{tr}(HR)+\|T+H\|_F^2-\|H\|_F^2/2\ge D(6.99-D/2)\). These inequalities give \(\sqrt D<.16\) if \(\delta_X\le.422\).

For a pair write \(s=X_i\cdot X_j\), \(u=\sqrt{2-2s}\), \(v=|Y_i-Y_j|\), \(p=1/u\), \(L_{ij}d=X_i\cdot d_j+X_j\cdot d_i\), \(q_{ij}=d_i\cdot d_j\), \(z=p^2L_{ij}d\), \(w=p^2q_{ij}\). As \(u^2>.56\), \(|z|\le \sqrt{2D}/.56<1/2\). Put \(h=(1+z)/u\). The identity \(2-3vh+(vh)^3=(vh-1)^2(vh+2)\) gives \(1/v\ge(3h-v^2h^3)/2\), or

\[
 u/v\ge 1+z+w+1.5z^2+3zw+2.5z^3+z^4+(3+z)z^2w.
\]

The final two terms are at least \(-49w^2/16\) by completing a square. Let \(G_X\) be the spherical gradient. Define the symmetric matrix \(A\) by

\[
 d^T A d=\sum_{i<j}p^3(q_{ij}-s(D_i+D_j)/2).
\]

Then \(\sum p^3(L_{ij}d+q_{ij})=G_X\cdot d+d^T A d\). Define \(G=A+L^T(1.5\mathrm{diag}(p^5)+N)L\), \( (Ud)_i=X_i\cdot d_i\), \(J=I-U^TU\), and

\[
 B=JGJ+20U^TU+10W^TW-.22I .
\]

The checker proves \(B\succ0\) and \(UGU^T\succ-2I\). Since \(Ud=-D_\bullet/2\), where \(D_\bullet\) is the vector of the \(D_i\), expand \(d^TGd\) using \(d=Jd-U^TD_\bullet/2\). Adding the penalty \((Ld+q)^TN(Ld+q)\) to the energy comparison and dropping \(q^TNq\ge0\) leaves the cubic

\[
 C[d]=\sum_{i<j}\big(3p^5(L_{ij}d)q_{ij}+2.5p^7(L_{ij}d)^3\big)
       +2q^TN Ld-D_\bullet^TUGJd.
\]

The two fourth-order costs can share the same constant. In fact

\[
 \frac{22}{4}\sum D_i^2+\frac{49}{16}\sum p^5 q_{ij}^2
 \le 6.4\left(\sum D_i^2+2\sum_{i<j}D_iD_j\right)=6.4D^2.
\]

Here \(q_{ij}^2\le D_iD_j\) and the checker tests \(49p^5/32<6.4\) for every pair.

## A nonsymmetric tensor certificate

Only the cubic on the diagonal is prescribed. For each anchor the compressed array proposes matrices \(E_i\), indexed by the 63 scalar coordinates. Make the last two indices symmetric. For any raw coefficient tensor \(C\) symmetric in those indices, let \(R=C-E\) and

\[
 T_{ijk}=E_{ijk}+(R_{ijk}+R_{jki}+R_{kij})/3.
\]

Then \(T[d,d,d]=C[d]\) exactly for every proposed array. Let \(\Pi=I-W^T(WW^T)^{-1}W\), \(H=\Pi B^{-1}\Pi\). The checker verifies by interval elimination

\[
 S_{ij}=\mathrm{tr}(H T_i H T_j),\qquad \Pi S\Pi\prec 6.2^2 I.
\]

For \(Wd=0\), the squared Frobenius norm of \(B^{-1/2}\Pi(\sum d_i T_i)\Pi B^{-1/2}\) equals \(d^TSd\). Bounding the operator norm by the Frobenius norm gives \(|C[d]|\le6.2\sqrt D\, d^TBd\). Since \(6.2(.16)<1\), this proves the useful inequality

\[
 \boxed{E(Y)-E(X)+.55 F(M(g(Y)-g(X)))\ge (.22-6.4D)D-\|G_X\|\sqrt D.}
\]

The generator uses a weighted least-squares redistribution among the three possible first indices. Repeated matrix-exponential updates place more weight on the directions with large norm. All numerical steps are optional. `python3 generate.py` with NumPy and SciPy regenerates both arrays, which must then be checked.

## Finishing the two cases

The checker verifies \(\|G_P\|<10^{-105}\), \(\|G_Z\|<10^{-11}\) and \(E(Z)-E(P)>.00000627\). It bounds \(-a(P)\) between .08668 and .08670, \(|b(P)|+|c(P)|<10^{-10}\), and all three measurements at \(Z\) by \(10^{-10}\) in absolute value. Apply the involution in the exterior if needed. The measurement hypotheses then imply the following bounds on the centered \(F\).

| Local target | Exterior \(F\) | Result \(\sqrt D\) | Center \(F\) | Result \(\sqrt D\) |
|---:|---:|---:|---:|---:|
| .102 | .00260 | < .1018 | .00221 | < .084 |
| .08 | .00200 | < .079 | .00113 | < .056 |

For each row, subtract the worst gradient loss and the penalty. Concavity of \((.22-6.4D)D\) reduces verification to the indicated lower endpoint of \(D\) and \(.16^2\). For the first row the positive excess at \(Z\) can be omitted. For the second row it is included. This excludes the annulus under \(E(Y)\le E(P)\).

In the center let \(P'\) be the stated permuted \(P\), reflected through the plane with normal \((238225474067,788220207452,567413013659)\). The checker verifies \(\|P-Z\|,\|P'-Z\|<.05357\) and \(\|(P+P')/2-Z\|<.00251\). For \(\|Y-Z\|\le r\), average the two squared distances to \(P,P'\). Their minimum is at most \(r^2+.05357^2+2r(.00251)\). With the table's center radii this proves the claimed displacements. In particular no uniqueness assertion at \(Z\) is required.

The alignment and scalar support follow the approach in the 18-point proof, sections 15–16. Here the added penalty has rank three, the quartic costs use complementary parts of \(D^2\), and the trilinear coefficients can vary while preserving the same cubic. The labelled SDP experiment in `pilot/` is separate from this proof.

## A strict exclusion around the diagonal exchange

Combining with the [local theorem](../local/PROOF.md) gives an explicit exclusion independent of the energy hypothesis. For every tuple with
\[
 |a|\le .040,\qquad b^2+c^2\le .0056,\qquad \delta_Z\le .422,
\]
one has \(E(Y)>E(P)+4\cdot10^{-7}\). Indeed, if the displacement from \(Z\) is at least .084, the endpoint test for the first row exceeds this margin. If it is smaller, the averaging argument puts one labelling within .1019 of \(P\). The function \(a\) is 2-Lipschitz in Frobenius displacement on unit tuples, because the two products involve four distinct rows and each product changes by at most the sum of its two row displacements. Since \(|a(P)|>.08668\), both labellings have aligned distance at least \((.08668-.040)/2\) to \(P\). The local theorem supplies energy growth .0008 times the lesser squared distance to \(X_*\) and its relabelling. Its bounds \(d(P,X_*)<10^{-99}\) and \(E(X_*)\ge E(P)-10^{-200}\) finish the strict comparison. This last corollary uses both checkers.

## Separable bounds for an outer checker

A useful corollary needs only pairwise squares. Let \(\mathcal S\) consist of the ten distinct pairs occurring in \(a,b,c\). For \(e=g(Y)-g(P)\), the three rows of \(M\), divided by their Euclidean lengths, are orthonormal. Consequently \(F(Me)\le\sum_{\mathcal S}e_{ij}^2\). The first exterior bound applies directly whenever

\[
 \sum_{i<j}e_{ij}^2\le .178,\qquad \sum_{\mathcal S} e_{ij}^2\le .00260.
\]

For instance, product deviations at most .016 on \(\mathcal S\) and .0296 on the other 200 pairs imply both bounds by \(10(.016)^2+200(.0296)^2=.177792\). The same statement centered at \(Z\) uses .00221 on \(\mathcal S\), so .014 on those ten pairs and .0296 elsewhere suffice. Neither example requires retaining any particular edge.

An outer certificate can target the two inequalities separately or use one penalty. For example, on an appropriately oriented domain, a proved bound

\[
 E(Y)-\lambda\bigl(\|e\|^2+69\sum_{\mathcal S} e_{ij}^2\bigr)
 \ge E(P)-.178\lambda,\qquad \lambda>0,
\]

would suffice at \(P\) since \(.178/69<.0026\). The analog at \(Z\) uses 81 in place of 69, with the right side still centered at \(E(P)\). These are proposed targets. No outer certificate for these weighted inequalities is claimed.

