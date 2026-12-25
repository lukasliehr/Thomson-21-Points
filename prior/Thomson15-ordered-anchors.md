# Four-point geometry from two ordered anchors

These lemmas require stationarity and \(E\le U=80.670244115\).
They apply to every global minimizer. They do not impose an extra assumption
about the shape of the minimizer.

Draw each contact \(X\cdot Y\ge1/5\) by its short great-circle arc.
We prove the following for the 15-point problem.

1. When two contact arcs cross, their endpoints are all mutually adjacent.
2. The short triangle on three mutually adjacent vertices contains no fourth
   point, even on its boundary.

The arguments use the [pair separation theorem](../analytic/README.md) with
upper endpoint \(B=701/1000\). For the proof of that theorem and these
two assertions, run the following from the repository root.

~~~sh
python3 -B camp/exact/base/sepcheck15.py camp/exact/base/sep15.json
python3 -B reduction/angles/check.py
~~~

Both commands use just the Python standard library. The second runs the
stationary separation check and verifies two additional witnesses of a few
kilobytes. The numerical search in [generate.py](generate.py) is optional.

## 1. Two local inequalities

Use **ordered** distinct anchors \(X,Y\) with inner product \(t\), and
write \(a=X\cdot z,\ b=Y\cdot z\) for any of the other 13 points.
The following events are impossible.

| Witness | Condition on \(t\) | Other points required |
|---|---|---|
| [cross.json](cross.json) | \(t\ge0.6944\) | One with \(a\ge0.686,\ b\ge0.2\) |
| [inside.json](inside.json) | \(t\ge0.683\) | Two distinct points each with \(a\ge0.64,\ b\ge0.2\), and with mean \(a\) at least \(0.67\) |

All upper bounds are \(B\). The asymmetry in the second row lets both
points have their large dot product with the *same* anchor.

For clarity, we spell out the asymmetric extension of
[the square completion](../analytic/README.md). Multiply the stationarity
relations at \(X,Y\) by separate coefficients \(c,e\). Use all orders \(j\)
in the harmonics, including the odd ones. With the notation of that argument,
let \(p=(1+t)/2,\ q=(1-t)/2\), and put \(b_j=j\bmod 2\).
Use the real harmonic coefficient
\(d_{\ell j}p^{(\ell-b_j)/2}q^{j/2}/\gamma_{\ell j}\) from the rational
weights **ws**. Its dot product with the real harmonics, summed over
\(\ell,j\), is \(L(z)\). The square completion costs
\[
 C(t)=\sum_{\ell,j}\frac{d_{\ell j}^2 p^{\ell-b_j}q^j}
                                {2h_\ell\gamma_{\ell j}^2}.
\]
In particular the power of \(p\) in the cost for odd \(j\) is \(\ell-1\).
The resulting inequality is
\[
 \begin{split}
 E-U &\ge M(t)+\sum_{z}F_t(z),\\
 M(t)&=\big[1+(c+e)(1+t)/2\big]f(t)
          +78h_0-\tfrac{13}2\sum_{\ell>0}h_\ell-U-C(t),\\
 F_t(z)&=f(a)+f(b)+L(z)+c(b-ta)f'(a)+e(a-tb)f'(b).
 \end{split}
\]
As before, \(f(x)=(2-2x)^{-1/2}\). All terms are polynomial after
clearing the positive chord cubes and using the cubic lower series for
\(f(t)\) from the separation proof. In particular with
\(A=(a+b)/2,\ D=pq-qA^2-p((a-b)/2)^2\), the angular multiplier is
\[
 \sum_k(-1)^k\binom{j}{2k}((a-b)/2)^{j-2k}p^{\lfloor j/2\rfloor-k}D^k
\]
where \(0\le 2k\le j\). The remaining derivative multiplier is the one
in the separation proof.

Let \(m\) be the number of specified points, 1 or 2. In each witness put
\(\beta(t)=\beta_0+\mathrm{rise}\,(t-T)\), with \(T\) the lower endpoint
in the table, and write \(\lambda\ge0\) for the stored slope **s**.
The two tests per row are
\[
 \begin{array}{ll}
 M(t)+m\beta(t)+(13-m)F_t(z)>0 & \text{for an arbitrary point},\\
 F_t(z)-\beta(t)-\lambda(a-a_0)>0 & \text{on the specified rectangle}.
 \end{array}
\]
Here \(a_0\) is \(0.686\) or \(0.67\). Average the first test over the
other \(13-m\) points and add the second test at all specified points.
The slope contribution \(\lambda\sum(a-a_0)\) is nonnegative. This would
give \(E>U\).

The exact computation is [check.py](check.py). It uses the same positive
Bernstein basis and integer subdivisions as the separation proof.
It may discard a rectangle if every point has \(|a-b|>4/5\), since
\(|a-b|\le\|X-Y\|\le\sqrt{2-2T}<4/5\). This test is valid for **every**
\(t\) in the whole interval before using the Bernstein coefficients
in \(t\). The representation at the two endpoints of a chord interval
is rounded outwards. Strict positivity of all required layers is checked
with no floating-point tolerance.

## 2. Crossing

Let \(\theta=1/5\). Suppose arcs \(02,13\) cross and side \(01\) is missing,
after cyclic renumbering. The two positive spans meet, so the signed Gram
matrix of \((x_0,-x_1,x_2,-x_3)\) kills a nonzero nonnegative vector.
For \(u=t_{03}, v=t_{12}, w=t_{23}\) it dominates entry by entry
\[
 A(u,v,w)=
 \begin{pmatrix}
 1&-\theta&\theta&-u\\
 -\theta&1&-v&\theta\\
 \theta&-v&1&-w\\
 -u&\theta&-w&1
 \end{pmatrix}.
\]
Increasing \(u,v,w\) only decreases the quadratic form on the nonnegative
orthant. Exact Schur complements show positive definiteness at
\((0.6944,0.6944,0.6944),\ (B,B,0.686),\ (0.686,0.686,B)\).
Thus the largest of the three exceeds \(0.6944\), \(w>0.686\), and
at least one of \(u,v\) exceeds \(0.686\).

The largest side therefore has another side incident to it of product
above \(0.686\). Take the shared endpoint first. The remaining side of
this triangle is one of the two contact diagonals, giving exactly the
first impossible event. Hence all sides must be contacts.

## 3. Empty triangles

The bound \(2B^2-1<\theta\) already excludes a third vertex on a contact
arc by the triangle inequality for spherical distance. Suppose \(x_0\)
belongs to the short triangle of \(x_1,x_2,x_3\). It is a normalized
nonnegative combination of these vectors, so their signed Gram matrix
with \(x_0\) negated has a nonzero nonnegative kernel vector. Again it
dominates the matrix with first row \((1,-t,-x,-y)\), diagonal 1,
and other off-diagonals \(\theta\), where \(t,x,y\) are the products
with \(x_0\), \(t\) the largest. Positive definiteness at the uniform
value \(0.683\) forces \(t>0.683\).

If \(t+x+y\le2.044\), increase the entries to equality subject to \(B\).
The upper-constrained section at equality is the triangle with corners
the permutations of \((B,B,0.642)\). The comparison matrix is positive
definite at these corners and hence everywhere on the section by
convexity. This is impossible. Consequently \(x,y>0.642\) and their
mean exceeds \((2.044-B)/2=0.6715\). With \(x_0\) first and the point
attaining \(t\) second, this is precisely the second impossible event.

## 4. Consequences used by the graph proof

The [link arguments](../analytic/README.md) now apply. The only geometric
premises admitted in [motifs.py](motifs.py) are an independent triple of
common neighbours, two four-cliques sharing a triangle with nonadjacent extra
vertices, or a four-clique in which no opposite pair of edges can serve as
diagonals. The five-clique exclusion remains a separately checked energy
premise. NetworkX and the larger planarity census are outside the verified
implication. In particular the proof never assumes that the contact graph
itself is planar.
