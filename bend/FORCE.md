# Turning stationarity into a sum of functions of single products

Let \(x_0,\dots,x_{20}\) be distinct unit vectors and
\(t_{ij}=x_i\cdot x_j\).
Put \(f(t)=(2-2t)^{-1/2}\) and \(g(t)=f'(t)=(2-2t)^{-3/2}\).
At a global minimizer of \(E=\sum_{i<j}f(t_{ij})\), each tangential
gradient vanishes. For any ordered pair \(i,j\), dotting the equation
at \(i\) with \(x_j\) gives the scalar identity
\[
  0=g(w)(1-w^2)+\sum_{k\ne i,j} g(v)(u-wv),
  \qquad w=t_{ij},\quad v=t_{ik},\quad u=t_{jk}.                  \tag{1}
\]
This holds independently of which edges are contacts and which
diagonals were used to triangulate the sphere.

The obstruction to using (1) directly in a [face comparison](../coupled/README.md)
is that \(i,j,k\) need not be a face. We can retain the exact
first variation at a chosen center while charging each pair separately.

## 1. Separable lower estimate

Choose any signed multiplier \(r\). At the three slots take constants
\(q,U,V\) respectively for \(w,u,v\), with \(V<1\). They may be
unrelated to any actual configuration. Put \(G=g(V)\). For arbitrary
positive \(\lambda,\mu\) define
\[
\begin{aligned}
 P_v(v)={}& r\,g(v)(U-qv)
  -\tfrac12 |r|\big[\lambda(g(v)-G)^2+\mu(vg(v)-VG)^2\big],\\
 P_u(u)={}& r\,G(u-U)-\tfrac12 |r|(u-U)^2/\lambda,\\
 P_w(w)={}&-r\,VG(w-q)-\tfrac12 |r|(w-q)^2/\mu.
\end{aligned}
\]
Then
\[
               P_v(v)+P_u(u)+P_w(w)\ \le\ r\,g(v)(u-wv).          \tag{2}
\]
Indeed the difference for \(r\ne0\) is exactly
\[
 \tfrac12 |r|\left[
  \left(\sqrt\lambda(g(v)-G)+\operatorname{sgn}(r)
                      (u-U)/\sqrt\lambda\right)^2+
  \left(\sqrt\mu(vg(v)-VG)-\operatorname{sgn}(r)
                      (w-q)/\sqrt\mu\right)^2\right].
\]
Both sides vanish when \(r=0\). The error and its gradient vanish
at the center. In particular a good choice of center can make an
estimate useful even on a box containing a low-energy configuration
whose gradient is nonzero.

Charge \(r\,g(w)(1-w^2)\) **once** at the distinguished slot. Add
the three separate terms (2) for each of the 19 other vertices, with
their own \(\lambda,\mu\). Equation (1) shows that the total addition
is nonpositive on stationary tuples. Sum any number of such tests.
This argument uses no force inequality on the individually sampled
faces. Only the complete tuple must be stationary. In particular,
a positive certificate of this kind can exclude a minimizer from a
domain without giving a lower energy bound for all nonstationary
tuples in that domain.

## 2. Directed radial evaluation

[law.hpp](law.hpp) stores each addition in the basis
\[
          1,\ t,\ t^2,\ g,\ tg,\ g^2,\ tg^2,\ t^2g^2,\ t^2g .
\]
In the constant term of \(P_v\) the two completed squares contribute
\(-|r|G^2(\lambda+\mu V^2)/2\). The linear terms in \(g,tg\)
contribute \(|r|G(\lambda g+\mu V t g)\), in addition to
\(r(Ug-qtg)\). Both squared factors retain their negative signs.
All coefficient computations including division by the weights
use the [previous outward interval arithmetic](../coupled/interval.hpp).

Write the resulting function as \(s_0(t)+g(t)s_1(t)+g(t)^2s_2(t)\)
for quadratics \(s_l\). With \(a=1/(2-2t)\) its pure second derivative
is
\[
 s_0''+g(s_1''+6as_1'+15a^2s_1)
       +g^2(s_2''+12as_2'+48a^2s_2).
\]
The product ceiling .7915 keeps the denominators positive.
[build.py](build.py) inserts the value and curvature into
the [degree-eleven comparison](../strict/README.md#1-complete-exclusions).
A nonedge is charged once. An edge is charged by halves on its
two incident faces. The penalty therefore enters both the
interpolated values and their interpolation losses. The remaining
harmonic squares, angular positive-definiteness check, directed
minimizations and geometric inequalities are unchanged.

## 3. Witness and checks

A terminal tagged `T` consists of the tag, subdivision depth, tolerance,
the degree-eleven witness, and the force data. [law.py](law.py)
checks the data before passing them to the compiled comparison.
The force part consists of 210 centers in original record order
and a list of records `[i,j,r,costs]`. Centers and signed multipliers
have denominator \(2^{34}\). Each `costs` list has 19 positive pairs
of integer numerators with denominator \(2^{24}\), sorted by the
remaining label \(k\) after skipping \(i,j\). The checker requires
each center between −1 and .8 and bounds the numerators so dyadic
conversion is exact. The order and signs are free. The mathematical
proof never uses how the numerical search chose them.

[controls.py](controls.py) independently evaluates the formulas
before expansion using Arb power series, both for a stored witness
and for mixed synthetic signs. At seven dyadic test inputs per
pair, including both negative and positive arguments, it checks that
the compiled value and second-derivative enclosures contain the
independent results. It also checks rejection of malformed input.
These finite controls supplement the algebraic proof and interval
evaluation over the full boxes.
