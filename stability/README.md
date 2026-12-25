# One-sided entry on 24 shared edges

Use the reference indices of [remaining.json](../continuum/remaining.json).
Write \(X\) for the normalized [exchange table Z](../bridge/saddle.txt),
\(s_{ij}=x_i\cdot x_j\), and \(P\) for the separately normalized
[trial](../local/reference.txt). Each row \(i\) is placed at
`permutations[str(j)][i]` in record \(j\).
For the competitor \(B\) let \(t=g(B)\) be the 210 unordered products,
\(\delta=\|t-s\|_2\), and \(U_0=167.6416224\).

**Result.** Keep the product cap .792 and the energy ceiling \(E(B)\le U_0\).
For a competitor satisfying the remaining product intervals of any one
of cases 3, 7 and 8, the 24 lower bounds in this table imply
\(\delta<.524\). Each is a closed lower bound on a product. No further
upper bounds are needed beyond the existing intervals. Consequently a
global minimizer satisfying these tests is congruent to the isolated
candidate up to relabelling and orthogonal transformations, by
[the enlarged exchange comparison](../extend21/README.md).

| Group | Approximate \(s\) | Lower bound on \(t\) | Pairs |
|---|---:|---:|---|
| 1 | .607271 | .587 | 0–15, 1–14, 2–13, 5–12 |
| 2 | .635790 | .631 | 8–14, 8–15, 10–12, 10–15, 11–12, 11–13, 13–19, 14–19 |
| 3 | .647091 | .641 | 6–15, 7–12, 13–16, 14–20 |
| 4 | .673685 | .662 | 3–12, 3–13, 4–12, 4–15, 9–13, 9–14, 14–18, 15–18 |

**A second test on the same 24 products** allows any one of
the three families and uses only the additional bounds
\( |t_e-s_e|\le.020\) on these pairs. It implies
\(\delta<.355\). This also lies inside the earlier .43035
two-copy comparison about Z.

The 24 pairs are the six edges at each of vertices 12–15 in
\(C=\{ij:s_{ij}>.55\}\). This graph has 52 edges. It consists of the
55 shared triangulation edges after deleting the pairs \((1,5),(6,7),(6,20)\).
Thus it uses the central skeleton independently of which of the five
quadrilateral diagonals are actual contacts. The earlier 52-edge set
for nine families in [labels.json](../continuum/labels.json) has
different labels and edges.

## Replay and numerical generation

From the checkout root, run `bash stability/replay.sh` with the Worldstream
Python environment and assertions enabled. [replay.log](replay.log)
records the checks, which use python-flint and the existing rational
three-point checker with gmpy2. They took 61.445 seconds overall on
the shared server. This replay takes the three remaining
domains and the [earlier entry theorem](../extend21/README.md) as
inputs. Run the prior stages in [CONTINUOUS.md](../CONTINUOUS.md) for
their own proofs. No numerical optimizer is needed for the replay.

For example, `python3 -B stability/exterior.py 3 0` prints a 210-interval
box for one extremal branch in case 3. Use indices 0 through 16, 13
and 7 respectively for cases 3, 7 and 8. The branches count edge
choices on the exterior. They are separate from the 39 inputs in
[the reconstruction](../continuum/CURVE.md).

For optional numerical regeneration, run `bash stability/search/discover.sh`
in a fresh Worldstream copy with the N15 reference checkout described in
[the earlier solver notes](../push/entry/search/README.md). It writes
proposals under `stability/proposed/`. The solver uses degree six and
ten Legendre orders for the one-sided and 52-edge tests. The .020
comparison uses degree eight and eleven Legendre orders. Its floating
iteration was stopped after 54 steps and followed by three repair steps.
Its proposed arrays undergo the same independent verification as the
other comparisons. [envelope.py](search/envelope.py) forms the optional
proposal bounds from `remaining.json` by merging orbits, with an
approximate product as key. Interval inclusion in the actual replay
is checked for all labels and does not rely on that grouping.

## The exterior has 39 single-edge branches

For each family, [events.py](events.py) verifies permutations against the
entire triangulation and all 210 family intervals. Each permutation
transports the whole lower-bound test to a second sufficient test. There
are two different tests for case 3 and one each for cases 7 and 8.
A global minimum outside the proposed congruence class must fail **every**
such test. This gives the following covers. Their branches can overlap.

| Family | Tests | Single-edge cover | Simultaneous failures before simplification | After removing redundancies | Representatives of simultaneous failures |
|---|---:|---:|---:|---:|---:|
| 3 | 2 | 17 | 576 | 303 | 160 |
| 7 | 1 | 14 | 24 | 24 | 14 |
| 8 | 1 | 8 | 24 | 24 | 8 |

Read [branches.json](branches.json) in reference order.
Each condition is \([i,j,v]\) in millionths.

* In `tests` all products in any one row must satisfy
  \(10^6 t_{ij}\ge v\) for entry.
* In `combined` let \(L_e\) be the largest lower threshold at edge \(e\)
  among all the tests, divided by \(10^6\). The set and these weights
  are invariant under the checked permutations. If entry fails, choose
  an edge minimizing \(t_e-L_e\). Up to the family permutations only the
  `coarse` representatives need be used. The complete conditions on that
  branch are
  \[
   t_e<L_e,\qquad t_f-t_e\ge L_f-L_e
   \quad\text{for all }f\text{ in the combined set}.
  \]
  The minimum is strictly negative. Ties are allowed in the relative
  inequalities. [exterior.py](exterior.py) propagates their interval
  consequences, with strict upper endpoints. Its output can still be
  strengthened by using the relative inequalities throughout the search.
* Alternatively, `branches` contains conjunctions of one or two strict
  inequalities \(10^6t_{ij}<v\). Form one failing edge per test and
  combine repeated edges by the smaller threshold. Remove a conjunction
  if another has a subset of its edges and at least the same thresholds
  on this subset. The checker verifies coverage and the orbits directly.

These reductions apply to whole families. When using an exact contact
pattern, transport the pattern and all current bounds as well, or restrict
to permutations preserving them. A minimizer need not have any of these
symmetries. The exterior branches still require further work.
This argument alone removes no entire family.

## Other sufficient regions

Let \(A_C=\sum_{e\in C}(t_e-s_e)^2\). The following three tests need
only the cap .792 and \(E\le U_0\). They impose no conditions on the other
158 products within that cap.

* \(\max_C|t_e-s_e|\le.022\) implies \(\delta<.522\).
* Simultaneous half-widths .020, .020, .020, .028 in groups 1 through 4
  and .045 on the remaining 28 edges of \(C\) imply \(\delta<.536\).
* \(A_C\le .01130\) implies aligned distance to \(X\) below .20999.
  This permits larger errors on individual products.

The exact tests use the normalized tables. [criteria.json](criteria.json)
records products rounded to trillionths for fast conservative screening.
Run [screen.py](screen.py) with a JSON array of 210 product intervals in
reference order, with endpoints in millionths. It reserves one unit in
the last place of each stored center and checks all the input products
of a test simultaneously. It treats the endpoints as closed. An empty
result leaves the box open. [controls.py](controls.py) verifies the
rounding, both candidate copies and the exchange center as positive
controls, the second comparison table as a negative control and the
three initial envelopes as inconclusive.

## Proof by labelled three-point inequalities

The rational checker is the earlier [check16.py](../push/entry/check16.py)
with [orbit expansion](../push/entry/codec.py). See the
[polynomial proof](../push/entry/README.md) for the derivation.
The energy plus a separate polynomial on each pair is minorized by
squares of labelled spherical harmonics and rooted tangent powers,
triple polynomials and univariate remainders. The factors give rational
positive semidefinite matrices. The real cross term of tangent power
\(k\) at a root with radial products \(u,v\) and opposite product \(w\)
is polynomial by
\[
 Q_0=1,\quad Q_1=w-uv,\quad
 Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}.
\]
This allows checking each triple separately. Nonnegative terms use the
Gram determinant and the products \(1-x^2\) in the normalized interval
variables. Residual polynomials are charged by the absolute sum of all
nonconstant Chebyshev coefficients. For the Coulomb minorants use the
positive chord to clear denominators. Every labelled pair and triple
is checked after expansion. The order-eight symmetry used during
discovery makes no restriction on the unknown configuration.

For the uniform and varying-width tests and the one-sided test,
[verify.py](verify.py) checks exactly
\[
 E-\lambda\sum_{e}(t_e-c_e)^2\ge B_0,\qquad
 |c_e-s_e|<10^{-9}
\]
on the stated domains. It verifies the common coefficient and perfect
squares as rational identities, and checks inclusion of every required
interval. The 24-edge tests allow the full coordinatewise envelope of
the three families on all remaining products. Consequently
\[
 \delta\le\sqrt{(U_0-B_0)/\lambda}+\sqrt{210}\,10^{-9}.
\]
Here are the lower bounds, rounded down for display.

| Test | \(\lambda\) | \(B_0\) |
|---|---:|---:|
| [52 uniform](core52.xz) | .0075 | 167.639587078586167372 |
| [52 varying](orbit.xz) | .010 | 167.638754950774749218 |
| [24 lower bounds](floors.xz) | .010 | 167.638889685529438045 |
| [24 uniform](uniform.xz) | .010 | 167.640368685386576136 |

For the [aggregate certificate](ell.xz), the pair terms approximate the
sum \(1.5 A_C-.04\delta^2\). [aggregate.py](aggregate.py) charges all
three residual coefficients of each pair by absolute values since
\(|t_e|\le1\). Their combined cost is below \(8.1\cdot10^{-9}\).
Each error on \(C\) is below .119 if \(A_C\le.01130\). On this box,
\[
 E+1.5 A_C-.04\delta^2\ge 167.640288599.
\]
Thus \(\delta^2<.458\) under the aggregate assumption and the energy
ceiling. Write \(S=d(X,B)^2\) for aligned squared distance.
Since \(X^TX\succ6.99I\), the [trace bounds](../local/PROOF.md)
\(S\le 3\delta^2/6.99\) and \(S(6.99-S/2)\le\delta^2\)
imply \(S<.2589^2\).

## A rigidity estimate with the energy ceiling

The second step of the aggregate proof is a local estimate uniform
in all 60 aligned displacement directions. We show
\[
 d(X,B)\le .2589,\quad E(B)\le U_0
 \quad\Longrightarrow\quad S<3.9 A_C.
\]
In particular \(3.9(.01130)<.20999^2\). This step uses the small
[basis](rigidity.xz) and [rigidity.py](rigidity.py).

Use Sections 1 and 3 of the [exchange proof](../extend21/README.md).
For clarity, let \(d=B-X\) after orthogonal alignment, \(Wd=\sum x_i\times d_i=0\),
\(Ud=(x_i\cdot d_i)_i\), \(J=I-U^TU\), \(D_i(d)=|d_i|^2\).
For each pair suppress indices, set \(a=s_{ij}\), \(b=(2-2a)^{-1/2}\),
and put
\[
 Ld=x_i\cdot d_j+x_j\cdot d_i,\qquad
 Q(d)=d_i\cdot d_j-a(D_i+D_j)/2,\quad
 x=b^2 LJd,\quad q=b^2Q(d).
\]
Then \(t-a=b^{-2}(x+q)\). Define \(d^TAd=\sum b^3 Q(d)\),
\(k=13\), \(K=UAU^T+kI\), \(F=kU-UAJ\). Let
\[
 d^THd=d^T(JAJ+kU^TU)d+1.5\sum b x^2 .
\]
The minorant with tangent parameter \(x\) gives
\[
\begin{aligned}
 E(B)-E(X)-\nabla_S E(X)\cdot d\ge{}
 &d^T H d+D(d)^TFd+\tfrac14D(d)^T K D(d)\\
 &+\sum b\left[3xq+2.5x^3+(3+x)qx^2+x^4\right].
\end{aligned}
\]
This follows from \((w-1)^2(w+2)\ge0\) at
\(w=(1+x)\sqrt{1-2x-2q}\), and \(Ud=-D(d)/2\).
The common [algebra checker](../extend21/algebra.py) bounds the
constant energy excess over \(U_0\) strictly above the gradient loss.
It uses \(k=5.5\) internally. The new checker updates all occurrences of
this radial parameter to 13.

Take \(h=.95\), \(m_e=3.9\) on \(C\) and zero elsewhere.
Multiply the lower polynomial by \(h\) and add
\(\sum m_e b^{-4}(x+q)^2-S\). Project the 60 columns of the
stored basis onto \(\ker W\), call them \(M\), and put
\(N=M\Lambda^{-1/2}\) for the supplied positive diagonal weights.
Both arrays are stored in units of \(10^{-10}\). In \(d=Mv=Nz\)
the checker verifies, for \(\eta=.999999\),
\[
 M^TM\succ\eta I,\qquad
 N^T\big[h H+(LJ)^T\operatorname{diag}(m_e)LJ-I\big]N\succ\eta I .
\]
Hence \(|v|<R=.259\) and the quadratic part exceeds
\(\eta|z|^2\) for \(z\ne0\). With \(\nu=.225\), the row bounds give
\(|x|<2\nu<1\). Thus \(|x^3 q|\le\nu(x^4+q^2)\).

On \(V=v\otimes z\) define \(\mathcal L V=(\sqrt b\,q,\sqrt b\,x^2,D(d))\),
using one copy each of \(M,N\). The cubic is \(2z^T C_0 V\).
For its fully symmetric coefficients \(T_{ijk}\) in \(z\), the checker
uses \((C_0)_{k,ij}=3\sqrt{a_i}T_{ijk}/(2(a_i+a_j+a_k))\) with
\(a_i=\Lambda_i^{-1}\), recovering the polynomial by cyclic summation.
The cubic includes \(2\sum m_e b^{-4}xq\).
The remaining lower quartic is \(V^T\mathcal L^TJ_0\mathcal L V\)
where the pair blocks and row block are
\[
 \begin{bmatrix}m_e b^{-5}-h\nu&1.5h\\1.5h&h(1-\nu)\end{bmatrix},
 \qquad h K/4.
\]
Set \(G=\mathcal L\mathcal L^T\), \(\gamma=7.2\).
Testing \(G\succ0\) and \(\gamma G+GJ_0G\succ0\) proves
\(B_4=\gamma I+\mathcal L^TJ_0\mathcal L\succ0\) by decomposing
into \(\ker\mathcal L\) and its orthogonal complement.
Use
\[
 B_4^{-1}=\big[I-\mathcal L^T(\gamma I+J_0G)^{-1}J_0\mathcal L\big]/\gamma.
\]
The final test \(C_0 B_4^{-1}C_0^T\prec(\eta-\gamma R^2)I\)
gives nonnegativity by completing the square and using
\(|V|^2\le R^2|z|^2\). Therefore
\(h(E(B)-U_0)+3.9A_C-S>0\), as claimed.
