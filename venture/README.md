# Removing three quarters of both near bands

**Global optimality remains open.** Use the [58-assignment theorem](../flux/README.md)
and the [invariant envelope](../flux/live.json) in its main labels.
All product slots are in lexicographic unordered-pair order. Write \(t_{ij}\)
for the products of a competitor on the unit sphere, \(E=\sum_{i<j}(2-2t_{ij})^{-1/2}\),
\(U=167.6416224\), and \(s_{ij}=Z_i\cdot Z_j\) from the separately
normalized rows of [the exchange table](../bridge/saddle.txt).

## Direct entry from 16 spokes

The [degree-ten certificate](direct10.xz) uses only the additional
floors **.613 on the eight images of 8–14** and **.644 on the eight
images of 3–12**. Call the two orbits \(B,A\), respectively.
For rational centers satisfying \(|c_{ij}-s_{ij}|<10^{-9}\),
[complete.py](complete.py) verifies
\[
 E-.0052\sum_{i<j}(t_{ij}-c_{ij})^2>167.639539233876505782.
\]
Consequently \(E\le U\) implies \(\delta<.6462\), where
\(\delta^2=\sum_{i<j}(t_{ij}-s_{ij})^2\).
The [annulus theorem](../gate/README.md) then proves entry.

Thus a noncongruent global minimizer must have **a B product below
.613 or an A product below .644**. The distinction between choosing a
new worst edge and retaining the previous one matters. With the
[previous maximum deficit](../flux/README.md#4-two-remaining-events)
\(\theta\), all 16 floors hold if \(\theta\le 3/4\), so only
\(\theta>3/4\) remains. The [old pivot labels](complete.json)
therefore give the following near intervals.

| Old pivot | Earlier near band | Remaining near band |
|---|---|---|
| 8–14 | [.611, .619) | **[.611, .613)** |
| 3–12 | [.643, .648) | **[.643, .64425)** |

This removes three quarters of the length of each near interval.
The 15 relative inequalities still apply. The conclusion concerns
the continuous bands. It makes no claim to remove entire assignments.

## New sufficient condition on 20 spokes

At a global minimizer it suffices to impose all 20 closed lower bounds
in the last column. Use the existing envelope on every other product.
The orbits refer to the eight verified permutations in the current theorem.

| Orbit | Representative | Size | Earlier 20-spoke test | New 20-spoke test |
|---|---|---:|---:|---:|
| \(B\) | 8–14 | 8 | .611 | .609 |
| \(A\) | 3–12 | 8 | .643 | .641 |
| \(D_1\) | 0–15 | 4 | .559 | .559 |

The [degree-eight comparison](narrow8.xz) gives the strict lower bound
\[
 E-.008\sum_{i<j}(t_{ij}-c_{ij})^2>167.638629991383750714,
 \qquad |c_{ij}-s_{ij}|<10^{-9}.
\]
In particular, under \(E\le U\),
\[
 \delta=\sqrt{\sum_{i<j}(t_{ij}-s_{ij})^2}
 \le \sqrt{(U-167.638629991383750714)/.008}+\sqrt{210}\,10^{-9}
 <.612 .
\]
This is inside the [verified .6462 comparison](../gate/README.md).
Thus a global minimizer obeying these bounds is congruent to the
[locally isolated solution](../local/PROOF.md) up to relabelling and
orthogonal transformations.

[audit.py](audit.py) expands both sets of compressed factors using the
[existing rational three-point verifier](../push/entry/README.md).
The verifier checks all 210 pairs and 1,330 triples, with a separate
class for each label and Legendre orders through 16. The checker verifies
every interval inclusion and the exact quadratic prices, checks each
center with Arb and reserves \(2\cdot10^{-8}\) for the aggregate
rounding error. It also checks invariance of the domains and orbits.
No symmetry of the minimizing tuple is assumed.

## Consequences in the preceding exterior labels

Use the [maximum relative deficit](../flux/README.md#4-two-remaining-events)
\(\theta=\max_{f\in B\cup A}(M_f-t_f)/w_f\) and the old values
\((M_B,M_A)=(.619,.648)\), \((w_B,w_A)=(.008,.005)\).
If \(0<\theta\le5/4\), all \(B\) products are at least .609 and all
\(A\) products are at least .64175. In particular every counterexample
in this range requires a product **below .559 on at least one of
0–15, 1–14, 2–13, 5–12**. The implication reaches through one
quarter of each preceding middle band.

| Old pivot | Newly covered part of the middle band |
|---|---|
| 8–14 | \([.609,.611)\) |
| 3–12 | \([.64175,.643)\) |

The additional conclusion holds on the larger rectangular domain
\(B\ge .609, A\ge .641\), where an orbit inequality is understood
entrywise. Keep all earlier simultaneous conditions wherever applicable,
including the two near-band tests.

### Exact angular costs of deficient sectors

The following improvements apply to the [earlier signed scores](../radii/README.md).
In each row, a noncongruent global minimizer must exceed both displayed
total bounds. Moreover, **one common center** must exceed both peak
thresholds. A peak is the maximum of the four individual center scores.
The common center need not maximize either score.

| Domain | \(H(Z)\) | \(\max_j H_j(Z)\) | \(H(P)\) | \(\max_j H_j(P)\) |
|---|---:|---:|---:|---:|
| Entire exterior | .035786 | .035786 | .026871 | .026871 |
| \(B\ge .609,A\ge .641\) | .104093 | .075795 | .074393 | .049886 |
| \(B\ge .611,A\ge .643\) | .116531 | .082506 | .088115 | .064788 |
| Previous row with \(D_1\ge .550\) | .184883 | .082506 | .155409 | .082195 |

Orbit comparisons in this table are entrywise. On the extended domain
the failure on \(D_1\) forces two distinct signed changes on the center
and outer links of a failing spoke, of sizes above .00427 and .00477.
[cover.py](cover.py) checks this using the [two-endpoint ratios](../radii/ends.json)
.0885 and .0990 and the smallest Z product in \(D_1\).
The stronger consequences inside the earlier near bands remain in force.

**Angular comparison.** Let \(X\) denote one of the two reference tables.
At any of the four six-valent centers let \(F\) be the six radial pairs
and \(W\) their six cyclic sides. Use the same signed sum
\[
 H_j(X)=2g\sum_{e\in F}(t_e-s_e)_+
       +d\sum_{e\in W}(s_e-t_e)_+
       -c\sum_{e\in W}(t_e-s_e)_+ ,
\]
where \(s_e\) now uses \(X\) and the triples \((g,d,c)\) are
\((1.08,2.76,1.58)\) for Z and \((1.11,2.78,1.56)\) for P.
The total \(H\) sums these four values. In a sector let \(p,q,r\)
be the two radial products and the side product, with reference values
\(P_0,Q_0,R_0\). Put
\[
 \alpha(p,q,r)=\arccos\frac{r-pq}{\sqrt{(1-p^2)(1-q^2)}}.
\]
By the [previously checked sector bounds](../radii/turn.py) the side
can be replaced by \(R_0\) at cost at most
\(d(R_0-r)_+-c(r-R_0)_+\) in an upper estimate.
The radial changes at that fixed side have cost at most
\(g[(p-P_0)_++(q-Q_0)_+]\) if we ignore all earlier credits for
deficiencies.

For a prescribed subset of deficient spokes impose upper bounds
strictly below their respective reference products. Take \(U,V\)
to be these bounds for this sector, using the reference product
where no cap is prescribed. Then put
\[
 x=\min(U,V/R_0),\qquad y=\min(V,U/R_0).
\]
We claim the stronger upper bound
\[
 \alpha(p,q,R_0)\le
 \alpha(x,y,R_0)+g[(p-P_0)_++(q-Q_0)_+].
\]
With neither spoke capped this follows from the preceding radial
comparison and maximality of \(\alpha(x,y,R_0)\) on
\([0,U]\times[0,V]\). With both capped this same maximum suffices.
It follows by differentiating the cosine as in the
[one-link extremum](../core/WINDING.md). The determinant at the
maximizing pair is checked directly for each deficient sector.

Suppose just \(p\) is capped. If \(q\le Q_0\) the same maximum again
suffices. Otherwise the mixed derivative has fixed sign,
\[
 \frac{\partial^2\alpha}{\partial p\,\partial q}
 =\frac{1-R_0^2}{(1+2pqR_0-p^2-q^2-R_0^2)^{3/2}}>0 .
\]
The determinant is positive on the whole comparison rectangle by
the earlier corner checks. Thus
\[
 \alpha(p,q,R_0)-\alpha(p,Q_0,R_0)
 \le \alpha(P_0,q,R_0)-\alpha(P_0,Q_0,R_0)\le g(q-Q_0).
\]
Apply the rectangle maximum to the remaining term. Interchanging
the roles of \(p,q\) proves the last case.

Subtract the sector estimates from the reference angles and sum.
The actual and reference angles each sum to \(2\pi\). Hence
using the two winding identities gives
\[
 H_j(X)\ \ge\
 \sum_{\text{sectors at }j}
 \big[\alpha(P_0,Q_0,R_0)-\alpha(x,y,R_0)\big].
\]
For an unaffected sector the checker verifies \(P_0>Q_0R_0\) and \(Q_0>P_0R_0\), so its contribution is zero.
If two capped spokes share a sector, its cost is computed once with
both caps.

**Finite check.** [deficit.py](deficit.py) checks four lists of
possible simultaneous deficiencies. A condition on an orbit below
means that at least one product in that orbit is below the threshold.
In the comparison its strict cap may be relaxed to a closed one.

| List | Deficiencies | Choices |
|---|---|---:|
| 1 | \(B<.609\) or \(A<.641\) | 16 |
| 2 | \((B<.611\) or \(A<.643)\) and \(D_1<.559\) | 64 |
| 3 | \((B<.613\) or \(A<.644)\) and \(D_1<.550\) | 64 |
| 4 | \((B<.613\) or \(A<.644)\) and \(D_1<.559\) and \(D_2<.580\) | 256 |

List 1 covers failure of either new eight-spoke floor. Otherwise the
new degree-eight result requires a \(D_1\) failure. If either of the
earlier eight-spoke floors fails, list 2 applies. In the remaining
case the direct degree-ten theorem forces a failure at .613 or .644,
and [the earlier two near tests](../radii/README.md) supply the
additional failures for list 3 or 4.
The four domains in the first table can therefore use lists 1–4, 2–4,
3–4 or 4 alone, respectively. All prices are enclosed using Arb.
Both sums and maxima are rounded strictly down before taking the
least over each list. [signed.json](signed.json) stores these bounds
in millionths. For each of the 400 choices the checker also tests both
reference losses at the same center, using the strongest applicable
cumulative row. Earlier rows have only smaller thresholds.

## Replay and use

The [combined Worldstream replay](replay.log) took 42.365 seconds on one CPU, excluding prior stages and numerical search.
Run `bash venture/replay.sh` after the preceding theorem in the project
copy on Worldstream. Keep assertions enabled. [cover.json](cover.json)
stores the extended obligations in millionths. The older upper-endpoint
convention is strict, and each trigger threshold in the new file is a
closed lower endpoint. `floors` uses the order \(B,A,D_1,D_2\), with
.44 for \(D_2\) already implied by the contact graph.

~~~python
from venture.read import condition, entry

additional = condition(box)
inside = entry(box)
~~~

The input box must lie within the published envelope. [read.py](read.py)
uses conservative interval tests. A return value of `None` from
`condition` leaves the extended 20-spoke criterion inactive. A returned
dictionary lists all remaining possible low products in `any_below`.
An empty list forces entry. The function `entry` also applies the
sector comparison to all compatible choices, tightening the caps by
any supplied upper bounds. It bounds \(H_j\) above by using upper
spoke and lower side endpoints. If every choice violates a bound
the box misses the noncongruent exterior. A false result leaves it open.

For optional numerical regeneration, `bash venture/discover.sh` in a
fresh Worldstream scratch copy uses the [earlier solver dependencies](../core/SEARCH.md).
The degree-eight proposal used 47 iterations and two repairs, a drop
threshold of \(7\cdot10^{-6}\) and 35 fractional bits. Regenerated
proposals under `core/build` require independent exact verification.

The [degree-ten proposal](search/degree.py) retains rooted tangent
features through order five for products above .30 at the reference,
and through order four elsewhere. At order \(k\) use radial degrees
through \(5-k\) or \(4-k\) respectively. The cutoff here selects
features in the search. It adds no product constraint in the proof.
The search used 15,352 globally coupled variables, a regularization
of \(2\cdot10^{-13}\) in the elimination, iterative refinement, and
58 iterations. [Extraction](search/extract.py) used two factor repairs
before the numerical residual was below \(10^{-12}\), a drop threshold
of \(5\cdot10^{-7}\) and 41 fractional bits. Only the exact comparisons
on the stored coefficients enter the proof.
