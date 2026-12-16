# Which completed triangulations can occur near the exchange?

For the normalized exchange table \(Z\), suppose
\(\max_{i<j}|t_{ij}(Y)-t_{ij}(Z)|\le .13448\). The following conclusions
use the [completion theorem](../../cover/COMPLETION.md) and
[sharper omitted-diagonal bound](../structure/PROOF.md). They apply to any
potential minimizer in this region. The [energy certificate](../entry/README.md)
already closes the smaller .12 box, including its boundary.

The [enumerator](index.py) checks, with Arb, a set of 52 compulsory
contacts. Every pair except these and ten specified pairs has product
strictly below .299272 even at the larger width, hence cannot be an
edge of a completion. In the 62-edge union there are just five four-cliques.
Each consists of four compulsory sides and two disjoint optional pairs.

A compulsory edge that is lost on passing to the completion must have
been the omitted diagonal of one of those cliques. But every compulsory
side in any of them has product greater than .5458, which is impossible
for an omitted diagonal. Therefore all 52 are edges of the completion.
A 4-connected sphere triangulation on 21 vertices contains no four-clique,
so at most one optional pair from each clique is retained. Since there
must be 57 edges, exactly one per clique is used.

The 32 choices reduce by full adjacency isomorphisms to six classes.
[classes.json](classes.json) stores the choices and explicit maps into
the earlier lists. [matches.log](matches.log) gives the short version.
Counts in the second column refer to labelled choices of a triangulation,
not to underlying contact assignments.

| Representative | Choices | Maximum degree | Old exact-contact record | Index in 336 open families |
|---|---:|---:|---:|---:|
| 00000 | 6 | 6 | 14 | 293 |
| 00001 | 8 | 6 | 9 | 234 |
| 00101 | 4 | 6 | 13 | 292 |
| 00110 | 4 | 6 | 10 | 235 |
| 00111 | 8 | 7 | 33, subsequently excluded as an exact graph | outside the list |
| 01111 | 2 | 8 | outside the list | outside the list |

Thus for the nine remaining **exact** triangulations the near-exchange
part involves only 9, 10, 13 and 14. This does not exclude other
configurations on those graphs. In particular excluding record 33 as an
exact contact graph is insufficient to exclude it as a completion.
The .13448 interval test is a graph restriction. Only the smaller box
or another valid entry test gives a local energy conclusion.

## Exterior subproblems

[outer.py](outer.py) constructs a concrete list of outstanding comparisons
for the six completion types above, even outside the .13448 neighborhood.
Every one of these types can be labelled by one of the 32 templates.
Keep all possible underlying contact assignments.

The group of the 52-edge skeleton has eight automorphisms, verified by
backtracking over adjacency-preserving maps. The 210 unordered pairs
have 39 orbits. We take an invariant rational array \(z\) obtained by
rounding products of \(Z\) and taking the least rounded value on each
orbit. The program checks the roundoff is below \(10^{-9}\) on every
entry. If the largest absolute deviation from \(z\) is at most .119999999,
the [uniform certificate](../entry/README.md) applies. Otherwise transport
a pair with maximum deviation to its orbit representative. Each transported
template is again in the list. There is no assumption of symmetry for the
unknown configuration.

Each row of [outside.json](outside.json) gives a pair \(e\), a sign \(s\)
and a list of compatible template indices. Index the five-bit choices in
lexicographic order, zero-based. The remaining linear restrictions are
\[
 s(t_e-z_e)\ge .119999999,\qquad
 |t_f-z_f|\le s(t_e-z_e)\quad\text{for every pair } f .
\]
An empty scalar interval or an upper bound smaller than another pair's
necessary deviation rules out a template. The [replay](core.log) leaves 69
possible signed maxima of 78, covering 2,152 sign-template incidences.
The entry and maximum tests cover ties. This is a finite list of targets
for the exterior search. It is not a list of proved energy bounds.

## The 145 outstanding records in the two complete low-degree groups

The [join](join.py) and [its log](final.log) use 57 open [degree-six families](../force/reduced.g6), followed by 88 open [one-seven families](../one/bits/open.g6). The central classes of degree six occur in positions 28, 18, 27 and 19 in that order. The degree-seven class is position 75 of the second list. The degree-eight central class is outside both groups.

Each row of a path file consists of an index in the [original 36](../../hinges/after.g6), an ordered list of flips, and a permutation from the original labels into the open family. Each flip replaces the edge given by the first two indices by the pair given by the last two. [atlas.py](atlas.py) checks the two incident faces, the new pair and its common neighbors, updates the adjacency and checks the final permutation on all pairs. There is no need to trust the search, a graph hash or any assertion of shortest paths.

| Available alignment | Explicit coverage |
|---|---|
| [All 36 starting graphs](atlas.json) | 36 unchanged, 108 with one flip, one with two |
| [Four graphs](groups.json) | Records 6, 18, 28 and 32 cover 64, 39, 29 and 13 within two flips |
| [Five of the nine open exact graphs](both.json) | Records 9, 11, 13, 14 and 30 cover 35, 48, 20, 9 and 33 within two flips |
| [Candidate alone](single.json) | One unchanged, six with one flip, 50 with two, 24 with three, 64 with four |
| [Three centers without signed prices](free.json) | 9, 14 and 29 cover 70, 63 and 12 within four flips |

The [two-flip replay](group.py) and [single-center replay](free.py) verify these assignments. [cuts.xz](cuts.xz) decompresses to a JSON list of 145 objects with 372 prepermuted [affine stopping tests](../projector/README.md). Every family gets P and Z. Families additionally assigned to 9 or 29 get a third test B or 29. For each test use the weights in the **record's** pair order and check
\[
 18+2^{-42}\sum_{i<j}\mathrm{linear}_{ij}t_{ij}
 \le 10^{-6}\,\mathrm{limit}.
\]
The permutation `center_to_record` also allows applying the original local tests directly. None of these 372 tests needs a threshold assumption, since the stored price vector for 29 is zero. Each one is sufficient. The geometric closeness needed to pass a test is a separate issue.

For a two-flip assignment, at least 55 of the 57 edges and at least 34 of the 38 faces are shared with the starting graph. A flip changes just two faces. This suggests sharing dual variables in the same labels and recomputing the two-face costs on a small list of variants. In particular a pairwise Legendre term is graph independent, and any change of the domain of a nonedge can be reevaluated in one dimension. Retain the actual face list of each completion for winding, the order tests and every opposite-pair multiplier. A changed opposite vertex can change coefficients even on a face that was retained. A path between abstract graphs does not imply that a flip is geometrically valid on the unknown configuration. No estimate here transfers the energy of one triangulation to another.

Labels are zero-based. [groups.log](groups.log) and [free.log](free.log) give the comparisons. The code only verifies coverage of these 145 records. The remaining higher-degree strata are a separate search.
