# Short comparisons after the common table

Each input is a full completion family. The [common angular calculation](../degrees/PROOF.md) reduces the higher-degree population to 237,444 families. The separate low groups, after the same geometric consistency test, contain 19,430.

We use the [six-order labelled comparison](../../push/fast/README.md) with the [two diagonal inequalities](../../push/tail/README.md) and the [sharper nonedge ranges](../../push/structure/PROOF.md). The only change to the proof kernel compared with the earlier diagonal comparison is to retain the separately concave part of the sum of the three angles, as proved in [the table argument](../degrees/PROOF.md). The command `diff -u push/tail/verify.cpp advance/middle/verify.cpp` shows the exact change. The final strict sign is integer. The entire signed pair, derivative, Legendre and trilinear calculation applies on the original domains.

The important numerical change is the initial point. Start the leading row of each Legendre factor from the square root of the corresponding shared zonal weight. Use a second degree-based fit for those six values and for the initial angles. Start each weak supporting-plane coefficient near .04216. Now optimize the labelled corrections together. This gives a good starting point even with fewer than one hundred iterations. The [proposal code](optimize.cpp) uses no stationary assumption on the unknown configuration beyond the previously proved geometric premises. Floating-point sign, termination, gradients and choice of numerical grid have no role in the acceptance condition. All proposed integers are checked afresh.

| Pass | Face nodes per axis | Higher-degree cases left | Low-degree cases left |
|---|---:|---:|---:|
| After common tables | | 237,444 | 19,430 |
| Short fit | 24 | 4,751 | 2,275 |
| Finer verification | 36 | 623 | 838 |
| Longer fit | 36 | 205 | 409 |
| Further fit | 60 | 84 | passed to stored factors |
| Final generated fit | 96 | 79 | passed to stored factors |
| Stored factors with conditional prices | 96 | **0** | **25** |

The 24-node search uses two fit phases of lengths 64 and 22. Its 36-node retry uses the same proposal, so a failed first grid does not certify anything. [sweep.py](sweep.py), [low.py](low.py) and [late.py](late.py) give all schedules. The numerical and integer builds have separate compiler flags. As in earlier comparisons, an altered platform can propose different factors. The program checks the raw survivor streams by SHA-256, full graph6 bytes and subsequence tests. A mismatch stops the replay and requires reconciling all uncovered cases.

The [first higher-degree stream](sweep.log), its [additional passes](late.log), and the [low stream](low.log) were all run on Worldstream. A clean rebuild reproduced all of these survivor lists byte for byte. The initial low-degree filter [regenerates](small.sh) all 19,511 records in an unsplit plantri run, uses [split.py](split.py) to verify and reorder them by maximum degree, and checks the common-edge test before the short fits.

The [79 terminal witnesses](high/cert.xz) all work without further branching. The [scalar replay](high-replay.log) confirmed them on all records of [m5.g6](m5.g6). The [low stream beyond 409](../compact/README.md) uses the same checker but allows several factors and forced decisions on a family.
