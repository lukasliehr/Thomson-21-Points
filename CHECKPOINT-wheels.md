# The Thomson problem for 21 points

**Global optimality remains open.** The current computer-assisted reduction gives
\[
 167.6300139608 < E_{\min} < 167.641622399270442.
\]
Any noncongruent global minimizer can now be relabelled into **one of two exterior cases**. Both use the same **35 contact products and 35 scalar stationarity equations**. The [63 exact contact representatives](joint/live.json) remain the discrete input to this reduction.

[**Result and proof**](core/README.md) · [**35-variable reduction**](core/FORCES.md) · [**Short route**](core/SHORT.md) · [**Geometry**](core/GEOMETRY.md) · [**Resume the search**](HANDOFF.md)

## Two representative edges

| Branch | Necessary interval | Further restrictions |
|---|---|---|
| 0 | \(.44\le t_{8,14}<.619\) | All eight products in the orbit of 3–12 are at least .536125 |
| 1 | \(.44\le t_{3,12}<.648\) | At most one product of this orbit can be below .470 |

In both cases keep the [simultaneous product inequalities](core/exterior.json), the additional failure condition in the near band and the [second change forced in the same six triangles](core/WINDING.md). A proof excluding both residual regions, or forcing entry on them, is still needed. The isolated candidate belongs to case 8, index 0.

The [analytic contraction](core/FORCES.md) recovers points 5 and 17 by force balance at 0 and 6. The other 19 points are recovered from 17 oriented triangles, all with Gram determinant above .104. Both representative products are direct inputs. The contraction uses only the earlier 63-row result. The [code](core/forces.py) also provides interval enclosures for the square system.

A shorter alternative uses a single 1.21 MB certificate and the earlier local theorem. Starting with the verified 63-row checkpoint, `bash core/replay.sh short` checks the reduction to two cases with thresholds .629 and .658. It took about nine seconds on Worldstream. For the stronger version from the same checkpoint with its compiled kernels, use `WORKERS=14 bash core/replay.sh extension`. From a fresh checkout use `new` to rebuild from the 390-representative result, or `all` for the older census too.

| Task | Starting point |
|---|---|
| Understand the two cases | [16-spoke proof](core/README.md) · [Intervals and relative conditions](core/exterior.py) |
| Use the common geometry | [Five convex quadrilaterals and hull restrictions](core/GEOMETRY.md) · [Diagonal counts](necessary/README.md) |
| Check local entry | [Enlarged uniqueness region](gate/README.md) · [Integer box tests](gate/screen.py) |
| Check quantitative bounds | [Energy endpoints](core/energy.json) · [Comparison proof](coupled/README.md) |
| Inspect execution records | [Short replay](core/short-check.log) · [Annulus and entry](core/gate.log) · [Full extension](core/checked.log) |

## Earlier stages

The [63-representative checkpoint](joint/README.md) proves the common 54 uncrossed contacts in its own labels. The [intermediate reduction](COUPLED.md) leaves 88 representatives, and [the continuous reduction](CONTINUOUS.md) starts at 25 of the original 36,356,611 triangulations. [ADVANCE.md](ADVANCE.md), [sources](SOURCES.md) and [the baseline](BASELINE.md) describe the earlier census and its dependencies. The argument relies on the stated geometric lemmas, plantri 5.8 and the arithmetic checkers. It needs independent review. The top-level `replay.sh` alone covers an older study.
